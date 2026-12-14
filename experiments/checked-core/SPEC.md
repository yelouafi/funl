# The checked-core contract

This is the specification of [`checkContract`](ContractCheck.v) at
`b5b76f5`. [Review 14](REVIEW-14.md) prompted us to freeze its verdicts,
record the limits of its precision and test the connection to funl.

## What is being checked?

Take a body `e` with a natural number as input, no fixed arguments and
possibly local variables. Give `Self` a contract `q`. For **every** function
implementing `Self` that meets `q` on all numeric inputs, does `e` also meet
`q` on all numeric inputs? Repeated calls at the same value see the same
reply. This is the [open obligation](Safety.v).

A contract pairs an answer shape (`Number`, `Tuple` of natural numbers,
or `Any`) with an inclusive count interval `B minimum maximum`. A maximum of
`None` allows arbitrarily many answers. Each [trace](Core.v) must satisfy
all three conditions.

- Every answer has the promised shape, and no demanded operation reaches `Wrong`.
- Every prefix respects the maximum. Duplicates count.
- A search that ends normally (`Done`) meets the minimum. A depth cutoff
  (`Cut`) leaves the minimum open.

For example, under a promise of zero or one number, `Fail Number` is
ordinary failure and is safe. Adding one to a tuple is `Wrong`, even when
the next operation would fail. Taking the first answer can leave a faulty
second alternative undemanded. A body consisting of `Self` alone passes
even an exactly-one contract. Its closed run can reach `Cut` at every
depth without producing anything. Termination and productivity need
separate proofs.

## Six guarantees

[`contract_guarantees`](ContractLaws.v) packages these results.

1. **Definite answers are exact for the open question.** `Some true` proves
   the obligation and hence safety of the recursive definition at every
   finite unfolding depth. `Some false` refutes the obligation. `None`
   leaves it open.
2. **Refutations replay.** `explainContract q e` gives a numeric input and
   a legal implementation of `Self` witnessing the violation. The closed
   definition may behave differently from that implementation.
3. **Equal open runs cannot get opposite definite answers.** This holds even
   across test suites. With the same suite, a refutation transfers. A proof
   can become unknown.
4. **Thirteen rewrites preserve all three answers in every expression
   context.** The inductive relation `law` lists the two identities for
   each of `Then` and `Or`, returning a let-bound value, a failing producer,
   both associativities, distributing a consumer over choice, nested `One`,
   duplicate choice under `One`, nested `AssertOne` and `One` around
   `AssertOne`. See [the equations](CONTRACTS.md).
5. **Bodies that demand no calls are decided.** The condition
   [`independent`](Symbolic.v) asks whether evaluation finishes on every
   input when every call immediately cuts off. An unreachable `Self` is fine.
6. **Earlier approvals survive.** Every `accepts Number q e` approval
   and every definite `prefixContract` verdict is preserved. On this
   interface, [`verify`](Safety.v) agrees whenever both decide.
   Use `verify` for other input shapes or fixed arguments.

## Why was this unknown?

[`explainUnknown`](Unknown.v) returns a report exactly when
`checkContract` returns `None` (`unknown_report`). After the
[build](README.md), try these commands in the directory containing the
compiled modules.

```coq
Require Import Core ContractCheck Unknown Review11Checks Review12Checks
  Review13Checks Review14Checks UnknownChecks.

Eval vm_compute in checkContract qm (afterCall plainFive).  (* Some true *)
Eval vm_compute in checkContract qm (afterCall splitFive).  (* None *)
Eval vm_compute in explainUnknown qm (afterCall splitFive).
Eval vm_compute in reasons s (afterwards (atThree bad)).
(* Some (0, NoEstimate, SymbolicFault 0) *)
```

Both versions return 5 exactly once for each numeric reply from `Self`.
`plainFive` uses a single case. `splitFive` chooses between two cases, one
answering only at zero and the other only at a successor. `afterCall`
asserts exactly one result per reply. `qm` permits any number of numeric
replies. Read the [report for the second version](UnknownChecks.v) as follows.

| Stage          | Observation                                              | Meaning                                                                                                                                 |
| -------------- | -------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------- |
| Sweep          | `representative = 0`, `stoppedTrace = Cut`               | The body demands a call at input zero.                                                                                                  |
| Stream         | `estimate = Unproved`, `NoEstimate`                      | Adding two zero-or-one intervals gives zero to two. The assertion needs exactly one, so the whole expression has no certified estimate. |
| Symbolic plan  | `Emit (Scalar (Literal 5)) Hole`, `MissingInformation 1` | One answer was seen. The model of an unbounded reply runs out of information.                                                           |
| Concrete tests | `trialsPassed = 328`                                     | Every trial in the default suite met the contract. Other legal implementations remain possible.                                         |

The report records the first stopped representative and one blocking path.
These are independent observations. Replay that symbolic path with
`playback (answersToQuestions d)`. The list records fresh questions most
recent first. A stream estimate may instead have a shape too broad, a
minimum too low or a maximum too high. A path can also report a fault,
a wrong answer shape or a count violation. A symbolic `Hole` means missing
information. A symbolic pause models a concrete cutoff.

`diagnosis_exact` and `diagnosis_valid` prove existence exactly on unknown
and check the fields against all four stages for any supplied test suite.
On a covered plan the reported path fails symbolically (`covered_report`).
**A symbolic failure alone cannot refute a contract.** In the last example,
the path assumes that twice a natural number can equal three. For any safe
body, `safe_report_infeasible` proves that no legal concrete execution can
follow a reported failing path. In `parity_report_infeasible` the independent
proof from `verify` rules out this specific path. Conversely, `diagnostic_suite`
shows an unsafe body where one extra legal test turns unknown into a
refutation. Its first reply is a number, but a later reply is a tuple that
the body tries to increment.

## Six known limits of precision

These regression cases may overlap and there may be others. The examples
are checked in [round 12](Review12Checks.v), [round 13](Review13Checks.v)
and [round 14](Review14Checks.v). Here `s` permits zero or one answer of any
shape, `capOne` permits zero or one number, and `q1` promises at least one
number on exhaustion.

| Lost information                  | Unknown                              | Proved                             | Reason and regression                                                                                                                           |
| --------------------------------- | ------------------------------------ | ---------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------- |
| Equality learned by a test        | `A` and `E` under `s`                | `A'` and `E'`                      | The plan can use identical call keys but misses arguments equal only under a previous branch condition. See `scope_limits`.                     |
| Arithmetic across a call boundary | `afterwards (atThree bad)` under `s` | `afterwards (atThree Input)`       | Demanding the final call prevents the sweep from finishing. The plan allows the impossible branch above. See `stage_boundary` and `stage_pair`. |
| Tuple length                      | `throughAll` under `capOne`          | `throughTuple`                     | The stream estimate forgets that collecting one input and then enumerating it gives one answer. See `new_boundary`.                             |
| Correlated cases                  | `afterCall splitFive` under `qm`     | `afterCall plainFive`              | The two arms are mutually exclusive. Adding intervals loses this fact. See `numeric_boundary`.                                                  |
| Positivity after increment        | `Then incDec Self` under `q1`        | `Self`                             | The stream stage allows zero after increment, so taking the predecessor can lose the minimum. See `incDec_boundary` and `incDec_after`.         |
| Combining local proofs            | `parityCross` under `s`              | `verify 0 Number s [] parityCross` | `verify` can split proofs by branch. The stages of `checkContract` each have to prove the whole expression. See `verify_not_included`.          |

A finite cap lets the plan settle several `splitFive` examples
(`numeric_boundary_capped`). Adding a tuple step brings the disagreement
back even at `capOne` (`stream_plan_boundary`). The stages do not exchange
partial proofs. In particular, `incDec_everywhere` shows that even in any
context the symbolic paths of `Then Self incDec` and `Self` agree for every
numeric result interval. This alone does not ensure equal verdicts.

There is no speed guarantee. `dependent_equal` proves that inserting
`AssertOne incDec` between dependent calls in `One dependentCalls` preserves
open runs for every numeric result interval. Yet the modified body `dep2`
is unknown under `qm`, and exploring larger finite caps can be expensive
(`dependent_variant` and [Review 14](REVIEW-14.md)). Finding a report may
also require exploring the plan.

## What carries over to the funl Machine?

From the repository root with project dependencies and `coqc` on the path
(tested with Coq 8.16.1), run `npm run test:checked-core`. This separate
test compiles [the probes](MachineProbes.v) in a temporary directory.
One test term generates both a Coq expression and fully grouped funl source.
[The runner](../../scripts/checked-core.ts) parses the source and runs the
actual Machine with a 500-step limit per case. It checks completion, answer
order, duplicates and printed values. A limit hit fails the test.

Of nine targeted probes and 126 generated cases, 131 agree. These exercise
closed, call-free examples of choice, failure, arithmetic, collection,
first answer and sequencing. For instance, both sides give 7 for
`one { 7 | ((1, 2) + 1) }`. The runner also checks every difference below.
A change on either side calls for review.

| funl source              | Coq                             | Machine                                     |
| ------------------------ | ------------------------------- | ------------------------------------------- |
| `all { all { 1 \| 2 } }` | `Wrong` because tuples are flat | Completes with the nested tuple `((1, 2),)` |
| `(1, 2) + 1`             | `Wrong`                         | Suspends and stays stuck                    |
| `((1, 2) + 1) \| 7`      | `Wrong`                         | Stays stuck before giving 7                 |
| `((1, 2) + 1); fail`     | `Wrong`                         | Suspends, then completes with no answers    |

The last case matters for the original safety question. Coq demands the
addition before failure and refutes even the optional numeric contract
(`demanded_fault`). The Machine can discard the suspended operation.
Running the TypeScript verifier's replay on the corresponding function
reports `inconclusive` with reason `waited`. Final answer counts alone would
hide this distinction.

These observations give no translation theorem. The six guarantees apply
to the Coq evaluator. The probes do not establish agreement for recursion,
unification, branch-local bindings, or arbitrary programs in funl or Verse.
