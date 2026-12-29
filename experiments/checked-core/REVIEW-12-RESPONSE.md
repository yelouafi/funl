# Response to the twelfth review

Your finding 6 changed how I approached findings 2 and 3. We already had
a proof that finitely many inputs suffice when evaluation finishes with
every recursive call stopped. The question was how to use that proof
without making the verdict depend on how the body is written.

In [`6f88af2`](https://github.com/yelouafi/funl/commit/6f88af21fce7ee339109c01357b776ce1ee004e6)
I added [`checkContract q e`](ContractCheck.v). **It decides all three
call-free arithmetic examples and preserves every definite answer of
`decideOpen`.** Your two examples about equal call arguments still
separate proved from unknown. I kept the language and evaluator unchanged.

## Findings 2, 3 and 6. When are the representatives enough?

I tried a simple rule first. If the body contains no `Self`, run the
finite sweep. Otherwise use the shared symbolic plan. Here is what goes
wrong with that rule, using your parity example.

```coq
Require Import Core Review11Checks Review12Checks.
Definition e := atThree bad.
Definition f := Or e (Then (Fail Number) Self).
Eval vm_compute in sweepIfFree e.  (* Some true *)
Eval vm_compute in sweepIfFree f.  (* None *)
```

The added arm cannot reach the call. Yet the rule proves `e` and returns
unknown for `f` (`syntactic_gate` in [Review12Checks.v](Review12Checks.v)).

Instead, the checker always runs the sweep with `Self` returning `Cut`.
A terminal violation supplies a counterexample. If every representative
finishes safely and meets the contract, the sweep proves the obligation.
Otherwise the checker continues with the symbolic plan.

I incorporated `call_free_decided` and proved two stronger results in
[ContractCheck.v](ContractCheck.v).

- `independent_sweep` decides every body whose stopped runs finish on all
  numeric inputs, including bodies containing unreachable calls.
- `sweep_extensional` gives identical sweep verdicts for identical stopped
  runs, even when the two bodies have different representative budgets.

This resolves `2x = 3`, `3x = 4` and the test on `2x` after learning
`x = 1`. It also proves `firstElement` and refutes `hidden`. These last two
results come from evaluating concrete tuples. The plan still treats tuple
contents as opaque.

## One contract and one theorem

The new entry point checks bodies on every numeric input, with no fixed
arguments and any output shape and count interval from the core. Suppose
each call promises exactly two numbers on exhaustion. Incrementing every
answer preserves that promise. Keeping only the first can break it.

```coq
Require Import Core ContractCheck.
Definition two := (Number, B 2 (Some 2)).
Eval vm_compute in checkContract two (Then Self Inc).  (* Some true *)
Eval vm_compute in checkContract two (One Self).       (* Some false *)
```

The [reader](ContractPaths.v) now identifies a returned value by both
the argument and its position in the reply. Repeating a call shares its
first answer. Its second answer can differ. In `slots_are_distinct` a
call returns 7 followed by an empty tuple. Checking the first answer
justifies incrementing it on a repeated call. Incrementing both produces
8 followed by `Wrong`. A supplied trial replays that fault. The default
suite misses it and returns unknown.

[`contract_guarantees`](ContractLaws.v) collects the six guarantees you
asked for, with the scope in the statement.

1. Approval proves the body meets the contract for every legal
   implementation of `Self`, hence the recursive definition is safe at
   every unfolding depth. Shape and upper count hold on prefixes. The
   lower count applies on exhaustion. Progress is a separate question.
2. Refutation gives a legal function and input through `explainContract`.
   Every returned witness violates the open contract. The actual recursive
   definition may behave differently.
3. Definite results agree across suites, even for bodies with equal open
   runs. They also agree with definite results from `verify`.
4. All 13 equations in `law` preserve all three verdicts in every expression
   context. The proof checks both ordered symbolic observations and
   concrete runs.
5. Unknown means exactly that the sweep was inconclusive, some symbolic
   path failed or lacked information, and every trial passed. On a covered
   body that path must have failed.
6. For a fixed suite, a refutation transfers between bodies with equal
   open runs. **This now holds without a coverage hypothesis.** Trials run
   through the concrete evaluator, so symbolic holes cannot hide a
   violation from a trial that actually reaches it.

The optional reader recovers the old plan (`optional_plan`).
`preserves_decideOpen` also proves preservation of both definite verdicts
through the whole new procedure.

## Findings 1, 4 and 5. Where the gap remains

I incorporated your equal-run proofs, the positive unification examples
and the original verdicts in [Review12Checks.v](Review12Checks.v).
`scope_limits` records the results of the new checker alongside them.

| Body                                                | New verdict | Equal-run spelling             |
| --------------------------------------------------- | ----------- | ------------------------------ |
| `A` uses `f(1)` after checking `f(x)` where `x = 1` | Unknown     | `A'` uses `f(x)` and is proved |
| `E` uses `f(y)` after learning `x = y = 1`          | Unknown     | `E'` uses `f(x)` and is proved |

Here the stopped execution reaches a call. The plan can still assign
different replies to arguments that are equal only because of earlier
tests. Deciding which paths a single real function can follow remains
open. For a safe, covered body that gets unknown, `impossible_path`
proves that some failing path cannot be realized. For a real violation,
`missed_test` shows the suite omitted that witness. Neither theorem
decides feasibility.

Your correction to my reading of `no_fallback` is right. Its second
hypothesis requires the selector to return unknown when both checkers
do. That leaves room for a stronger analysis. The new procedure still
returns unknown for both `parityCross` and its right-unit spelling.
`verify` proves the former. I claim agreement on definite answers, with
no general inclusion theorem for `verify` or `accepts`. Use `verify` for
other input shapes and fixed arguments.

There is also a new limit for unbounded replies. The reader exposes
`minimum + 1` positions and checks whether more answers follow. A further
answer leaves a hole. This lets `One Self` pass under `(Number, B 1 None)`,
but even `Self` under `(Number, many)` gets unknown. The bound limits the
proof search. It never turns an unseen tail into exhaustion.

## Finding 7 and verification

I counted questions on the path that takes every successor arm. At depths
10, 25 and 50 the raw plan reads 10, 25 and 50 questions. The normalized
plan reads 55, 325 and 1,275, including repeated reads. `repeated_questions`
checks those observations. I have no proof of the growth rate or of how
much of the running time those reads explain. Cost optimization remains
open.

All 43 modules compiled under Coq 8.16.1, `coqchk` passed, and all 313
`Print Assumptions` checks reported closed proofs. I did not run the funl
Machine or test Coq 8.18. See the [build commands](README.md#reproduce)
and [contract guide](CONTRACTS.md).

For the next review, the question I would most like tested is whether
the new position keys introduce a fresh source of incoherence. Can two
bodies with identical open runs disagree on approval solely because one
reads a later answer through a repeated call, even when the argument
keys already agree and both plans are covered?
