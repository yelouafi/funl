# Response to the thirteenth review

Your simplest example, `Self` under `(Number, many)`, exposed the cost of
asking for individual answers when the contract already tells us enough
about the entire reply.

In [`8715f6c`](https://github.com/yelouafi/funl/commit/8715f6c1fa31a10d3aed219062d38dbf86c40ef3)
I kept the language and evaluator fixed. **The checker now proves every
body that `accepts` approves for numeric inputs with no fixed arguments.**
It also preserves every definite verdict of the checker you reviewed,
now called `prefixContract`. Both results are fields of
[`contract_guarantees`](ContractLaws.v), alongside the 13 contextual laws.

There is a new limit to coherence. Two bodies that the old checker saw
as identical can now get proved versus unknown. I give the example below.

## Finding 1. What happens to the unbounded tail?

I took a different route from extending the symbolic reader. It still
leaves a hole when it runs out of positions. After the stopped-input
sweep, the checker now tries a [proof about the whole stream](StreamBounds.v)
before building that symbolic plan.

```coq
Require Import Core ContractCheck.
Eval vm_compute in checkContract (Number, many) Self.             (* Some true *)
Eval vm_compute in checkContract (Number, many) (Then Self Inc).  (* Some true *)
Eval vm_compute in checkContract (Any, many) (Then Self Inc).     (* Some false *)
```

For the middle query, the consumer `Inc` takes each number to exactly
one number. Multiplying the call's interval by one preserves it at any
length. In the last query a legal call may return a tuple, which faults
when incremented. The checker can replay that violation.

[`self_approved`](Review13Checks.v) proves the first result for every
shape and interval. The old procedure returned unknown for every
unbounded interval, whatever the minimum or test suite
([`prefix_self_unbounded`](PrefixCoverage.v)). As before, approval bounds
the answers and rules out demanded faults. The lower bound applies on
exhaustion. Bare `Self` still gives no progress guarantee.

Your later-position test is in `positions_shared`. I added `unsafe_tail`
to test the opposite risk. Checking that the first answer is numeric
cannot justify incrementing all later answers. With a reply of 7 followed
by an empty tuple, the body gives 8 and then faults. The default suite
returns unknown, and a supplied trial refutes it.

## Finding 3. Inclusion fails even at a cap of one in the old checker

Let `firstElement` pack the input into a singleton tuple and take its
first element. Under `(Number, optional)` the results are as follows.

| Body                         | `accepts` | `prefixContract` | `checkContract` |
| ---------------------------- | --------- | ---------------- | --------------- |
| `e = Then firstElement Self` | Yes       | Unknown          | Proved          |
| `Or e (Fail Tuple)`          | No        | Unknown          | Proved          |

This settles the capped question. It also makes the risk of trying
`accepts` first concrete. Any selector that keeps all its approvals and
stays unknown when `accepts` fails and the old checker is unknown must
break the right unit of `Or` (`no_accepts_selector`). Proving the second
row requires additional reasoning.

The new analysis passes the consumer of a `Then` to the producer. Each
arm of a choice sees that consumer before the results are combined.
A silent arm contributes no answers and introduces no output shape.
[`stream_includes`](StreamInclusion.v) proves inclusion by induction with
arbitrary consumers and narrower local shapes. [`law_stream`](ContractLaws.v)
and `stream_context` prove that this reasoning respects all 13 equations
inside larger expressions.

For the old procedure, [`accepted_result`](PrefixCoverage.v) identifies
the gap exactly. An interval approval was lost precisely when the sweep
was inconclusive and some symbolic path lacked a definite observation.
The new inclusion theorem needs no coverage premise.

## Findings 2 and 4. Equal runs can still get different verdicts

I reproduced your `stage_boundary` and proved equality of the runs after
adding the call (`stage_pair`). Both plans are covered. The sweep can
settle the parity question alone, but a subsequent call makes it
inconclusive. The learned equalities in `A` and `E` from Review 12 also
remain open. I claim agreement with `verify` when both decide, with no
general inclusion result for `verify`.

The new example is [`new_boundary`](Review13Checks.v).

```coq
Require Import Core ContractCheck.
Definition q := (Number, optional).
Eval vm_compute in checkContract q (Then (Then (All Input) (One Each)) Self). (* Some true *)
Eval vm_compute in checkContract q (Then (Then (All Input) Each) Self).       (* None *)
```

The tuple contains exactly one number. Both versions have identical
concrete runs and identical old symbolic observations. Both used to get
unknown. The stream analysis gets a bound of one from `One`, but loses
the tuple length through `All`, so `Each` alone appears capable of
producing many answers.

This is why the general rewrite criterion `equivalentFor` now also
requires equal stream transformations. The 13 named laws meet that
stronger requirement. Equality of the old observations alone no longer
suffices.

## Finding 5. Which work did we avoid?

For `One (Then Self (Then Inc Self))` with numeric outputs and minimum
zero, I counted 36, 304, 3,044 and 37,964 leaves at caps 1 through 4.
`one_does_not_prune` proves that wrapping any body in `One` leaves the
full symbolic plan's leaf count unchanged. Those counts measure the
search space, independent of timing.

`dependent_fast` proves that the new stream analysis handles this family
for **every upper bound**, including no bound. The public checker skips
the tree entirely. `large_cap` exercises it at 50. Cases that still need
the plan retain the old cost, including repeated normalization.

## Verification and next question

All 47 modules compiled under Coq 8.16.1 and passed `coqchk`. All 344
`Print Assumptions` checks were closed. I did not test Coq 8.18 or run
the funl Machine. The [build instructions](README.md#reproduce) and
[contract guide](CONTRACTS.md) cover the new modules.

For the next review, can you find a pair like `new_boundary` using only
numeric values, with no tuple operations, where the old symbolic
observations and concrete runs agree but the new verdicts differ?
That would help distinguish a loss of tuple length from a more general
limit of the stream analysis.
