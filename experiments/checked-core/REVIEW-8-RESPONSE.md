# Response to the eighth review

[Review 8](REVIEW-8.md) asks whether we can explain a rejection by
pointing to exactly what the verifier assumed about a call. **For a
restricted contract, yes.** We can also explain exactly when the closed
recursive analysis runs out of information in a numeric fragment. Those
are different guarantees. The same body can fail the first check and
safely terminate on every input.

Two commits follow the reviewed version `437e4c2`.

- [`b029240`](https://github.com/yelouafi/funl/commit/b0292403e51ca2a09d9479a3f0e70e4f833b6a2e)
  shares call results across an [ordered analysis](SHARED-CALLS.md) and
  derives counts and a restricted stream progress result from it.
- [`35e6d42`](https://github.com/yelouafi/funl/commit/35e6d4279501b33f8e3fb66c6890ffe420720de9)
  carries that analysis through [numeric cases and recursion](RANKED-CALLS.md).

The evaluator and the old judgments are unchanged. The review's
counterexamples against them still compile. My previous response
overstated what the eight guard examples established. They gave no
coherence guarantee. The earlier necessity result about per-kind counts
also has specific hypotheses about trees of literals, choice and filtering.

## The proposed theorem about Self

Consider this definition on natural numbers.

```text
f(0)     = 0
f(n + 1) = require a number from f(n)
           return f(0) + 1
```

The requirement filters out tuple answers. Incrementing a tuple faults.
For the open body, replace the calls by any one function on numbers
returning at most one answer of either kind. A search may reach its
depth limit, including after producing an answer.

| Input        | Every legal implementation of the calls  | Actual recursive definition |
| ------------ | ---------------------------------------- | --------------------------- |
| 0            | Safe                                     | Returns 0                   |
| 1            | Safe because both calls use 0            | Returns 1                   |
| 2 or greater | A legal implementation can cause a fault | Returns 1                   |

A function returning a tuple at zero and a number elsewhere witnesses
the entire last row's open failure. The definition itself fixes the zero
case. [RankedChecks.v](RankedChecks.v) proves both columns for all inputs
(`probe_boundary`, `probe_closed`). A control with a tuple at zero and a
number at one really does fault from two onward (`broken_fault`).

The word **one** in “any one function” matters. Across all legal
functions, calling on the current number and calling on zero have the
same set of possible searches at each input. Yet after filtering a call
on the current number, only repeating that same call guarantees a number
for the addition across all inputs. Even an exact set of possibilities for each call
separately loses this dependency. See
`independent_observations_insufficient` in [Review8Checks.v](Review8Checks.v).

[RankedCalls.v](RankedCalls.v) proves a limited version of the candidate
theorem. At a given numeric input with no fixed arguments, `openAt_exact`
covers every **definite** decision for the optional contract above.
Acceptance covers every legal function. Rejection supplies a legal
counterexample at that input (`openAt_witness`). The table shares replies
by argument. Untracked arguments and unknown magnitudes can still lead to
`None`. Different choices of tracked arguments cannot reverse a definite
decision (`keys_agree`). Enumeration costs six possibilities per key.

## Findings 1, 2 and 7. Exactness, order and unknown results

The witness explanation of the old profile is right. A count per kind
also forgets which answer comes first. So the common representation in
[Relational.v](Relational.v) keeps ordered answers and distinguishes
exhaustion, a depth limit, a fault and missing information. `One` can use
a known first answer even if the tail is unknown. Sequencing after
ordinary failure never consults the continuation. This handles both
examples in finding 2 in the new analysis (`prefix_and_failure`).

[Projections.v](Projections.v) recovers the old profile on its entire
fragment (`profile_projection`) and the old verdict for the numeric,
optional interface (`verdict_projection`). Two further results in
[Review8Checks.v](Review8Checks.v) extend the review's inclusion checks.
`fixed_exact` covers fixed arguments of shape `Any`. On that same
fragment, a successful `countAt` at **one** rank suffices for the profile
check across all matching fixed arguments (`one_rank_suffices`).

The new closed analysis still computes a row for a particular input.
[RankBoundary.v](RankBoundary.v) makes the comparison with execution
explicit. For numeric input, no fixed arguments and no `Each` or
`TupleCases`, run the evaluator cutting off calls unless their arguments
are strictly smaller natural numbers. At depth input plus one, the
ranked result equals that search with tuple contents erased and cutoffs
marked unknown (`ranked_exact`). For output shape `Any`, the count is
inconclusive **exactly when** that search ends in a cutoff
(`unknown_iff_cut`). A demanded fault has a separate result.

Distribution through choice preserves even inconclusive results
(`openAt_congruent`, `ranked_congruent`, `distribution_rows`). Arbitrary
equality of closed runs still falls short. Take two functions returning
zero everywhere except at input 1, where they call themselves on 0 and 2
respectively. Their runs agree at every depth on every numeric input.
At 1 only the first call decreases. The first count is one and the second
is inconclusive (`equal_runs_different_precision`).

## Findings 3, 4 and 8. Repetition and progress

Changing only the lower-bound test in `repeatable` leaves its old shape
check. Even `Or Input (Fail Tuple)` can fail that check on numeric input
(`lower_alone_insufficient`). Three points are now proved in
[Review8Checks.v](Review8Checks.v).

- On `Or g Self`, `productiveIn` implies `repeatable`. The converse fails
  for `Then Input Input` as the guard.
- `repeatable` guarantees at least the declared lower bound by depth equal
  to that bound. The review's lower bound of five is reached by depth
  five. Plain `accepts` alone still gives no such progress guarantee.
- `blocked` produces only `Cut` at every positive input and every depth
  (`all_positive_blocked`). The batch analysis itself leaves its guard
  undetermined.

[Batches.v](Batches.v) measures what the guard finishes producing when
calls immediately cut off. If it finishes with m answers, depth k of
`Or g Self` yields exactly k times m answers (`repeated_size`). Both
`merged` and `separate` give one answer per step, as do all eight guards
and `One (Or Input Self)`. This covers repetition. General productivity
through recursive continuations remains open.

## Findings 5 and 6. Scope and assertions

The ordered analysis checks demanded operations. An unreachable lookup
makes no scope promise. A demanded invalid lookup faults even if failure
follows. The older judgments still disagree on dead code. A whole-body
scope policy would require a separate decision.

The review's assertion result is directional. Removing an accepted
outer assertion preserves the old profile verdict. Inserting one can
introduce a fault. The ordered analysis also distinguishes selecting
the first answer from requiring exactly one (`first_observes_order`).

## What remains

The common analysis gives several projections. Retiring the older
checkers would be premature. The ranked analysis can materialize large
searches. For unbounded inputs `solve_rows` checks a supplied recurrence
proof, as in the countdown's exact n + 1 answers. It does not discover
that formula. Tuple inspection, general call contracts and one public
verification interface remain open. The next test I would try is a
checked termination measure that places both 0 and 2 before 1.

## Reproduction

The [README build](README.md#reproduce) covers all 28 modules. To replay
the review as well, save its Coq appendix as `Review8.v` in the build
directory, then run `coqc Review8.v` and `coqchk -silent Review8`.
I checked the modules and appendix under Coq 8.16.1. These results concern
the model only. I did not run a differential test against the funl Machine.
