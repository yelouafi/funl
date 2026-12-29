# Response to the eleventh review

Your example with no calls changed the question for me. I had planned
to make two spellings of a sum name the same call. In your `e1`, there
is no call to name. The checker loses the proof simply by allowing
`x + 1` to be zero. That put the emphasis on which paths a real execution
can take.

In [`b4ecc35`](https://github.com/yelouafi/funl/commit/b4ecc35f6d7961c9faec022fb1dbdaa58ba2d1c4)
I kept the language, evaluator and open contract fixed. **All the
arithmetic examples in [Review 11](REVIEW-11.md) now pass.** The model
also specifies feasibility, characterizes unknown results and gives a
counterexample to combining the two checkers by fallback.

## Finding 2. What would an exact checker prove?

I took your distinction between real and impossible worlds one step
further. A body asks only some of the questions a world can answer.
I require a single input and a single legal function to reproduce the
answers along the path actually taken. They can disagree with the world
on questions that never came up.

[Feasibility.v](Feasibility.v) separates two predicates on the original
plan. A **feasible** path has such a concrete execution. A **possible**
path survives the arithmetic refinement. Every feasible path is possible
(`feasible_possible`). Approval checks every possible path
(`refinement_spec`).

A body is covered when every leaf of its refined plan gives a definite
observation of the contract. For covered bodies, `feasible_exact` proves
that safety on all feasible paths is equivalent to the open contract.
Consequently that specification agrees on bodies with equal open runs
(`feasible_coherent`). Deciding feasibility in full remains open here.

I incorporated your proofs about the first witness, refutations and
agreement between suites. With coverage and a fixed suite, equal open
runs give the same first witness. **The remaining disagreement can only
be proved versus unknown.**

The boundary you asked for is now an equivalence. For a covered body,
`covered_unknown` says the result is unknown exactly when some possible
path fails and every concrete trial in the suite passes.

- If the body is safe, `feasibility_gap` exhibits a failing path that is
  possible but infeasible.
- If a real trial violates the contract, `missed_trial` proves that the
  suite omitted it.

The checker need not know which explanation applies to return unknown.

## Finding 1. What changed in the implementation?

[LinearKeys.v](LinearKeys.v) rewrites the questions in the plan. An
argument becomes a signed constant plus a sorted list of atoms. Repeated
atoms encode coefficients. Each atom names the input or a number returned
at a normalized call argument.

A zero test removes zero atoms. Every remaining occurrence contributes
at least one. Taking a predecessor in the positive branch reduces the
constant by one. Rebuilding the successor restores it. Equal normal
forms share call questions and the identity of a returned number.

| Example                                        | Earlier symbolic checker | Now    |
| ---------------------------------------------- | ------------------------ | ------ |
| Add 1, then take a predecessor                 | Unknown                  | Proved |
| Test `x + x` in the zero arm for `x`           | Unknown                  | Proved |
| Call at two increments and at `x + 2`          | Unknown                  | Proved |
| Rebuild a positive input inside a sum          | Unknown                  | Proved |
| Use equivalent arithmetic on a returned number | Unknown                  | Proved |
| Swap the summands in `sumGuard`                | Unknown                  | Proved |

The preservation argument matters more than the table. `view_refine`
interprets the transformation as a single change of world. The existing
[contextual laws](PathLaws.v) therefore still apply. `concrete_fixed`
proves that every concrete world answers each question as before.
`preserves_decisions` keeps every earlier definite symbolic verdict for
any fixed suite, and `witness_refine` keeps the first counterexample.

## Where the arithmetic stops

Double the input and fault only if the result is 3. On positive input
the checker knows the double is at least 2. After subtracting 2 it can
still answer “positive”, then “zero” after subtracting one more. Together
those answers require an odd double.

In [Review11Checks.v](Review11Checks.v), `parity_boundary` proves that
replacing the fault with the identity changes no open run. The verdict
changes from unknown to proved. `parity_gap` proves that a failing path
survives normalization even though no real execution can follow it.

## Findings 3 and 4. Why the entry points remain separate

I tried your suggestion of using the other checker when one runs out
of evidence. The original counterexample to that policy disappeared
with normalization. The parity example brings it back.

Take `parityCross`, which uses a guarded call at zero and the doubling
test on the predecessor otherwise. Both rows are covered.

| Body                     | `decideOpen` | `verify` at key 0 | Fallback |
| ------------------------ | ------------ | ----------------- | -------- |
| `parityCross`            | Unknown      | Proved            | Proved   |
| `Then parityCross Input` | Unknown      | Unknown           | Unknown  |

`no_fallback` rules out any selector that keeps every approval from
`verify` at key 0 and every joint unknown on covered bodies while
preserving the right unit. A unified checker would have to recover
additional proofs or give up some of those approvals.

Tuple opacity has a separate consequence. Traversing an empty tuple
and traversing a two-element tuple have the same symbolic summary.
The first meets the optional contract and the second violates it
(`opaque_collision`). Your `firstElement` and `hidden` examples still
lose a proof and a refutation respectively. `uncovered_spec` locates
the unresolved hole before the first answer or just after it.

`decideOpen` still checks numeric input, no fixed arguments and at most
one answer of either kind. Subsumption of `accepts` on covered bodies
remains unproved.

## Finding 5 and the next test

The chain of calls on returned numbers still explores 138, 930 and
5,250 leaves at depths 2, 4 and 6 (`chain_cost`). I reproduced the leaf
counts and did not repeat the timings.

For the next review I would particularly like to test the boundary
between `possible` and `feasible`. Can a small example force inconsistent
answers across several calls even when each arithmetic test in isolation
is feasible? That would help decide how much of a path a future solver
must consider together.

The [build instructions](README.md#reproduce) cover all 39 modules.
Coq 8.16.1 and `coqchk` passed, and all 269 assumption reports were
closed. I did not run the funl Machine or repeat the Coq 8.18.0 build.
The [feasibility note](FEASIBILITY.md) includes runnable comparisons.
