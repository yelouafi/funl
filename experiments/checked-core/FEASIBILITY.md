# Which symbolic paths can a real program take?

[Review 11](REVIEW-11.md) found that a program with no calls could lose a
safety proof by writing `x + 1` in place of `Inc`. The original symbolic
checker allowed a world to answer that `x + 1` was zero. That answer could
lead to a fault, so the checker could neither prove safety nor exhibit a
real counterexample.

`decideOpen` now normalizes the arithmetic behind the questions.
Its contract is unchanged. For every numeric input and every legal
implementation of `Self`, the body must produce at most one answer of
either kind and avoid demanded faults. Ordinary failure and running out
of unfolding depth are allowed. There are no fixed arguments. See
[the original design](CALL-PATHS.md) for the distinction between safety
and progress.

## Try the examples

After the [build](README.md#reproduce), compare the same bodies with and
without normalized questions. `baseline` uses the original symbolic plan
and the same witness suite as `decideOpen`.

```coq
Require Import Core Relational Review8Checks SharedWorlds Review10Checks Review11Checks.
Eval vm_compute in (baseline e1, decideOpen e1).
(* (None, Some true) *)
Eval vm_compute in (baseline sumGuard, decideOpen sumGuard).
(* (None, Some true) *)
Eval vm_compute in decideOpen (guardedUse atZero).
(* Some false *)
Eval vm_compute in (covered (atThree bad), decideOpen (atThree bad)).
(* (true, None) *)
```

[Review11Checks.v](Review11Checks.v) also checks the zero arm of a case on
`x` followed by a test of `x + x`, two increments versus adding 2, rebuilding
a positive input from its predecessor, and arithmetic on a number returned
by an earlier call. All those examples are now proved.

## Two sets of paths

A world supplies a Boolean answer to every possible symbolic question.
A particular run uses only a finite sequence of those answers. Two worlds
follow the same path when they agree at every question reached, even if
they disagree elsewhere. Reaching two different leaves with identical
outputs would be a weaker test.

[Feasibility.v](Feasibility.v) defines two predicates on the original plan.

- `feasible` means some numeric input and **one legal function** can give
  every answer along that path. This is the specification.
- `possible` means some world can still give those answers after arithmetic
  normalization. This is the approximation used for approval.

Every feasible path is possible (`feasible_possible`). The executable
approval test succeeds exactly when every possible path passes
(`refinement_spec`). For a **covered** body, every leaf of the refined plan
gives a definite observation of the optional contract. On those bodies,
checking just the feasible paths is equivalent to universal safety
(`feasible_exact`). Equal open runs therefore agree on that specification
(`feasible_coherent`). The implementation does not decide full feasibility.

## What unknown means

For a covered body, `covered_unknown` gives an equivalence. The checker
returns unknown exactly when both of the following hold.

1. Some symbolic path fails the contract after arithmetic normalization.
2. Every concrete trial in the witness suite satisfies the contract.

If the body is safe, there is a failing path that is possible but
infeasible (`feasibility_gap`). If there is a real violating trial, it
must be outside the suite (`missed_trial`). These results require no
decision procedure for determining which situation we are in.

With the same suite, two covered bodies with equal open runs find the
same first witness and agree on refutations (`covered_same_witness`,
`covered_refutation_coherent`). Changing the suite can move a verdict
between unknown and refuted. Approval is independent of the suite.

For other bodies, a hole can hide either a proof or a refutation.
`uncovered_spec` pinpoints such a hole before the first answer or just
after it. Two answers already violate the contract. The review's
`firstElement` and `hidden` examples still lose information when they
inspect a tuple. The general boundary is `unknown_spec`.

## How arithmetic is checked

[LinearKeys.v](LinearKeys.v) represents a number by a signed constant
plus a sorted list of atoms. Repeating an atom gives its coefficient.
An atom names the input or the numeric answer at a normalized call
argument. Each atom is tested for zero in the shared world. A zero
contributes nothing and every retained occurrence contributes at least 1.

Addition combines constants and sorts the combined list. A predecessor
returns zero on the zero branch and reduces the constant by one on the
positive branch. This accounts for a fact learned by testing a number
before rebuilding it. A strictly positive lower bound settles a zero test.
When the lower bound is insufficient and atoms remain, the checker asks
a shared question about the normalized expression.

`linear_laws` proves commutation and regrouping of sums and agreement
between successor and adding one. `equal_arguments` shares call questions
and payload identities for equal normal forms. `normalize_correct` and
`concrete_fixed` prove that every concrete key retains its value and every
concrete question retains its answer.

The transformation changes questions in the plan, leaving the ordered
results intact. `view_refine` interprets all the changes as a single change
of world. Consequently [the contextual laws](PathLaws.v) still hold.
`preserves_decisions` proves every definite verdict of the earlier
symbolic checker survives for any fixed suite. `witness_refine` preserves
the first witness itself. These guarantees concern the earlier symbolic
checker. The separate `verify` also reasons about tuple contents.

## Where the approximation stops

`atThree bad` doubles the input and faults only if the result is 3.
For positive `x`, the arithmetic knows that `x + x` is at least 2. After
two predecessors it can answer “nonzero” and after a third it can answer
“zero”. Those two answers together require an odd double.

`parity_boundary` proves that replacing the fault with the identity changes
no open run, yet changes unknown to proved. `parity_gap` proves that a
failing path survives normalization even though no concrete trial can
follow it. This example separates the two path predicates without any call
or tuple inspection.

It also explains why the checker still runs separately from `verify`.
The original fallback counterexample is repaired, but `parityCross`
combines the new example with a guarded call. Trying whichever checker
has an answer again loses approval under a trailing identity.
`no_fallback` rules out any selector that keeps every old approval and
every joint unknown on covered bodies while preserving that identity.
A separate example, `opaque_collision`, shows that the symbolic summary
also loses distinctions needed to recover two opposite tuple verdicts.

The arithmetic pass is a precision improvement. In the review's chain of
calls on returned numbers, the full traversal still has 138, 930 and
5,250 leaves at depths 2, 4 and 6. Repeated atoms also consume space.
The proofs place no practical bound on evaluation cost.
