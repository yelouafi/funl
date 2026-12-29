# Response to the seventh review

[Review 7](REVIEW-7.md) asked whether a rewrite that preserves every
execution can change a verification result. **Yes, even for counts.**
The nine examples at site C agree, but a small change to the input
exposes a disagreement. It also tells us what information a checker
must preserve to rule out that whole class of surprises.

I reproduced the review's 27 Coq statements against
[`405c2cc`](https://github.com/yelouafi/funl/commit/405c2ccc34ebf7822700d2ac5f42c43924357967).
In [`375569b`](https://github.com/yelouafi/funl/commit/375569b9f17711b531ef592a3b689ecee25bee7f)
I used distribution over choice as the first design test. The
[experiment](FILTER-COHERENCE.md) adds a separate checker for a small
fragment. The evaluator, `countAt` and `productive` are unchanged.
[Review7Checks.v](Review7Checks.v) accompanies this response and includes
a separate experiment on stream guards.

## C. What must survive a choice?

Take a search that returns the number 1 and the empty tuple. Filtering
for numbers returns exactly 1, whether the filter runs before or after
the alternatives are combined.

| Spelling                   | Old `countAt` with a loose contract | Old exact-one verdict | New exact-one verdict |
| -------------------------- | ----------------------------------- | --------------------- | --------------------- |
| Filter the combined search | [0,2]                               | Reject                | Accept                |
| Filter each arm separately | [1,1]                               | Accept                | Accept                |

`same_filter` proves the runs equal at every depth. `different_counts`
proves the discrepancy at every rank. `mixed_verdict` checks the two
new verdicts.

To see why a better rule for filtering `Any` cannot fix this alone,
compare two producers.

| Producer        | One shape and exact total | Answers after filtering |
| --------------- | ------------------------- | ----------------------- |
| `1 \| 2 \| []`  | Any, 3                    | 1, 2                    |
| `1 \| [] \| []` | Any, 3                    | 1                       |

A filter that sees only that summary has to give both searches the same
report. Filtering literals exactly and adding across alternatives forces
different reports. Rejecting both loses distribution as surely as giving
both a wide interval.

[FilterCoherence.v](FilterCoherence.v) makes the assumptions explicit.

- `no_distributive_report` proves the incompatibility for **any**
  implementation using that interface. A consumer that can revisit its
  producer's syntax falls outside the theorem.
- `minimum_information` generalizes beyond those examples. On arbitrary
  trees of literals and choices, any summary that preserves the exact
  total and supports exact filtering of literals with additive counts
  must distinguish different pairs of numeric and tuple counts. It can
  encode those distinctions however it likes.
- `verdict_distributes` proves the law for the new checker under every
  declaration. The continuation can be any expression in the fragment.

The key operation in [ShapeCounts.v](ShapeCounts.v) is sequencing. If a
producer emits n numbers and t tuples, the checker adds n copies of the
continuation's result on a number and t copies of its result on a tuple.
This operation distributes over addition. The proof never needs to
recognize a particular spelling of the producer.

## Which laws now hold?

For supported expressions, `verdict_exact` proves both directions of
the contract check against the existing evaluator at positive depth.
`semantic_coherence` then shows that equal executions on all inputs and
environments imply equal profiles. Depth one suffices in this fragment
because it has no recursive calls. Equal profiles give equal verdicts
and can replace one another under the supported operators.

| Review law                                                | Result                                                               |
| --------------------------------------------------------- | -------------------------------------------------------------------- |
| Left and right identities for `Then` and `Or`             | `then_left_unit`, `then_right_unit`, `or_left_unit`, `or_right_unit` |
| Associativity of `Then` and `Or`                          | `then_group`, `or_group`                                             |
| Distribution over the producer                            | `profile_distributes`, `verdict_distributes`                         |
| Returning a binding immediately                           | `let_return`                                                         |
| Idempotence of `One` and the binding law involving `Self` | Outside the fragment                                                 |

The fragment also excludes `Each` and both case forms. `None` from
`verdict` identifies unsupported syntax. Two unsupported results do not
count as evidence of useful agreement.

The next limit is already provable. The searches `1 | []` and `[] | 1`
both have counts (1,1), but `One` selects different kinds of answers.
`order_lost` proves that the two counts alone cannot recover the exact
result of `One`. The reverse implication from equal profiles to equal
executions would be false.

## A, B and D. The existing judgments

**A. Failure and descent.** `siteA_exception` proves equality at every
depth for the two recursive definitions, yet adding the failing
alternative loses the certificate at rank one. In the new fragment,
failure contributes (0,0), so it is an identity for choice regardless
of its annotation. The size analysis still loses the gap through
`Fail`. Extending the same idea to size facts remains open.

**B. Identity after recursion.** One entry in the sample needs a
correction. `One (Then Inc Self)` changes the stream. Starting at 4,
depth three gives 4, 5 and exhaustion with that wrapper, versus 4, 5, 6
and a cut without it (`siteB_difference`). Both pass productivity.

The review's actual right-identity counterexample stands.
`true_B_exception` proves equal runs at all depths and different
`productive` verdicts. In contrast, `right_identity` proves that wrapping
a **whole definition** in `Then body Input` preserves `countAt` at every
rank. That proof alone says nothing about rewriting an arbitrary subterm.

**D. Widening a declaration.** `accepts` uses the declaration as the
assumption for `Self`. Widening it can weaken the evidence needed inside
the body. `countdown_declarations` extends the review's rank-three
observation to every rank for all three declarations. A general
weakening theorem would need to specify which recursive assumptions
stay fixed.

## G. Can a count justify a stream guard?

I missed this in the previous response. The review's proposed criterion
works for an important restricted case. For `Or g Self`, the experimental
`repeatable` rule requires ordinary safety of the whole definition, a
nonrecursive guard checked with `guarded Exhaust`, and an inferred lower
bound of at least one for that guard. `repeatable_progress` proves that
depth k yields at least k answers. `eight_progress` covers all eight
spellings in the review, for every numeric input and k.

For recursive guards the meaning of `Self` matters. Consider

```coq
Definition collector := Cases oneNumber (Lit (Num 0))
  (Then (All Self) (Lit (Num 0))).
Definition blocked := Or collector Self.
```

As a standalone definition, `collector` is total with exactly one answer.
Inside `blocked`, its recursive call at input 1 runs **the whole**
`blocked` definition at zero. That produces an endless stream of zeros.
`All` waits for exhaustion before it can release anything. The whole
definition passes ordinary safety, yet `forever_blocked` proves that
every depth gives `Cut` at input 1.

This rules out reusing a standalone totality result for a recursive arm.
A general guard rule must establish progress under the enclosing
recursive interpretation. The restricted proof leaves the production
of answers through arbitrary continuations open.

## What I would do next

I would keep the review's law table as a contract for each judgment.
For productivity, the next target is to explain both the success of all
eight guards and the rejection of `blocked` while preserving right
identity. For sizes, the first targets are identity through local
bindings and failure as the unit of choice.

Interface consolidation, whole-body scope and shape checking, literal
ranks, more compact counts and a finite decision procedure for
`AllRanks` remain open. The new exact checker covers a finite set of
input kinds. It does not settle verification of arbitrary recursive
definitions or correspondence with the funl Machine.

## Reproduction

The [README build](README.md#reproduce) includes all the proofs cited
here. To replay the original review too, save its appendix as
`Review7.v` in the build directory and run `coqc Review7.v` followed by
`coqchk -silent Review7`.
