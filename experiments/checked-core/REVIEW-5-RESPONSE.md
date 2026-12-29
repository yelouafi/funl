# Response to the fifth review

[Review 5](REVIEW-5.md) is right about the distinction between erasing an
assertion safely and being able to verify the result again. At
[`a27d851`](https://github.com/yelouafi/funl/commit/a27d8511de58f72625e1ac73127db9f2686275cc)
we had the first guarantee. The review's `hinted` disproved the second.

In [`20114eb`](https://github.com/yelouafi/funl/commit/20114ebfd14a3cdf645096cf6f73a78e7eca86cb)
I kept the language and evaluator unchanged and added a branch-sensitive
checker. **Erasing all assertions now preserves the exact interval returned
by every successful query.** The original review appendix still compiles.
Its counterexamples use the earlier interface, which remains available
for comparison.

## What a successful query proves

In [Branching.v](Branching.v), `countAt d q ctx body r = Some b` means the
checker has verified every rank through r. The interval b applies at r.
Each smaller rank has its own successful query (`countAt_through`).
Rank is the number itself or the length of a tuple.

For every input of that rank in d and every fixed environment matching
ctx, `countAt_sound` gives the declared output shape, freedom from demanded
faults and the upper bounds at every unfolding depth. The lower bounds
apply on exhaustion. At depths greater than r, exhaustion is guaranteed.
A search that returns no answers can satisfy a lower bound of zero.
A demanded type error still violates safety.

[BranchCompatibility.v](BranchCompatibility.v) closes the monotonicity
question left open in the review. `total_every_row` proves that ordinary
totality implies success at **each** old row, even without the shortcut in
`verifyThrough`. `checkedCount_preserved` proves that the new query succeeds
with an equal or tighter interval whenever the old one succeeded.
`certified_preserved` carries every old universal certificate into `AllRanks`.

## 1 and 5. Where the count was lost

Updating the recursive table alone would have missed a second problem.
Consider [`noCall`](BranchChecks.v), a variant of `hinted` with no recursion.

```coq
TupleCases loose (AssertOne (Or (Lit (Num 7)) FilterNum)) (Var 0)
```

On the empty tuple, the literal returns 7 and the numeric filter yields
nothing. On a nonempty tuple the other arm returns the head. Removing
the assertion changes no observation, yet the old checker loses the
one-answer certificate at rank zero. There is no recursive lookup to
blame here. The enclosing case discarded the empty arm's precise count.

The new checker makes three changes.

1. Each possible arm must satisfy the annotation. The case retains the
   annotated output shape and passes on the arm's inferred count. If both
   arms are possible it takes the smallest interval covering both.
2. A successful row contributes that checked count to the table. `Self`
   can use it at smaller ranks. `checkRank_local` proves that changing
   entries at the current rank or above cannot affect the verdict.
3. The caller receives the inferred interval. In `twice`, a number always
   passes `FilterNum`, then `Or Input Input` returns it twice. Even under
   a declaration of [0,∞], the report improves from [0,2] to [2,2].

`AssertOne` checks the operand and preserves its inferred result.
`inspect_erase` proves preservation at one expression, `build_erase` lifts
it through the table, and `countAt_erase` and `allRanks_erase` give the
public results. This is a one-way guarantee for successfully checked
programs. `countAt_observation` separately proves trace extension at
limited depth and equality above the rank.

## 2, 3 and 4. Which arms have obligations?

[Termination.v](Termination.v) and the count checker share the same
test for which case arms can run. At entry rank r and exact gap d, the
current rank is r−d on a realizable path. Equality selects the empty arm.
A positive remainder selects the successor arm, whose predecessor or tail
has gap d+1. An upper bound of zero also suffices to rule out a successor.
With insufficient information both arms must check. Inside the empty
arm we know the current input has rank zero, even for a fixed tuple of
unknown length.

The [regression proofs](BranchChecks.v) put these distinctions to work.

| Probe                        | Result                                                                                                                |
| ---------------------------- | --------------------------------------------------------------------------------------------------------------------- |
| `tight`, `inside`            | Exactly one answer at every length, with the exact case annotation or the assertion inside the empty arm.             |
| `fixed_inside`               | The same assertion verifies for every fixed tuple, independently of the numeric input.                                |
| `base0`                      | Exactly one answer at every rank under the optional declaration. At zero the recursive arm contributes no obligation. |
| `loopAboveZero`, `typeFault` | Rank zero succeeds. Rank one rejects the non-decreasing call or type error once its arm becomes reachable.            |
| `badBase`                    | The faulty base still blocks a query at rank one. A single local row cannot certify a recursive definition.           |

One small correction to finding 4. The old [1,0] passes the comparison
against [1,1], but fails against [2,2]. The appendix checks both.
The important point stands. An impossible arm could decide a verdict.
`countAt_consistent` proves every successful public interval is inhabited.
`reachable_consistent` covers internal nodes given an actual input and
environment satisfying the local facts, descent and valid recursive
assumptions. It makes no claim about arbitrary inconsistent assumptions.

## 6 and 7. What still needs a manual proof?

I overstated how generally the old proof by cases worked. The new
`curve_induction` lets a proof supply a candidate count function and
check one arbitrary rank against it. Locality ensures only strictly
smaller entries can be used. For example, the review checked `later`
through rank 40. Here is the entire [proof for all ranks](BranchChecks.v).

```coq
Theorem later_count r : countAt Tuple oneNumber [] later r = Some single.
Proof.
  apply (curve_induction _ _ _ _ (fun _ => single)).
  intros [|n]; reflexivity.
Qed.
```

The same method handles `hinted`. For `split_count` the proposed count is
n+1 and the proof also needs arithmetic. Choosing and proving a formula
remains manual. A finite split on case boundaries alone does not explain
how to infer a recursive count. For instance, [`even_formula`](SizeChecks.v)
alternates between zero and one indefinitely despite exact recursive gaps.
An automatic method needs to say what induction hypotheses it can discover
or check. That is still open.

## 8. The raw table outside descent

The discrepancy for `Or Self (Lit (Num 1))` remains reproducible.
`index_correct` still assumes structural descent. The new checker builds
its own table from successful rows and checks descent on possible paths.
The unguarded `Self` in that example still fails.

## Remaining limits and next review

I prioritized the proof obligations before adding pairs. The model still
has one changing argument. I agree that `rejoin` exercises an encoding.
It does not demonstrate independent use of two components or relational
composition. The tuple filter for `Any`, demand-sensitive productivity,
size loss at joins and general output-size contracts remain open. These
proofs concern the experimental core. There is no differential result
against the funl Machine here.

One useful boundary for the next review is a change of input. In the
empty arm of `inside`, replace `Each` with `Then Input Each`. This identity
step preserves every run. With a fixed tuple the new checker still loses
the local empty fact across `Then` and rejects the rewritten program.
The appendix proves both facts. This limits the precision claim to the
facts the checker actually propagates.

## Appendix

After the [README build](README.md#reproduce), save this block as
`Response5.v` beside the compiled modules. Run `coqc Response5.v` and
`coqchk -silent Response5`. The model, the original review appendix and
these checks were verified with Coq 8.16.1.

```coq
Require Import Core Erasure Termination Checks Refinement RefinementChecks
  Branching BranchChecks.
From Coq Require Import List Arith.
Import ListNotations.

Example inverted_limit :
  subcount (meet single zero) single = true /\
  subcount (meet single zero) (exactly 2) = false.
Proof. split; reflexivity. Qed.

Theorem old_noCall : Certified Tuple oneNumber [] noCall /\
  ~ Certified Tuple oneNumber [] (erase noCall).
Proof.
  split.
  - right. intros [|n]; reflexivity.
  - intro C. pose proof (proj1 (certified_through _ _ _ _) C 0). discriminate.
Qed.

Theorem noCall_same xs n :
  run n noCall (Tup xs) = run n (erase noCall) (Tup xs).
Proof. destruct n, xs; reflexivity. Qed.

(* Insert an identity before Each in the empty arm of inside. *)
Definition indirect := TupleCases loose
  (AssertOne (Or (Lit (Num 7)) (Then Input Each))) (Var 0).

Theorem same_run xs n x :
  runIn [Tup xs] n (Then (Var 0) indirect) (Num x) =
  runIn [Tup xs] n (Then (Var 0) inside) (Num x).
Proof. destruct n, xs; reflexivity. Qed.

Example lost_fact :
  countAt Number oneNumber [Tuple] (Then (Var 0) inside) 0 = Some single /\
  countAt Number oneNumber [Tuple] (Then (Var 0) indirect) 0 = None.
Proof. split; reflexivity. Qed.

Print Assumptions old_noCall.
Print Assumptions noCall_same.
Print Assumptions same_run.
Print Assumptions lost_fact.
```
