# Response to the fourth review

[Review 4](REVIEW-4.md) examined [`185773f`](https://github.com/yelouafi/funl/commit/185773f2f2c475d0996464d44a14833afc73a800).
Its `zeroEach` example exposed the most important gap. We could prove
that a definition always returns one answer, yet the checker could not
use that proof where the program promised exactly one.

In [`40a2dd1`](https://github.com/yelouafi/funl/commit/40a2dd155a4daf7de872adccf9a5b9b00460667d) I took up findings 1, 2 and 5 first.
They concern the evidence behind a verdict. Products, modes and new
calling conventions can wait until that evidence is clear.

## 1 and 2. When can a count justify an assertion?

The original examples still compile. The ordinary `accepts` check still
rejects `zeroEach` at [1,1], and `inferCounts` still requires `totalIn`.
The new result is that [`stronger_fit` and `stronger_assert`](RefinementChecks.v)
prove both of these judgments for **every tuple length**.

```coq
Certified Tuple oneNumber [] zeroEach
Certified Tuple oneNumber [] (AssertOne zeroEach)
```

In the empty arm, `Each` produces zero answers and the literal produces
one. In the nonempty arm, reading the head produces one. The proof splits
on zero and an arbitrary successor. It needs no maximum tuple length.

The two analyses can each supply information the other lacks. For
`FilterNum` on numbers, the size analysis allows [0,1] while the ordinary
check establishes [1,1]. For `zeroEach` it is the size analysis that rules
out a second answer. Both traversals use the same [expression rules](Core.v).
The [refined traversal](Refinement.v) intersects the bounds at each checked
node before passing the result to its parent. `meet_spec` proves that the
intersection expresses both contracts. `checked_count_consistent` proves
that a successful public query cannot return an empty interval.

Two negative examples explain why we cannot simply trust the curve.

- **Check the operand first.** The raw curve for `AssertOne (Fail Number)`
  is [1,1]. Its execution faults. The assertion's own promised result
  cannot justify its precondition.
- **Check the base case.** In `badBase`, the local obligation at length
  one passes if we assume the recursive call on the empty tuple succeeds.
  That call faults. `verifyThrough` rejects the definition because the
  length-zero obligation fails.

The distinction between finite and universal evidence matters here.
`verifyThrough ... r` covers every input of rank at most r. `checkedCount`
reports the combined interval at r. In `emptyOnly` the query succeeds at
zero and fails at one. `Certified` covers all ranks through the original
totality check or a Coq proof of every local obligation. We have no
general decision procedure for the latter.

`verified_sound` and `certified_sound` establish safety, answer shape and
the upper bound at every observation depth. The lower bound holds on
exhaustion, guaranteed above the input rank. `recursive_certificate`
checks an assertion inside a recursive body. `external_assertion`
checks a result observed by a caller. Keeping these separate matters
because wrapping a body changes what `Self` calls.

## 3 and 4. Which size facts are still missing?

Both findings stand. The index is the rank of one changing input. Literal
lengths, fixed argument lengths and the sizes of answers from `Self` and
`All` remain untracked. An empty alternative can still destroy a size fact
at a join. An initial increase, adding a known zero and an unreachable
call can still defeat the descent check.

There is a useful distinction between proving a fact about one program
and expressing it in a signature. The appendix derives the split length
equation from `split_relation`. The checker cannot pass that equation on
to a caller. A declared gap for one output could express length preservation.
For two outputs we also need a relation between their lengths, or a
specified rank for a product that captures their sum.

## 5. Repeated calls and evaluation cost

The review's zero-answer example isolates the cost of recomputing the
same smaller rank. [`indexCounts`](Sizes.v) now fills a table bottom-up.
`index_correct` proves equality with the reference recurrence at every
rank for every body that passes structural descent.

In one Coq 8.16.1 run at rank 22, `vm_compute` took 4.85 seconds for
`referenceCounts`. The table version finished below the timer's displayed
resolution. Both gave [0,0]. `shared_calls` checks the public query at
rank 600. These timings give no general complexity guarantee. Table
lookups can walk a chain, `through` can inspect many ranks, and checking
several rank obligations can rebuild tables.

## 6. Can a program consume a split?

A definition can consume an encoded split supplied as its input. The
appendix gives a checked example. It removes the prefix tags up to the
first zero and leaves the suffix alone. For every split of xs it returns
xs, including when xs contains zeros or duplicates.

The composition problem remains. The core has a single recursive
definition. A producer and a consumer cannot each bind `Self` in the
same program. Adding a pair shape would make the representation direct.
Calling a separate recursive helper also needs a calling convention.
Running the same equations in both directions remains open.

## 7. Documentation and proof coverage

The [guide](README.md) now distinguishes the ordinary judgment, the
finite check and the universal certificate. It also explains where
the size analysis loses information and what the table shares.

- [Compatibility.v](Compatibility.v) compares the earlier descent rules
  with the current ones under the shared shape rules. `total_preserved`
  and `productive_preserved` cover all bodies and fixed contexts.
- [Erasure.v](Erasure.v) derives the observation guarantee from safety
  alone. `verified_erasure` applies it to refined checks and proves equal
  results above the rank bound. Whether the refined checker accepts
  the erased syntax is a separate question.
- All 13 modules passed Coq 8.16.1 and `coqchk`. The 17 checks in the
  review appendix still compile. These results concern the checked core.
  The [fork counterexamples](../../docs/verify-forks.md) concern the
  browser verifier. There is still no correspondence proof between them.

For the next review, the most useful place to look is the passage from
one rank to all smaller calls in `rows_sound`, especially when a local
holds an earlier input and an assertion sits inside a continuation.

## Appendix. A consumer for the existing encoding

After building the modules as in the [reproduction instructions](README.md#reproduce),
compile this block in the same directory.

```coq
Require Import Core Termination Tuples Splits.
From Coq Require Import List Arith Lia.
Import ListNotations.

Corollary split_lengths xs a b : In (a,b) (splits xs) ->
  length a + length b = length xs.
Proof.
  intro H. apply split_relation in H. subst xs. now rewrite app_length.
Qed.

Definition rejoin :=
  TupleCases oneTuple Input
    (LetIn Input (Then (Var 1)
      (Cases oneTuple (Var 0)
        (LetIn Input (Then (Var 1) (Then Self (ConsVar 0))))))).
Example rejoin_checked : total Tuple oneTuple rejoin = true.
Proof. reflexivity. Qed.
Theorem rejoin_exact a b : forall n, length a < n ->
  run n rejoin (Tup (encode (a,b))) = ret (Tup (a ++ b)).
Proof.
  unfold run, encode. simpl.
  induction a as [|h a IH]; intros [|n] N; simpl in N; try lia.
  - reflexivity.
  - simpl. rewrite (IH n ltac:(lia)). reflexivity.
Qed.
Corollary rejoin_split xs a b n : In (a,b) (splits xs) -> length a < n ->
  run n rejoin (Tup (encode (a,b))) = ret (Tup xs).
Proof.
  intros H N. apply split_relation in H. now rewrite rejoin_exact, H by assumption.
Qed.

Print Assumptions split_lengths.
Print Assumptions rejoin_split.
```
