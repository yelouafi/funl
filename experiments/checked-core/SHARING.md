# When does sharing an answer help?

**If two alternatives need the same answer, produce it once.** For the
three rewrites below, sharing a collector's result preserves execution
and every existing typing. Copying it can lose a typing.
[Review 20](REVIEW-20.md) found this even in a program with no recursion.

## One search, three spellings

Use the search `d` from [the answer-set example](ANSWER-SETS.md).
It returns zero on inputs 0 and 1, and the empty tuple on larger numbers.
For these two possible results, `keepNum` keeps zero and `keepEmpty`
keeps the empty tuple. Each filter fails normally on the other result.

```text
shared = Then (One d) (Or keepNum keepEmpty)

copied = Or (Then (One d) keepNum)
            (Then (One d) keepEmpty)

bound  = LetIn (One d) (Or (Then (Var 0) keepNum)
                           (Then (Var 0) keepEmpty))
```

All three have the same runs. On any numeric input exactly one
alternative gives an answer. Here is how the rules count them.

| Spelling | What the rules know                                                                                      | Count  |
| -------- | -------------------------------------------------------------------------------------------------------- | ------ |
| `shared` | For zero the counts add to 1 + 0. For the empty tuple they add to 0 + 1.                                 | 1      |
| `copied` | On a positive input each copy can supply either class. Each alternative gets a separate count of 0 to 1. | 0 to 2 |
| `bound`  | Both reads of local zero use the same class in each assignment.                                          | 1      |

Run this after the [build](README.md#reproduce).

```coq
Require Import DisciplineChecks SetCore SharingBoundary.
From Coq Require Import List.
Import ListNotations.

Eval vm_compute in checkSets oneNum [] Number shared (Any,single).
(* true *)
Eval vm_compute in checkSets oneNum [] Number copied (Any,single).
(* false *)
Eval vm_compute in checkSets oneNum [] Number bound (Any,single).
(* true *)
```

## What can be rewritten safely?

Let `P` be `One a`, `AssertOne a` or `All a`. Each arrow goes from
copied to shared. The checker performs no source rewrite.

```text
Or (Then P b)  (Then P c)   →  Then P (Or b c)
Or (LetIn P b) (LetIn P c)  →  LetIn P (Or b c)
Or (LetIn P b) P            →  LetIn P (Or b (Var 0))
```

In the second and third lines the body of each `LetIn` sees the original
input with a new local. Keeping the binding in the same scope matters
for programs that already use locals.

[SetSharing.v](SetSharing.v) proves these statements for arbitrary
operands. `shareable_collector` establishes the common premise.
`share_then`, `share_let` and `share_local` give the three arrows.
`sharing_in_context` lifts each result through every source context,
including binders and multiple uses. It guarantees

- Equal runs, including every recursive unfolding depth and fixed environment.
- Preservation of every `SetTyped` claim and every positive `checkSets` verdict.

At execution time a collector can give one answer and finish, or stop
without producing an answer. Therefore, when both consumers run, both
receive the same value. The static proof uses a separate fact. For each
possible class it combines the two consumer results before joining the
possibilities. This is at least as precise as joining each consumer's
possibilities independently and then combining the results. The proof
tracks both the first answer and the full search.

Two boundaries explain the premise.

- An arbitrary multi-answer search can change the order. If `P` gives 1
  then 0, `b` returns its input and `c` returns 2, the first arrow would
  change `1, 0, 2, 2` into `1, 2, 0, 2`
  ([`multi_answer_order`](SharingBoundary.v)).
- Even `(Number,single)` allows a zero followed by a cutoff. With two
  identity consumers the copied spelling gives zero and cuts before
  reaching the second alternative. The shared spelling gives zero
  twice and then cuts ([`single_is_insufficient`](Review20Checks.v)).

## Why the checker has to reject the copied example

Consider a second producer, `flipped`. It agrees with `d` at zero and
reverses the results on positive inputs. The current interface sees
the same possibilities for each producer, even after arbitrary
consumers. Replace only the second copy of `d` with `flipped`.

| Input     | `d` | `flipped` | Answers with two copies of `d` | Answers after replacing the second copy |
| --------- | --- | --------- | ------------------------------ | --------------------------------------- |
| 0         | 0   | 0         | 1                              | 1                                       |
| 1         | 0   | ()        | 1                              | 2                                       |
| 2 or more | ()  | 0         | 1                              | 0                                       |

[SharingBoundary.v](SharingBoundary.v) proves that the two producers
have equal interfaces (`same_flipped`) and so do the two complete
programs (`same_mix`). The changed program violates the exact-one
claim on inputs 1 and 2 (`actually_mixed`).

`forced_rejection` applies to **any** approval procedure that respects
this interface and is sound for the exact-one claim on numeric inputs.
Even soundness at unfolding depth one suffices. Approving the copied
example would require approving the changed program too.
`copied_rejected` instantiates this argument at `SetTyped` for every
call contract.

## The open question is correlation

The current discipline distinguishes the class of a bound answer.
It has no general way to record that two occurrences compute the same
value on the same input. Two calls to `Self` are one instance of this
limit. More precise call contracts alone cannot fix the call-free example.

A future experiment could carry equations between results or use a
finer partition of inputs. A useful test would be to accept `copied`
at exactly one answer while rejecting the version with `flipped`.
Such a proposal must explain which producers its interface now
distinguishes, how the new information composes through binding and
choice, and which rewrite laws it preserves. The reference model adds
no assumption that repeated searches agree.
