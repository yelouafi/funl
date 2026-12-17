# When does sharing an answer help?

**If two uses must agree, bind the answer once and read the local.**
The checker tracks the class of a local through both reads. It analyzes
two copies of a search independently, even without recursion.

When changing an existing program, the position of the copies matters.

| Where the copies occur                               | Sufficient condition for sharing to preserve runs and every approval |
| ---------------------------------------------------- | -------------------------------------------------------------------- |
| Two alternatives of `Or` in the three rewrites below | [`shareable P`](SetSharing.v)                                        |
| Two consecutive bindings of the same search          | [`unchanged_by_one P`](SetBinding.v)                                 |

The second condition implies the first. All three collectors (`One`,
`AssertOne`, `All`) satisfy both. The [counterexample](#when-sharing-loses-a-count)
shows why we need to distinguish the two questions.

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

## Sharing across alternatives

Suppose `shareable P` holds. Each arrow goes from copied to shared. The
checker performs no source rewrite.

```text
Or (Then P b)  (Then P c)   →  Then P (Or b c)
Or (LetIn P b) (LetIn P c)  →  LetIn P (Or b c)
Or (LetIn P b) P            →  LetIn P (Or b (Var 0))
```

In the second and third lines the body of each `LetIn` sees the original
input with a new local. Keeping the binding in the same scope matters
for programs that already use locals.

[SetSharing.v](SetSharing.v) proves these statements for arbitrary
consumers. Following [Review 21](REVIEW-21.md), we can establish the
premise for inputs, literals, locals, failure and collectors. Numeric
and tuple case splits, sequencing and local binding preserve it when
their parts satisfy it. In particular, `d` itself qualifies. Remove
both occurrences of `One` from the copied example and the single `One`
from the shared one. The same verdict gap remains
([`plain_copy_rejected`](Review21Checks.v)).

`share_then`, `share_let` and `share_local` give the three arrows.
`sharing_in_context` lifts each result through every source context,
including binders and multiple uses. It guarantees

- Equal runs, including every recursive unfolding depth and fixed environment.
- Preservation of every `SetTyped` claim and every positive `checkSets` verdict.

`shareable` has two requirements. At execution time, if the search gives
an answer, it must finish immediately afterward. At verification time,
giving one result to both alternatives must be at least as precise as
analyzing them with independent copies. The second requirement, `shares`,
compares both the first answer and the full search for arbitrary
consumers. The closure proofs above let us establish it compositionally.

Two boundaries explain the premise.

- An arbitrary multi-answer search can change the order. If `P` gives 1
  then 0, `b` returns its input and `c` returns 2, the first arrow would
  change `1, 0, 2, 2` into `1, 2, 0, 2`
  ([`multi_answer_order`](SharingBoundary.v)).
- Even `(Number,single)` allows a zero followed by a cutoff. With two
  identity consumers the copied spelling gives zero and cuts before
  reaching the second alternative. The shared spelling gives zero
  twice and then cuts ([`single_is_insufficient`](Review20Checks.v)).

## Sharing across consecutive bindings

Here the second evaluation takes place **inside** the first binding.
The body can inspect both values together.

```text
repeated = let x = P in let y = P in body(x, y)
reused   = let x = P in let y = x in body(x, y)
```

Both copies of `P` must read the same input and outer locals. The model
uses numbered locals, so [`repeatBinding`](SetBinding.v) shifts free
indices in the second copy. Without the shift, adding the outer local
2 to input 1 twice can produce 3 and then 4. The second copy would
read the newly bound 3 ([`capture`](Review21Checks.v)).

The execution requirement from `shareable` already gives equal runs
(`second_binding_runs`). For typing we prove a sufficient condition.
**Wrapping `P` in `One` must leave both its runs and its interface
unchanged.** This is `unchanged_by_one`. We have proved it for the same
basic producers and closure operations listed above, including `d`.

Why does this work? Suppose `P` can give zero or the empty tuple.
With independent evaluations the checker considers four pairs of
classes. With one shared value it needs only `(Zero, Zero)` and
`(Empty, Empty)`. The proof in [`second_binding`](SetBinding.v) shows
that restricting the pairs this way preserves existing approvals for
every body. `sharing_in_context` lifts that result to surrounding
programs. [`twice_verdicts`](Review21Checks.v) shows a strict gain for
both `d` and `One d`.

## When sharing loses a count

[BindingBoundary.v](BindingBoundary.v) gives a closed producer that
satisfies `shareable` but fails the stronger condition. In pseudocode,

```text
P          = take the first element of [1]
             if it is zero, give 0 twice, otherwise give 1 once
body(x, y) = if x + y is zero, give 0 once, otherwise give 0 three times
```

In execution `P` always gives 1, so either spelling gives exactly three
zeros. The checker remembers that `[1]` is nonempty. `Each` forgets the
element, so the analysis also considers the branch giving two zeros.

| Spelling | How the two-zero branch contributes                                                                              | Inferred count |
| -------- | ---------------------------------------------------------------------------------------------------------------- | -------------- |
| Reused   | Each zero is paired with itself. Each pair gives one answer.                                                     | 2 to 3         |
| Repeated | Each outer zero can meet two inner zeros or one positive number. That gives two or three answers per outer zero. | 3 to 6         |

The positive outer branch gives three answers with reuse and three to
six with repetition. Combining the branches gives the intervals above.
Sharing loses **at least three**. Copying loses **at most three**.
Both intervals include the actual count. This refutes the extension of
the `Or` rule to a second binding under `shareable` alone
(`no_general_arrow`).

### Checking every output claim

All 24 claims sampled by Review 21 agree on this example. The
[new comparison](SetClaims.v) asks about the two endpoints separately.
For a numeric stream with bounds 3 to 6, it tests a numeric result
with at least 3 answers and a numeric result with at most 6. Together
they imply every public claim that the stream can satisfy. For silence
it tests all three shapes at zero answers. An unproved result has no
approvals to lose.

```coq
Require Import DisciplineChecks SetCore BindingBoundary.
From Coq Require Import List.
Import ListNotations.

Eval vm_compute in lostApproval oneNum [] Number twice reuse.
(* Some (Number, B 3 None) *)
Eval vm_compute in lostApproval oneNum [] Number reuse twice.
(* Some (Number, B 0 (Some 3)) *)
```

For a fixed call contract, locals and input shape, `lostApproval`
returns a concrete lost claim or `None` exactly when every approval
carries over. The proof covers arbitrarily large and unbounded counts.
The [optional sweep](README.md#reproduce) still samples programs and
runs. Equality of run samples alone cannot establish a rewrite law.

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

This proves a limitation for **this example**. The depth-one semantic
predicate itself accepts `copied` and distinguishes it from the changed
program ([`semantic_not_stable`](Review21Checks.v)). The current input
partition puts 1 and every larger number in the same class. Separating
them would distinguish these producers. The theorem leaves open which
other rejections of copied searches are forced.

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
