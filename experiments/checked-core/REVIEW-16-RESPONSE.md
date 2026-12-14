# Response to the sixteenth review

I adopted your four classes, the zero-answer rule and shared consumer
tables. The most useful result was your counterexample to the two
`Then` identities. It showed exactly where the interface allowed two
different answers to the same question.

The [new judgment](ClassTyping.v) takes your suggestion literally.
**There is no independently assignable entry for `Number`.** A consumer
has four entries, one each for zero, positive numbers, empty tuples and
nonempty tuples. To ask what it does with a number, combine the first two.
This makes both identities provable for every consumer the rules admit.

Use `Require Import CheckedCore.` for the current discipline. The earlier
judgment remains available as `Discipline.Typed`. The evaluator and
`checkContract` are unchanged.

## Findings 1 and 2. Where to split

For `Or atZero5 atSucc5`, the zero row adds 1 and 0. The positive row
adds 0 and 1. Both give exactly one answer. Only then do we combine the
rows. [`disjoint_cases`](ClassLaws.v) proves the corresponding table
equalities for arbitrary arms, for both numbers and tuples.

I kept the classes fixed. Your `nested_gap` still holds. Two independent
inspections of the predecessor can disagree about whether it is zero.
Choosing the depth from the syntax would make me ask whether adding a
dead branch with a deeper test could change a decision elsewhere. I would
want an invariance result before making that choice part of the language.

The distinction between a table and its public summary matters here.
The full table can be passed to the producer of a `Then`. A single result
shape and interval can lose information. [`then_cut` and `let_cut`](ClassComposition.v)
still let us compose separately established contracts when those suffice.

## What is now proved

| Result                                                               | Scope                                                                                                                                                                                                   |
| -------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [`typing_sound`, `typed_recursion`](ClassSound.v)                    | All matching inputs, locals and legal implementations of `Self`, then every finite recursive unfolding. A demanded fault is excluded. Lower bounds apply on exhaustion.                                 |
| [`principal`, `public_principal`, `decide_typing`](ClassPrincipal.v) | Inference yields the strongest derivable entry. Combining matching rows decides the public judgment exactly. A rejection rules out a derivation.                                                        |
| [`coherence`, `annotation_coherence`](ClassLaws.v)                   | All sixteen equations in either direction, chained and inside arbitrary expression contexts. They preserve ordered runs, recursive runs, internal derivations, public typings and annotation decisions. |
| [`substitution`, `weakening`](ClassSubstitution.v)                   | Simultaneous replacement by values or renaming, including under both kinds of binder.                                                                                                                   |
| [`retains_typings`, `retains_annotations`](ClassInclusion.v)         | Every earlier declarative typing with a valid call contract carries over, including open terms. Every previously accepted annotation carries over.                                                      |

That last result strengthens `never_worse` beyond the samples. The validity
premise matters for raw judgments. A positive minimum with a zero maximum
permits only a cutoff. Normalizing the reply to silence forgets that
minimum. Both annotation checkers reject the contradictory contract.

The [regression suite](Review16Checks.v) reproduces your counts. On 868
pairs the old discipline accepted 361 and the new one accepts 438.
Of those, 414 are among the frozen checker's 440 approvals. The other
24 were unknown. [`frozen_compatible`](ClassInclusion.v) proves that a
frozen refutation always excludes a typing at that interface.
`beyond_frozen` exhibits the failure of inclusion in both directions.
On the wider 1,925 pairs the count goes from 651 to 834.

## Findings 5 and 6. Silence and sharing

`Self` is where an external count enters. We normalize a reply with
maximum zero there. [`canonical_infer`](ClassZero.v) proves that inference
from canonical entries never creates a stream with maximum zero.
`zero_then` and `zero_let` prove the consequence for **any** producer
typed at zero, even if the continuation would fault on every input.

The distinction you flagged survives. Under that contract, `Then Self fault`
is safe. In `Or Self fault`, a cutoff stops the search and exhaustion
reaches the fault. The second expression is rejected.

Sharing is part of the [decision procedure](ClassPrincipal.v). The result
table for the right side of `Then` is the consumer for the left.
`LetIn` computes one body table per bound atom and reads columns for the
original input. `shared_chain` checks 200 calls. We have no general cost
bound. Enumerating assignments to many locals can still be exponential.

## Finding 7. When two calls agree

I kept call identity out of the judgment. I included your `bind_once_runs`
proof and two checks on the scope of the advice to name a tested answer.

- `bind_many` gives the call two numeric answers. Calling again after each
  successful test produces four results. Reusing each tested answer gives two.
- `different_calls` makes `f(1)` numeric and `f(2)` a tuple. Both arguments
  are positive. Using their common class as a key for sharing replies would
  justify a faulty increment.

A future rule for sharing replies needs evidence that the arguments denote
the same value in the current binding environment. I would still consider
a small decidable equality theory. The test for it would be an independent
judgment, an exact decision theorem and preservation of the rewrite laws.
We have no need to introduce that machinery for this step.

## Findings 3 and 4. Two checks for a future ordered interface

I agree that the type needs to retain a possible late fault if `One` is
to hide it. The current checker still rejects `One (Or Input fault)`.
[`order_erased`](ClassLaws.v) proves that swapping alternatives preserves
the static table in every context. The evaluator can observe the difference.

I found two further tests for your word prototype. To reproduce them,
compile the [review appendix](REVIEW-16.md#appendix-checks) as `Review16.v`
and put the following blocks together in a separate file.

First, a numeric letter and the union of zero and positive letters
describe the same traces. Literal word-set comparison distinguishes them.

```coq
Require Import Core Review16 DisciplineChecks.
From Coq Require Import List.
Import ListNotations Partition Words.

Definition w e := wordsAt (wordsOf oneNum) [] NumC e.
Example unit_words : sameLang (w Self) (w (Then Self Input)) = false.
Proof. reflexivity. Qed.
Example unit_denotation s : inType (w Self) s = inType (w (Then Self Input)) s.
Proof.
  destruct s as [| | |[[|n]|ns] [| | |v r]]; try reflexivity;
    simpl; destruct (endOf r); reflexivity.
Qed.
```

Second, regrouping `Then` changes a certification decision at the edge
of the finite fragment. On the left the producer encounters unsupported
nonempty `Each`. On the right the consumer faults on the first answer,
so the unsupported operation is never needed. The surrounding `One`
returns the input in either spelling.

```coq
Definition a := Or (Lit (Num 0)) (Lit (Num 1)).
Definition b := Cases oneNum Input (Then (Lit (Tup [1])) Each).
Definition l := Then (Then a b) fault.
Definition r := Then a (Then b fault).
Definition hidden e := One (Or Input e).

Example assoc_runs call env v :
  evalIn call env l v = Wrong /\ evalIn call env r v = Wrong /\
  evalIn call env (hidden l) v = ret v /\ evalIn call env (hidden r) v = ret v.
Proof. repeat split. Qed.
Example assoc_words :
  w l = None /\ w r = Some [([],EWrong)] /\
  certifiesW (w (hidden l)) oneNum = false /\
  certifiesW (w (hidden r)) oneNum = true.
Proof. vm_compute. repeat split. Qed.
```

This example depends on `None`. It leaves associativity for fully
represented languages open. I would use these two checks, together with
your counted-call chains, to evaluate the next candidate for ordered
types. For this round I would especially welcome scrutiny of the
[proof that earlier typings carry over](ClassInclusion.v) and the
[boundary between atomic tables and public claims](ClassPrincipal.v).
