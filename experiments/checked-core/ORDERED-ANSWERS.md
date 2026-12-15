# Which answer reaches the caller first?

`one{1 | ()}` returns a number. Reverse the choice and it returns an empty
tuple. The [four-class baseline](DISCIPLINE.md) gives both expressions
the same type, exactly one answer of shape `Any`. That loses the information
a caller needs before it can safely increment the result.

The ordered experiment can prove the first result positive and the second
an empty tuple. It uses the same evaluator and recursive contracts. It
changes what the checker remembers about a search.

This page covers the earlier seven-category version. The [reference judgment](ANSWER-SETS.md)
keeps exact sets of answer classes at a collector. Both versions now have
[declarative rules](OrderedRules.v).

## The test that shaped the design

Let `bad` mean an attempt to increment a tuple. Consider two producers and
a client that keeps only numbers and stops at the first one.

| Producer         | First raw answer | First result after the filter | Whole search |
| ---------------- | ---------------- | ----------------------------- | ------------ |
| `() \| 1 \| bad` | Empty tuple      | 1                             | Fault        |
| `() \| bad \| 1` | Empty tuple      | Fault                         | Fault        |

Both the full effect and the first raw answer agree. Adding a first-answer
field to a public type would still leave the client unable to tell these
producers apart. The distinction appears **after applying the filter**.
The ordered checker accepts exactly the first client. See
[`beyond_first`](OrderedExamples.v).

## Two ways to read the same interface

The [existing circuit](INTERFACE.md) already keeps the children of each
choice in order. The baseline reads it by adding their counts and merging
their answer categories. The new checker adds a second reading, called
[`scan`](FirstAnswer.v). It asks what can happen up to the first answer
of a given consumer.

| Observation   | What it guarantees                                                                                     |
| ------------- | ------------------------------------------------------------------------------------------------------ |
| `Unsafe`      | No guarantee. A fault may be reachable before the first answer.                                        |
| `Miss`        | No answer. Either normal exhaustion or a cutoff.                                                       |
| `Hit c false` | The first answer, if present, belongs to category `c`. Normal exhaustion without an answer is allowed. |
| `Hit c true`  | The first answer belongs to `c` if reached. Normal exhaustion without an answer is excluded.           |

Every static guarantee permits a cutoff. For instance, a call
promising exactly one number on normal exhaustion may still cut off before
answering. In `one{Self | bad}` that cutoff stops evaluation. If the call
can instead finish normally with zero answers, the fault becomes reachable
and the checker rejects the same claim.

**Choice** gives the left branch priority. A sure hit makes the suffix
irrelevant for this observation. A miss passes control to the right. A
possible hit accounts for both the left answer and the fallback. An
unsafe left branch cannot be rescued by a safe right one.

**Sequencing** passes the consumer's observations into the producer.
The filter maps both tuple classes to `Miss`, explaining the table above.
`LetIn` supplies one such observation per possible bound value while
keeping the original input. The same operations work under recursion
contracts and for tuples of arbitrary finite length. No answer list is
unrolled to a chosen depth.

**Collectors** determine which observation is needed. `One` uses the
prefix. `All` and `AssertOne` still need the whole argument. Ordinary
choice outside `One` also retains a possible late fault. This is a
provisional policy about demanded code in the exploratory core.

## Try it

After the [build](README.md#reproduce), run in the proof directory.

```coq
From Coq Require Import List.
Import ListNotations.
Require Import DisciplineChecks OrderedCore.

Definition num := Lit (Num 1).
Definition tup := Lit (Tup []).
Definition bad := DisciplineChecks.fault.
Definition client e := One (Then e FilterNum).

Eval vm_compute in sharedSummary oneNum [] Number (One (Or num tup)).
(* Stream (Exact Pos) single *)
Eval vm_compute in sharedSummary oneNum [] Number (One (Or tup num)).
(* Stream (Exact Empty) single *)
Eval vm_compute in checkOrdered oneNum [] Number
  (client (Or tup (Or num bad))) oneNum. (* true *)
Eval vm_compute in checkOrdered oneNum [] Number
  (client (Or tup (Or bad num))) oneNum. (* false *)

Definition lib := orderedInterface oneNum (Or num tup).
Definition rev := orderedInterface oneNum (Or tup num).
Eval vm_compute in interfaceSame lib rev. (* true, full effects only *)
Eval vm_compute in orderedSame lib rev.   (* false, both observations *)
Eval vm_compute in certifies (report (takeFirst lib) [] Number) oneNum. (* true *)
```

Use `checkOrdered` for annotations. It shares the four consumer entries
across the calculation. For separate composition, compile the pieces
with the same call assumption, use `sequence`, `bindLocal`, `choice` and
`takeFirst`, then request a public `report`. Use `orderedSame` when
substituting compiled components. `orderedEqual` also performs compilation.

## What Coq proves

The seven-category judgment [`OrderedTyped`](OrderedAnswers.v) compares the
circuit's full result with the claim on every matching assignment of
classes. [OrderedDerivation.v](OrderedDerivation.v) proves that this
interpretation coincides with the independent judgment `OrderedDerivable`.
For valid contracts, rejection by `checkOrdered` excludes a derivation.
The earlier inductive judgment `Typed` remains available.

| Result                                                                                  | Scope                                                                                                                                                                                                                          |
| --------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| [`ordered_sound`, `ordered_typing_sound`, `ordered_recursion`](OrderedSound.v)          | Both observations are sound against the evaluator, including arbitrary legal calls, open environments and every finite recursion depth. Upper bounds cover observed prefixes. Lower bounds apply on normal exhaustion.         |
| [`ordered_retains`, `ordered_retains_annotations`](OrderedInclusion.v)                  | Every four-class typing and every previously accepted annotation carries over.                                                                                                                                                 |
| [`ordered_coherence`](OrderedLaws.v)                                                    | All 23 existing rewrites preserve runs, both observations for every consumer, public typings and annotation decisions, including under binders.                                                                                |
| [`ordered_suffix`](OrderedDemand.v)                                                     | A sure first answer after a consumer makes an arbitrary following alternative irrelevant to `One` on that row. The operational result assumes legal calls. The unconditional input and literal laws also hold in all contexts. |
| [`ordered_substitution`, `ordered_unfolding_preserves`](OrderedRefinement.v)            | Typed value substitution and one step of inlining preserve typing. The inlined body must check at its own contract without fixed locals, as before.                                                                            |
| [`ordered_context_compiles`, `orderedSame_iff`, `orderedEqual_iff`](OrderedInterface.v) | Every context acts on finite interfaces. Equality is decidable for a fixed contract across all local assignments and consumers. [`ordered_interchange`](OrderedLaws.v) gives contextual preservation of typings.               |
| [`analyze_exact`, `checkOrdered_exact`](OrderedCheck.v)                                 | The shared implementation agrees with both circuit observations. Annotation checking decides the judgment together with validity of the two contracts.                                                                         |

The additional observation has 16 possible entries, two special cases
and two possible values of the certainty flag for each of seven categories. A consumer has four entries.
The extra equality check is finite. Full-effect equality still uses the
[unbounded count decision procedure](INTERFACE.md#how-equality-can-be-decided).
Comparing materialized interfaces can be expensive, especially with many
free locals or repeated circuit substitution.

## Results and limits

On the [existing examples](Review16Checks.v), approvals rise from 438 to
444 of 868 and from 834 to 870 of 1,925. The [regressions](OrderedExamples.v)
also cover the chain of 200 calls and both grouping and identity examples
from the [Review 16 response](REVIEW-16-RESPONSE.md). The guarantee that
no approvals were lost comes from the proof.

The two mixed producers in the [baseline example](INTERFACE.md) now
agree. Both send exactly one number to a numeric filter. Conversely,
swapping the number and tuple used to preserve static equality and now
changes it. Preserving all previous **typings** allows this change in
**which programs have equal interfaces**.

This model answers first-result questions. It cannot describe every
ordered sequence. Literals 1 and 2 remain in the same class. Inspecting
a tuple with `Each` loses individual element classes. Separate calls
still have no inferred agreement, and nested cases still lose information.
Typing supplies no guarantee of termination or productivity. The proofs
apply to this Coq core, with no change to the funl Machine.
