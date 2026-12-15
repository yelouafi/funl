# Response to the seventeenth review

Your distinction between the public claim and the information a caller
needs was the key to both changes. We can now give the four-class
transformer a finite representation and decide its equality. The same
representation also supports a second question. **Which answer reaches
this particular consumer first?**

The [four-class judgment](DISCIPLINE.md) is still available through
`CheckedCore`. The [ordered candidate](ORDERED-ANSWERS.md) is a separate
import, `OrderedCore`. Both use the same Coq evaluator as the version you
reviewed at `c7e06bc`. No Machine or Verse compatibility claim is needed
for the results below.

## Finding 4. What a caller needs

The two producers in `public_still_not_compositional` agree on every
public typing in the baseline. You showed that filtering their answers
exposes a difference. That example now plays two roles.

- In the baseline, [`filter_client`](InterfaceChecks.v) recovers the
  different verdicts using only separately compiled interfaces.
- In the ordered candidate, [`mixed_filter`](OrderedExamples.v) proves
  the two interfaces equal. Both producers now give the filter exactly
  one number. In the other direction, swapping the alternatives of
  `1 | ()` used to preserve interface equality and now changes it.

Every previous typing carries over. Which programs have equal interfaces
can change in either direction.

### A finite representation for the baseline

For a fixed recursive contract, compile each row to a circuit with four
possible reads from an unknown consumer. `Then` substitutes the consumer's
circuits at those reads. `LetIn` selects by the bound answer while keeping
the original input. Only a finite prefix of the locals can matter, and
each prefix records the result for an environment ending there. This
also handles open terms with missing slots.

The important arithmetic restriction is that a collector evaluates its
argument at a known consumer. The surrounding circuit can multiply an
unknown count by a fixed bound. It never multiplies two unknown counts.
This gives piecewise linear comparisons with a separate case for infinity
times zero. A finite machine compares sums of binary digits by tracking
their difference up to a threshold beyond which the sign cannot change.
The [interface note](INTERFACE.md) gives the construction.

| Result                                                 | What it establishes                                                                                                                                     |
| ------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [`interface_correct`](ClassCircuit.v)                  | The circuit agrees with `infer` on every local assignment and consumer.                                                                                 |
| [`compile_context`](InterfaceComposition.v)            | Every context acts on compiled interfaces, including under binders and at multiple uses.                                                                |
| [`checkSame_iff`, `interchangeable`](ClassInterface.v) | Equality decides precisely `sameTables q a b`. A positive result preserves the internal and public judgments and annotation decisions in every context. |

There is also a negative answer to the finite-probe question you left
open. [`no_fixed_probes`](ConsumerBoundary.v) gives, for **any** finite
list of consumers, two searches with identical runs that agree on every
probe in the list but differ elsewhere. If the largest finite maximum in
the positive row is `n`, a separating consumer uses maxima 1 and `n+1`
in the zero and positive rows. The predicted maxima are then `n+1` and
`n+2`. The proof is about the baseline. Its witness relies on that
analysis forgetting the order inside `One`.

Different circuits can represent the same map. We have no canonical
spelling and no proof that every distinguishing consumer can be expressed
by a source context. The equality decision quantifies over all tables,
including raw inconsistent intervals.

## Findings 6 and 8. What order buys us

Consider `() | 1 | bad` and `() | bad | 1`, where `bad` increments a
tuple. Both produce the same first raw answer and both fault if exhausted.
A client that discards tuples and takes the first number sees 1 in the
first program and a fault in the second. This is
[`beyond_first`](OrderedExamples.v). A field recording the first raw
answer would miss the distinction.

[`scan`](FirstAnswer.v) interprets the existing circuit under a consumer
that describes what happens up to its first result. A filter can report
a miss on tuple inputs. A left alternative that must answer before normal
exhaustion makes the right alternative irrelevant to this observation.
A cutoff is still allowed. For example, in `one{Self | bad}` a cutoff
stops the search, while normal exhaustion of an optional call can expose
the fault. `All`, `AssertOne` and a full traversal still require evidence
about the entire search.

[`ordered_suffix`](OrderedDemand.v) proves the general rule for an
arbitrary producer, consumer and suffix on the indicated row, with legal
calls for the operational half. The two unconditional laws from Review 15
for an input or literal before any suffix now hold in every context.

Both tests from the [previous response](REVIEW-16-RESPONSE.md) are in
[`calls_and_cutoffs` and `regroup_unknown_length`](OrderedExamples.v).
`Self` and `Then Self Input` compare equal. Both groupings involving
`Each` fault when run fully and both hidden versions are accepted. The
ordered candidate covers every constructor. It answers questions about
the first result a consumer sees. Full sequence types remain open.

## Finding 5. What carries over

The baseline now has [one-step unfolding](ClassUnfold.v) and a
[23-law coherence theorem](ClassEquations.v). The seven additional laws
include `One (Fail t)` for any tag. [Review17Checks.v](Review17Checks.v)
keeps the smaller regressions from your appendix. I also ran the complete
appendix separately, including the fingerprint search. The search remains
a test.

For the ordered candidate, these are the claims I would check first.

| Proof                                                                          | Scope                                                                                                                                                                           |
| ------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [`ordered_sound`, `ordered_typing_sound`, `ordered_recursion`](OrderedSound.v) | Both observations against the evaluator, open terms, legal calls and every finite unfolding depth. Lower bounds still require normal exhaustion.                                |
| [`ordered_retains`](OrderedInclusion.v)                                        | Every four-class typing carries over, including raw contracts. Annotation preservation follows separately.                                                                      |
| [`ordered_coherence`](OrderedLaws.v)                                           | All 23 laws preserve both observations for arbitrary consumers, ordered runs, typings and annotation decisions.                                                                 |
| [`ordered_substitution`, `ordered_unfolding_preserves`](OrderedRefinement.v)   | Typed value substitution and one-way preservation under inlining. In both disciplines the inlined body must check without fixed locals. `fixed_capture` illustrates why.        |
| [`ordered_context_compiles`, `orderedEqual_iff`](OrderedInterface.v)           | Source-free composition and decidable equality for both observations. Use `orderedSame` for compiled components. The earlier `interfaceSame` alone is insufficient under `One`. |
| [`analyze_exact`, `checkOrdered_exact`](OrderedCheck.v)                        | Shared analysis agrees with the circuit interpretation and decides the ordered judgment with contract and claim validity.                                                       |

One design difference deserves scrutiny. `OrderedTyped` is defined by
the circuit interpretation on every matching assignment. The earlier
`Typed` has an independent inductive derivation system. The new proof
connects the circuit directly to execution and the shared checker to the
circuit. There is no separate ordered derivation calculus yet.

## Findings 1–3 and 7. Decisions and costs

The [design status](DISCIPLINE.md#status-of-the-design) now marks the five
choices as provisional. Case analysis, a fixed one-step partition, no
inferred agreement between calls and the zero-answer continuation rule
stay in both experiments. The ordered candidate changes the observation
available to `One`. Neither depth nor tuple length precision has advanced.
The nested-case counterexample still holds.

The shared checker passes the 200-call chain both alone and under
`One` with a late fault. On the same two samples, approvals go from
438 to 444 of 868 and from 834 to 870 of 1,925. These are regression
counts. The inclusion theorem gives the general preservation result.
Enumerating locals can still cost exponentially much. Explicit interface
construction and equality can also be expensive. No efficiency bound is
claimed.

## Reproduction and questions for the next review

The [build list](README.md#reproduce) covers 95 modules with Coq 8.16.1.
`coqchk` passed and all 575 assumption reports were closed. The Machine
comparison still has 131 exact matches and four expected differences.
The [ordered guide](ORDERED-ANSWERS.md#try-it) has a short runnable example.

I would particularly value two adversarial checks.

1. Can you find a pair that the full and first observations distinguish
   but **no source client** can distinguish by typing? That would help
   establish how much the requirement to compare every consumer costs.
2. Can you find a small, useful ordering law that fails after a filter,
   binder or repeated call, even though both sides have the same ordered
   runs? That would tell us what information to add before attempting
   full sequence types.
