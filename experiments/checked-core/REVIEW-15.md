# Fifteenth review, of the model at a444042

A check of two pushes. The first is [REVIEW-14-RESPONSE.md](REVIEW-14-RESPONSE.md)
with [SPEC.md](SPEC.md), [Unknown.v](Unknown.v),
[UnknownChecks.v](UnknownChecks.v), [Review14Checks.v](Review14Checks.v),
[MachineProbes.v](MachineProbes.v) and the paired runner, at `c04cf53`. The
second is [DISCIPLINE.md](DISCIPLINE.md) with [Discipline.v](Discipline.v),
[EffectOrder.v](EffectOrder.v), [ValueSubstitution.v](ValueSubstitution.v),
[Principal.v](Principal.v), [Composition.v](Composition.v),
[DisciplineLaws.v](DisciplineLaws.v) and
[DisciplineChecks.v](DisciplineChecks.v), at `a444042`. No review file was
written between the two, so this one covers both. [REVIEW.md](REVIEW.md) to
[REVIEW-14.md](REVIEW-14.md) cover the earlier models.

The owner has restated the goal since REVIEW-14. The Coq development is
meant to give a sound and coherent **definition** of the language and of its
static discipline. Agreement with the current TypeScript Machine is not a
goal. The language is still held fixed. Coherent means that a rejection can
be predicted and explained, and in particular that expressions a programmer
regards as the same do not get different verdicts.

Most of this review is about the second push, because it is the first time
the model has a single judgment with rules. It ends with three decisions
that belong to the owner and that should be taken before any rule changes.

Every Coq claim below that is not already in the model is a `Lemma`,
`Theorem` or `Example` in the appendix, compiled against the fifty-eight
model modules.

## Verified

- The fifty-eight modules and the appendices of REVIEW-8, REVIEW-9,
  REVIEW-10, REVIEW-12 and REVIEW-14 compile under Coq 8.16.1.
  `coqchk -silent` passes on each of the fifty-eight. All 418
  `Print Assumptions` in the modules report `Closed under the global
  context`. There is no `Admitted` and no axiom.
- Every module that existed at `b5b76f5` is byte-identical. The evaluator,
  the checker and the default trials are frozen, as both responses say.
- The appendix of REVIEW-13 still fails at `unbounded_regression` only, as
  intended since REVIEW-14.
- The appendix below compiles under Coq 8.16.1 and under 8.18.0, with 30
  closed `Print Assumptions`. `coqchk` passes on it.
- `npm run test:checked-core` passes: 131 matches and 4 asserted
  differences.

## A correction to REVIEW-14

REVIEW-14 recommended a differential test against the Machine as the check
on whether the guarantees carry over to funl. That made the TypeScript the
reference. With the goal as restated, the direction is the other way round:
the Coq core is the definition, and the comparison can only list where the
definition differs from today's implementation. The findings about the
weakness of the repository's Machine test, which a review of the first push
alone would have ranked first, are therefore minor. They are in "The first
push" below, in one paragraph.

## The first push

- **The freeze is real and SPEC.md is accurate**, with two slips. The row
  "Positivity after increment" lists `Then incDec Self` as the unknown
  side, while `incDec_everywhere` is about `Then Self incDec`. For the
  listed body the symbolic paths do not agree in every context
  (`listed_pair_not_everywhere`). The sentence under the table is correct.
  The second slip is in the Machine section, below.
- **`Self` alone**: the paragraph is right (`self_alone`).
- **An unknown report certifies what each stage computed. It does not say
  what blocks the proof.** `diagnosis_valid` pins every field but the
  chosen world, so a report is never vacuous. But the reason is not a
  function of the open run: two bodies with equal runs under `q1` report
  `NoEstimate` and `LowerTooLow` (`report_not_run_invariant`). `NoEstimate`
  is the stream reason on five of the seven unknown bodies behind the six
  limits, and it carries no location (`reports_on_limits`). For
  `afterCall splitFive` the zero-to-two interval that SPEC.md cites exists
  only for the inner term; the report shows `Unproved` (`estimate_hidden`).
  On the documented examples the labels invert: the safe body reports
  `SymbolicFault` and the unsafe one `MissingInformation`
  (`labels_invert`). SPEC.md says a symbolic failure is not a refutation.
  It should also say that the label does not rank severity.
- **The Machine comparison, read as a list of differences.** The 126
  generated cases are free of faults and of tuples. They use seven of the
  eighteen constructors, and `Then` and `Inc` only as `+ 1` and `; fail`,
  so every observation about faults comes from the
  four hand-written probes. Two independent probes were run for this
  review: 40,482 closed programs rendering seventeen constructors (all but
  `TupleCases`) with 24 recursive ones, and 30,000 random deeper programs.
  In all 36,113 of the 70,482 closed programs where the Coq evaluator
  completes without `Wrong`, the Machine completes with the same answers in the same order. Where Coq
  says `Wrong`, the Machine is stuck in 28,477 programs and completes in
  5,892. The completions have three causes, and SPEC.md lists only part of
  them:

  | Cause                            | Example                          | Coq     | Machine          |
  | -------------------------------- | -------------------------------- | ------- | ---------------- |
  | A fault followed by failure      | `one { (((1,2)+1); fail) \| 7 }` | `Wrong` | completes with 7 |
  | Nested tuples                    | `all { (1,2) }`                  | `Wrong` | `((1, 2),)`      |
  | Tuple `+` appends on the Machine | `(1,2) + ()`                     | `Wrong` | `(1, 2)`         |

  The first is a choice about the definition. In the core, safety depends
  only on what a body demands, from left to right, so `Then fault (Fail t)`
  is `Wrong` and `Then (Fail t) fault` is not (`cutoff_and_fault`,
  `right_zero_iff`). The second is not a choice anyone would make as a
  language rule. It follows from flat tuples, and the specification should
  name it as a restriction of the current core, apart from genuine faults.
  `Wrong` today stands for three things: a type fault, a count violation
  from `AssertOne`, and this limit of the representation. The probe
  generator and runner are not in the repository and are not needed for
  anything below.

## The second push: what holds

- **One judgment with rules.** `Typed q G x e (t,b)` is defined by an
  inductive relation, and a rejection can be explained by the absence of a
  derivation instead of by which of four stages gave up. This is the
  design REVIEW-10 asked for: one abstract value, the verdict a function
  of it, and the laws proved on its operators.
- **Soundness is a direct induction on derivations**
  (`derivation_sound`, `typing_sound`), for every legal implementation of
  `Self`, every environment matching `G` and every input of shape `x`. It
  does not go through the transformer's own soundness proof.
  `typed_recursion` gives the recursive definition at every depth, for
  fixed arguments matching `G`.
- **Nothing is vacuous.** `DForget` yields only `Unproved`, and `Typed`
  demands a `Stream`. `principal` needs a monotone consumer; the public
  consumer `emit` is monotone, so no public statement depends on the
  restriction. Contradictory intervals are caught by `checkAnnotation`.
- **Typing is decidable and has principal effects**
  (`principal`, `decide_typing`), and the decision is cheap. On 124 example
  bodies under seven contracts it takes 0.003 s, against 0.29 s for
  `checkContract`. On `dep2` at a cap of five it answers in 0.001 s where
  `checkContract` takes 20 s.
- **Substitution of values, weakening and narrowing** are proved
  (`substitution`, `substitute_value`, `weakening`, `narrow_input`).
  `Then (Lit v) b` is typed exactly when `b` is typed at the shape of `v`
  (`then_literal`).
- **The sixteen laws preserve runs, recursion and the set of derivable
  claims**, in either direction, chained, in any context including
  binders and repeated holes (`coherence`, `annotation_coherence`).
- **The counterexamples to stronger laws are correct** as stated.
- **`frozen_includes`** holds, and its converse fails (`hidden_tail`).
- **DISCIPLINE.md is true sentence by sentence**, with one passage that
  misleads (finding 2) and one omission (finding 7).

## Findings

None of these is an unsoundness. They are about whether the judgment can
serve as the coherent definition.

### 1. The public type does not determine the verdict

`mixedViaFirst` and `mixedAnswers` have the same runs and the same
principal public effect at every contract, context and input shape. They
therefore have exactly the same derivable claims. Followed by `FilterNum`,
one is typed exactly-one and the other only zero-to-two
(`public_not_compositional`).

So the claims of `Then a b` cannot be predicted from the claims of `a` and
of `b`. What determines a verdict is the function from consumer tables to
effects, `fun k => transfer q e G x k`. The pair of a shape and an interval
is the value of that function at one argument. By `principal` the rules are
this function with subsumption, written as a relation; the one free choice
in a derivation, the table `h` in `DThen` and `DLet`, is immaterial. The
declarative layer and the executable layer are one analysis in two
presentations.

`then_cut` and `let_cut` are the modular alternative. They are sound, and
they fail where a direct derivation exists.

To predict a verdict today, a programmer has to run the stream analysis in
their head. The model gives no finite representation of a transformer and
no decision procedure for equality of transformers (`sameStream`).

### 2. No single position on code that is never run

DISCIPLINE.md says that for `One (Or Input fault)` "the rules still require
evidence about both alternatives". That is true of that body. It is not the
general rule.

- **Accepted** (`dead_code_lenient`): a faulty consumer after `Fail`, after
  `LetIn (Fail t)`, after `One (Fail t)`, and after `FilterNum` on a tuple.
- **Rejected** (`dead_code_strict`): the same fault behind
  `One (Or Input _)`, in the successor arm of `Cases` on a literal zero, in
  the nonempty arm of `TupleCases` on an empty tuple, and after `Each` on
  an empty tuple. Each of these runs exactly like a term with no fault.

The rule in force is: a consumer is exempt when the producer's effect is
`Silent`, and for the shapes the producer cannot emit. Everything else must
be typable. That is a recognisable rule, the one that exempts code after an
expression that cannot answer.

It has a hole. `Stream t zero` and `Silent` describe exactly the same
traces (`zero_is_silent`), and only `Silent` exempts the consumer. Under a
contract of zero answers, `Then Self fault` is rejected and
`Then (Then Self (Fail t)) fault`, which runs identically against every
legal implementation, is accepted. `Then Self (Lit (Tup []))` fails a
zero-answer claim that `Self` passes (`zero_stream`). The domain has two
names for one fact, and they behave differently.

### 3. Valid rewrites under which typing is not invariant

The reviewer's search over 118,469 expressions of depth two found 669 classes of
expressions with equal runs on a battery of calls, environments and inputs
and more than one principal effect. The search was a port of the evaluator
used to find candidates only. Each row below is checked in Coq, the
run-equation as a lemma where it is general.

| Rewrite                                                     | Why the typing differs                                                      | Witness                                 |
| ----------------------------------------------------------- | --------------------------------------------------------------------------- | --------------------------------------- |
| `Or (Cases a b) (Cases c d)` and `Cases (Or a c) (Or b d)`  | Counts are added before the arms are known to be exclusive                  | `cases_or_runs`, `cases_or_gap`         |
| `One (Or (Lit v) b)` and `Lit v`                            | Shapes are joined before `One` takes the first answer. No fault is involved | `first_literal_runs`, `first_shape_gap` |
| `LetIn FilterNum b` and `Then FilterNum b`                  | A successful filter does not refine the input that `LetIn` keeps            | `guard_runs`, `guard_gap`               |
| `One (Cases a b)` and `Cases (One a) (One b)`               | The transformers differ. Publicly visible only under a zero contract        | `one_cases_runs`, `one_cases_gap`       |
| `Then (Lit (Num 0)) (Cases a b)` and `Then (Lit (Num 0)) a` | Zero and positive are not in the type language                              | `value_dependent`                       |
| `Then (All (Lit (Num 0))) Each` and `Lit (Num 0)`           | Tuple length is not in the type language                                    | `value_dependent`                       |

The last two need information the types do not have, and a programmer can
be told so in one sentence. The first three are different. The facts they
need are in the domain already: that the two arms of a case are exclusive,
that a literal answers, that the filter's entry for numbers is the only one
that answers. These are the confusing rejections in the owner's sense. The
first is the general form of the `splitFive` boundary of REVIEW-14. The
same run-equation holds for `TupleCases` (`tuple_cases_or_runs`); no typing
witness for it is in the appendix.

### 4. The list of sixteen understates, and one theorem covers it

`stream_invariance`: if two expressions have equal transformers, they are
interchangeable in every context for every claim. It follows in five lines
from `decide_typing` and `stream_context`, and `coherence` is an instance.
The contract a programmer can rely on is this theorem. The sixteen
equations are examples of it.

`unlisted_laws` proves seven more that hold on runs and on transformers and
are not among the sixteen: `One Input` and `Input`, `One (Lit v)` and
`Lit v`, `AssertOne (Lit v)` and `Lit v`,
`Then (Cases t a b) c` and `Cases t (Then a c) (Then b c)`,
`Then Inc FilterNum` and `Inc`, `Then FilterNum FilterNum` and `FilterNum`,
`One (Fail Number)` and `Fail Number`. Whether they follow from the sixteen was not
checked.

For `AddVar 0` and `ConsVar 0` the literal-binding law has the same term on
both sides, because the substitution reintroduces the binding
(`literal_binding_fixpoint`). No asymmetry follows; the law says nothing
there.

### 5. `no_positive_split` is about one joined shape

The theorem is correct. It rules out an intermediate made of one shape from
the three-element lattice and one interval. An interface with one count per
shape composes to exactly one on the same example by ordinary arithmetic:
one number through a filter that keeps one, plus one tuple through a filter
that keeps none (`per_shape_split`). "A justification for retaining richer
information" is fair. "Any analysis composing through a single
intermediate" should say a single joined shape.

### 6. What is given up relative to the frozen checker

By `stream_exact`, `Typed q [] Number e q` is exactly the stream stage, the
least precise of the four stages of `checkContract`. Over 124 example
bodies and seven contracts (`loss_counts`):

| Measure                                           | Count     |
| ------------------------------------------------- | --------- |
| Pairs of body and contract `checkContract` proves | 440       |
| Of those, not `Typed`                             | 79 (18%)  |
| Bodies affected                                   | 33 of 124 |

Most of the 33 rest on arithmetic or equality that the sweep or the plan
found (`A'`, `E'`, `sumGuard`, `sameSum` and others). The rest are the case
correlation of `splitFive`, increment then predecessor, a hidden tail, and
tuple length. In the other direction `Typed` proves bodies that `accepts`
does not, and `verify` still proves `parityCross` and `throughAll`, which
neither `Typed` nor `checkContract` proves (`other_judgments`).

This is a fair price for a discipline with rules, and the reviews since
REVIEW-10 have argued for paying it. It should be stated as a price.

### 7. Two documents define two notions

SPEC.md specifies `checkContract` with thirteen rewrites. DISCIPLINE.md
specifies `Typed` with sixteen. Neither says which one is the definition of
a well-typed body. The model now has the semantic `obligation`, `Typed`,
`checkContract`, `verify` and `accepts`.

Unfolding `Self` once into its own body preserved typing on all 361 typed
pairs of body and contract (`unfolding_tested`). That is a test, not a
theorem.

## Three decisions for the owner

Each of these changes what the definition is. They are departures or
design choices of the kind that needs the owner's approval, so no rule
should change before they are settled.

1. **Which judgment is the definition.** The recommendation of this review
   is `Typed`, with `checkContract` kept as a tool that carries no
   normative weight. `Typed` is the only one of the five with rules,
   substitution and an invariance theorem. The price is finding 6.
2. **What a type is.** Either the interface of an expression is its
   transformer, and the document says so and gives a programmer a way to
   read one; or the interface is the pair of a shape and an interval with
   the cut rules, which is predictable from the parts and loses
   `(1 | ()) ; FilterNum`. An interface with one count per shape lies
   between the two (finding 5). It is a change to the type language, not to
   the term language.
3. **Whether code that cannot run is exempt.** The rule in force is close
   to a standard one. Making it uniform starts with treating a stream of
   zero answers as `Silent`. The alternative is that all code must be
   typable, which would reject what `dead_code_lenient` accepts.

Once these are settled, the first three rows of the table in finding 3 are
the test of the result. A fix that makes them agree should be a change to
an operator of the effect algebra, with `stream_invariance` proved again
for it. It should not be a new stage beside the judgment.

## Still open from the earlier reviews

- The exactness of `checkContract` is relative to the open obligation, not
  to the closed recursive definition (REVIEW-12).
- Termination and productivity remain separate judgments. `Typed` gives
  neither, as DISCIPLINE.md says.
- There is no complexity bound for `checkContract` (REVIEW-14). `Typed`
  does not need one on the evidence above, but none is proved for it
  either.

## Not checked

- Whether equality of transformers is decidable, or finitely representable.
- A general proof that unfolding `Self` preserves typing.
- Whether the seven unlisted laws follow from the sixteen.
- Consumers that are not monotone, beyond `monotonicity_needed`.
- The prose of CONTRACTS.md and README.md.
- `TupleCases`, unification and the open obligation against the Machine.
  The Machine probes are tests on closed programs and prove nothing.
- The classification of every body in finding 6. The 33 were grouped by
  the construct involved, not diagnosed one by one.

## Appendix: checks

Compile after the fifty-eight modules, in the same directory. Part one is
about `a444042`, part two about `c04cf53`.

```coq
Require Import Core BranchChecks Checks DisciplineChecks FilterChecks RankedChecks RefinementChecks Review10Checks Review11Checks Review12Checks Review13Checks Review14Checks Review6Checks Review7Checks Review8Checks Review9Checks SizeChecks UnknownChecks.
Require Import Core Erasure Sizes Symbolic Safety StreamBounds ContractCheck ContractLaws PathLaws
  Discipline ValueSubstitution EffectOrder Principal Composition DisciplineLaws DisciplineChecks
  Review11Checks Review12Checks Review13Checks Review14Checks.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

(* Part one: the declarative judgment of a444042. *)

(* Every closed example body of type expr in the *Checks.v modules, plus the
   boundary bodies of SPEC.md. Used by unfolding_tested and loss_counts. *)
Definition bodies : list expr := [
  (Review12Checks.A);
  (Review12Checks.A');
  (Review12Checks.E);
  (Review12Checks.E');
  (Review12Checks.N);
  (Review12Checks.P);
  (Review12Checks.Y0);
  (Review12Checks.Y2);
  (Review12Checks.Z);
  (Review8Checks.atZero);
  (Review11Checks.bad);
  (RefinementChecks.badBase);
  (BranchChecks.base0);
  (Review7Checks.blocked);
  (RankedChecks.broken);
  (Review9Checks.chain);
  (Review7Checks.collector);
  (Review8Checks.computedEntry);
  (Review8Checks.computedZero);
  (Review9Checks.constCases);
  (RankedChecks.countdown);
  (Review11Checks.cross);
  (Checks.delayed);
  (Review14Checks.dep2);
  (Review13Checks.dependentCalls);
  (Checks.doubles);
  (Review9Checks.doubling);
  (Review10Checks.dynamic);
  (Review11Checks.e1);
  (Review11Checks.e1');
  (Review11Checks.e2);
  (Review9Checks.eachDead);
  (RefinementChecks.emptyOnly);
  (SizeChecks.evenLength);
  (Review13Checks.extra);
  (Review7Checks.extraFailure);
  (DisciplineChecks.fault);
  (Review11Checks.firstElement);
  (Review13Checks.firstNumber);
  (Checks.fromHere);
  (SizeChecks.grid);
  (Review10Checks.guarded);
  (Review11Checks.hidden);
  (DisciplineChecks.hiddenFault);
  (BranchChecks.hinted);
  (Review9Checks.incDec);
  (BranchChecks.inside);
  (BranchChecks.later);
  (Review10Checks.leftSum);
  (Review7Checks.longWayUp);
  (BranchChecks.loopAboveZero);
  (Review7Checks.merged);
  (BranchChecks.mixed);
  (DisciplineChecks.mixedAnswers);
  (Review9Checks.mixedProof);
  (DisciplineChecks.nestedLocal);
  (Checks.nestedLocals);
  (Review6Checks.never);
  (RefinementChecks.noAnswers);
  (BranchChecks.noCall);
  (Review6Checks.once);
  (SizeChecks.oneOrTwo);
  (Review12Checks.opaqueCall);
  (DisciplineChecks.pairOfAnswers);
  (Review11Checks.parityCross);
  (FilterChecks.perLeafNNT);
  (FilterChecks.perLeafNTT);
  (Review14Checks.plainFive);
  (Review11Checks.plusOneB);
  (Review11Checks.plusTwoA);
  (Review11Checks.plusTwoB);
  (Review9Checks.plusZero);
  (Review10Checks.predecessor);
  (SizeChecks.prefixes);
  (RankedChecks.probe);
  (DisciplineChecks.putBack);
  (Review10Checks.rebuild);
  (Review11Checks.rebuiltSum);
  (RefinementChecks.recursiveSeven);
  (Review9Checks.requirePred);
  (Checks.reset);
  (Review10Checks.rightSum);
  (Review10Checks.sameSum);
  (Review7Checks.separate);
  (Review7Checks.shortUp);
  (Review14Checks.splitFive);
  (Review10Checks.splitGuard);
  (SizeChecks.suffixes);
  (Review10Checks.sumGuard);
  (Checks.sumTo);
  (Review12Checks.testZeros);
  (Review13Checks.throughAll);
  (Checks.throughLocal);
  (Review13Checks.throughTuple);
  (BranchChecks.tight);
  (Checks.trap);
  (Review12Checks.triple);
  (BranchChecks.twice);
  (Review10Checks.twice3);
  (Review10Checks.twiceInput);
  (Review12Checks.twiceOrRecur);
  (SizeChecks.twoDown);
  (BranchChecks.typeFault);
  (Review12Checks.unreachableHole);
  (Review7Checks.up);
  (RankedChecks.upward);
  (Review8Checks.widenedGuard);
  (Review10Checks.wrongAfterTwo);
  (RefinementChecks.zeroEach);
  (afterwards (atThree bad));
  (afterwards (atThree Input));
  (afterCall splitFive);
  (afterCall plainFive);
  (beforeCall splitFive);
  (beforeCall plainFive);
  (viaTuple splitFive);
  (viaTuple plainFive);
  (Then incDec Self);
  (Then Self incDec);
  (One dependentCalls);
  (guardFirst Self);
  (guardFirst (One Self));
  (Then Self (AssertOne incDec));
  (Self)].


Definition ok q G x e claim := checkClaim q G x e claim.
Ltac byCheck := rewrite <- ?decide_typing; vm_compute; repeat split; try discriminate; try reflexivity.

(* ================= A. What the judgment is ================= *)

(* The general invariance theorem behind `coherence`: typing depends on an
   expression only through its transformer. The sixteen laws are instances. *)
Theorem stream_invariance q a b c : sameStream q a b -> context c ->
  forall G x claim, Typed q G x (c a) claim <-> Typed q G x (c b) claim.
Proof.
  intros E C G x claim. rewrite <- !decide_typing. unfold checkClaim.
  now rewrite (stream_context _ _ _ _ E C).
Qed.

(* The public judgment is not compositional. Two producers with the same
   runs and the same principal public effect at every q, G, x; the same
   consumer; different typing of the composition. *)
Definition firstOf a b := One (Or a b).
Definition mixedViaFirst :=
  Or (firstOf (Lit (Num 1)) (Lit (Tup []))) (firstOf (Lit (Tup [])) (Lit (Num 1))).
Theorem public_not_compositional :
  runsSame mixedViaFirst mixedAnswers /\
  (forall q G x, transfer q mixedViaFirst G x emit = transfer q mixedAnswers G x emit) /\
  (forall q G x claim, Typed q G x mixedViaFirst claim <-> Typed q G x mixedAnswers claim) /\
  Typed oneNum [] Number (Then mixedAnswers FilterNum) oneNum /\
  ~ Typed oneNum [] Number (Then mixedViaFirst FilterNum) oneNum /\
  transfer oneNum (Then mixedViaFirst FilterNum) [] Number emit = Stream Number (B 0 (Some 2)).
Proof.
  split; [intros call env x; reflexivity|].
  split; [intros q G x; reflexivity|].
  split; [intros q G x claim; rewrite <- !decide_typing; reflexivity|].
  byCheck.
Qed.

(* no_positive_split is relative to ONE joined shape. An interface with
   one count per shape composes to exactly one on the same example. *)
Theorem per_shape_split q :
  Typed q [] Number (Lit (Num 1)) (Number, single) /\
  Typed q [] Number (Lit (Tup [])) (Tuple, single) /\
  Typed q [] Number FilterNum (Number, single) /\
  Typed q [] Tuple FilterNum (Number, zero) /\
  plus (times single single) (times single zero) = single.
Proof. byCheck. Qed.

(* ================= B. Coherence ================= *)

(* ---- B1. Valid in every context, typing NOT invariant, same domain
   could validate (class ii). ---- *)

(* (a) Case analysis distributes over choice. *)
Lemma cases_or_runs t a b c d :
  runsSame (Or (Cases t a b) (Cases t c d)) (Cases t (Or a c) (Or b d)).
Proof. intros call env [[|n]|xs]; reflexivity. Qed.
Lemma tuple_cases_or_runs t a b c d :
  runsSame (Or (TupleCases t a b) (TupleCases t c d)) (TupleCases t (Or a c) (Or b d)).
Proof. intros call env [n|[|h xs]]; reflexivity. Qed.
Definition five := Lit (Num 5).
Example cases_or_gap :
  ~ Typed oneNum [] Number (Or (Cases s five N) (Cases s N five)) oneNum /\
  Typed oneNum [] Number (Cases s (Or five N) (Or N five)) oneNum.
Proof. byCheck. Qed.

(* (b) First answer of a choice whose first arm surely answers. No fault
   is involved: the shapes are joined before One takes the first. *)
Lemma first_literal_runs v b : runsSame (One (Or (Lit v) b)) (Lit v).
Proof. intros call env x. reflexivity. Qed.
Lemma first_input_runs b : runsSame (One (Or Input b)) Input.
Proof. intros call env x. reflexivity. Qed.
Example first_shape_gap :
  Typed oneNum [] Number (Lit (Num 0)) oneNum /\
  ~ Typed oneNum [] Number (One (Or (Lit (Num 0)) (Lit (Tup [])))) oneNum /\
  ~ Typed oneNum [] Number (Then (One (Or (Lit (Num 0)) (Lit (Tup [])))) Inc) oneNum /\
  Typed oneNum [] Tuple Input (Tuple,single) /\
  ~ Typed oneNum [] Tuple (One (Or Input (Lit (Num 0)))) (Tuple,single).
Proof. byCheck. Qed.

(* (c) A successful FilterNum does not refine the shape of the input that
   LetIn keeps. Visible at the public interface through an Any contract. *)
Lemma guard_runs : runsSame (LetIn FilterNum Inc) (Then FilterNum Inc).
Proof. intros call env [n|xs]; reflexivity. Qed.
Lemma guard_input_runs : runsSame (LetIn FilterNum Input) FilterNum.
Proof. intros call env [n|xs]; reflexivity. Qed.
Definition anyMany := (Any, many).
Example guard_gap :
  context (fun e => Then Self e) /\
  Typed anyMany [] Number (Then Self (Then FilterNum Inc)) (Number,many) /\
  ~ Typed anyMany [] Number (Then Self (LetIn FilterNum Inc)) (Any,many) /\
  Typed anyMany [Any] Number (Then (Var 0) FilterNum) (Number,optional) /\
  ~ Typed anyMany [Any] Number (Then (Var 0) (LetIn FilterNum Input)) (Number,optional).
Proof. split; [repeat constructor|]. byCheck. Qed.

(* (d) One commutes with case analysis; the transformers differ, and the
   public typing differs under a zero contract. *)
Lemma one_cases_runs t a b : runsSame (One (Cases t a b)) (Cases t (One a) (One b)).
Proof. intros call env [[|n]|xs]; reflexivity. Qed.
Definition qz := (Number, zero).
Example one_cases_gap :
  ~ Typed qz [] Number (Then (One (Cases s (Lit (Tup [])) Self)) FilterNum) (Number,zero) /\
  Typed qz [] Number (Cases s (Then (One (Lit (Tup []))) FilterNum) (Then (One Self) FilterNum)) (Number,zero).
Proof. byCheck. Qed.

(* (e) An empty stream is exempt from typing its consumer only when it is
   Silent, not when it is Stream _ zero. *)
Lemma zero_legal call : legalFor qz call -> forall n, call (Num n) = Done \/ call (Num n) = Cut.
Proof.
  intros L n. pose proof (L (Num n) I) as M. unfold meets, good, counted in M.
  destruct (call (Num n)); auto;
    [destruct M as [[] _] | destruct M as [_ [_ C]]; simpl in C; lia].
Qed.
Theorem zero_stream :
  allRunsEqual qz (Then Self fault) (Then (Then Self N) fault) /\
  ~ Typed qz [] Number (Then Self fault) (Number,zero) /\
  Typed qz [] Number (Then (Then Self N) fault) (Number,zero) /\
  allRunsEqual qz (Then Self (Lit (Tup []))) Self /\
  Typed qz [] Number Self (Number,zero) /\
  ~ Typed qz [] Number (Then Self (Lit (Tup []))) (Number,zero).
Proof.
  split; [intros call n L; cbn [evalIn]; destruct (zero_legal call L n) as [E|E]; rewrite E; reflexivity|].
  split; [byCheck|]. split; [byCheck|].
  split; [intros call n L; cbn [evalIn]; destruct (zero_legal call L n) as [E|E]; rewrite E; reflexivity|].
  byCheck.
Qed.

(* ---- B2. Valid, not invariant, information the domain lacks (class i). ---- *)
Example value_dependent :
  runsSame (Then (Lit (Num 0)) (Cases s (Lit (Num 1)) N)) (Lit (Num 1)) /\
  ~ Typed oneNum [] Number (Then (Lit (Num 0)) (Cases s (Lit (Num 1)) N)) oneNum /\
  runsSame (Then (Lit (Tup [])) Each) N /\
  ~ Typed oneNum [] Number (Then (Then (Lit (Tup [])) Each) fault) (Number,zero) /\
  runsSame (Then (All (Lit (Num 0))) Each) (Lit (Num 0)) /\
  ~ Typed oneNum [] Number (Then (All (Lit (Num 0))) Each) oneNum /\
  runsSame (Then (All Input) Each) (AssertOne FilterNum).
Proof.
  split; [intros call env x; reflexivity|]. split; [byCheck|].
  split; [intros call env x; reflexivity|]. split; [byCheck|].
  split; [intros call env x; reflexivity|]. split; [byCheck|].
  intros call env [n|xs]; reflexivity.
Qed.

(* ---- B3. Preserved, valid, but NOT among the sixteen. ---- *)
Theorem unlisted_laws q t a b c v :
  sameStream q (One Input) Input /\ runsSame (One Input) Input /\
  sameStream q (One (Lit v)) (Lit v) /\ runsSame (One (Lit v)) (Lit v) /\
  sameStream q (AssertOne (Lit v)) (Lit v) /\ runsSame (AssertOne (Lit v)) (Lit v) /\
  sameStream q (Then (Cases t a b) c) (Cases t (Then a c) (Then b c)) /\
  runsSame (Then (Cases t a b) c) (Cases t (Then a c) (Then b c)) /\
  sameStream q (Then Inc FilterNum) Inc /\ runsSame (Then Inc FilterNum) Inc /\
  sameStream q (Then FilterNum FilterNum) FilterNum /\ runsSame (Then FilterNum FilterNum) FilterNum /\
  sameStream q (One N) N /\ runsSame (One N) N.
Proof.
  repeat match goal with |- _ /\ _ => split end;
    try (intros G x k; cbn [transfer]; unfold emit, once, ensureOne, feed; cbn;
         try (destruct x; reflexivity); apply scale_single);
    try (intros call env x; cbn [evalIn]; try reflexivity).
  - destruct x as [[|n]|xs]; reflexivity.
  - destruct x as [n|xs]; reflexivity.
  - destruct x as [n|xs]; reflexivity.
Qed.

(* ---- B4. Undemanded code: no uniform position. ---- *)
Example dead_code_lenient :
  ok oneNum [] Number (Then N fault) (Number,zero) = true /\
  ok oneNum [] Number (LetIn N fault) (Number,zero) = true /\
  ok oneNum [] Number (Then (One N) fault) (Number,zero) = true /\
  ok oneNum [] Number (Then (Lit (Tup [])) (Then FilterNum fault)) (Number,zero) = true /\
  ok oneNum [] Number (Or (Lit (Num 1)) (Then N fault)) oneNum = true /\
  ok oneNum [] Number (Then (Lit (Num 1)) (Or Inc (Then N (TupleCases s Each Each)))) oneNum = true.
Proof. vm_compute. repeat split. Qed.
Example dead_code_strict :
  runsSame (One (Or Input fault)) Input /\
  ok oneNum [] Number (One (Or Input fault)) (Any,many) = false /\
  runsSame (Then (Lit (Num 0)) (Cases s Input fault)) (Lit (Num 0)) /\
  ok oneNum [] Number (Then (Lit (Num 0)) (Cases s Input fault)) (Any,many) = false /\
  runsSame (Then (Lit (Tup [])) (TupleCases s Input fault)) (Lit (Tup [])) /\
  ok oneNum [] Number (Then (Lit (Tup [])) (TupleCases s Input fault)) (Any,many) = false /\
  runsSame (Then (Then (Lit (Tup [])) Each) fault) N /\
  ok oneNum [] Number (Then (Then (Lit (Tup [])) Each) fault) (Any,many) = false /\
  runsSame (Then (Then (Lit (Num 1)) (Cases s (Lit (Num 1)) N)) fault) N /\
  ok oneNum [] Number (Then (Then (Lit (Num 1)) (Cases s (Lit (Num 1)) N)) fault) (Any,many) = false.
Proof.
  repeat match goal with |- _ /\ _ => split end; try (vm_compute; reflexivity);
    intros call env x; reflexivity.
Qed.

(* ---- B5. Reduction-direction rewrites. ---- *)
Theorem then_literal q G x v b claim :
  Typed q G x (Then (Lit v) b) claim <-> Typed q G (shapeOf v) b claim.
Proof. rewrite <- !decide_typing. unfold checkClaim. cbn [transfer]. destruct v; reflexivity. Qed.
(* The literal-binding law does not remove the binder for AddVar/ConsVar. *)
Example literal_binding_fixpoint v :
  substValues (replace v) (AddVar 0) = LetIn (Lit v) (AddVar 0) /\
  substValues (replace v) (ConsVar 0) = LetIn (Lit v) (ConsVar 0).
Proof. split; reflexivity. Qed.
(* Unfolding Self once, tested on every example body (not proved in general). *)
Fixpoint unfoldSelf body e :=
  match e with
  | Self => body
  | Or a b => Or (unfoldSelf body a) (unfoldSelf body b)
  | Then a b => Then (unfoldSelf body a) (unfoldSelf body b)
  | LetIn a b => LetIn (unfoldSelf body a) (unfoldSelf body b)
  | One a => One (unfoldSelf body a)
  | All a => All (unfoldSelf body a)
  | AssertOne a => AssertOne (unfoldSelf body a)
  | Cases t a b => Cases t (unfoldSelf body a) (unfoldSelf body b)
  | TupleCases t a b => TupleCases t (unfoldSelf body a) (unfoldSelf body b)
  | _ => e
  end.
Definition QS := [(Any,optional);(Number,single);(Number,optional);(Number,many);(Number,B 1 None);(Any,many);(Tuple,single)].
Definition pairs := flat_map (fun e => map (fun q => (e,q)) QS) bodies.
Definition isTrue (o : option bool) := match o with Some true => true | _ => false end.
Example unfolding_tested :
  List.length (filter (fun t => streamProof (snd t) (fst t)) pairs) = 361 /\
  forallb (fun t => implb (streamProof (snd t) (fst t))
                          (streamProof (snd t) (unfoldSelf (fst t) (fst t)))) pairs = true.
Proof. vm_compute. split; reflexivity. Qed.

(* ================= C. Relation to the frozen checker ================= *)
Example loss_counts :
  List.length bodies = 124 /\
  List.length (filter (fun t => isTrue (checkContract (snd t) (fst t))) pairs) = 440 /\
  List.length (filter (fun t => isTrue (checkContract (snd t) (fst t)) && negb (streamProof (snd t) (fst t))) pairs) = 79 /\
  List.length (filter (fun e => existsb (fun q => isTrue (checkContract q e) && negb (streamProof q e)) QS) bodies) = 33.
Proof. vm_compute. repeat split. Qed.
Example other_judgments :
  streamProof oneNum Review7Checks.merged = true /\ accepts Number oneNum Review7Checks.merged = false /\
  verify 0 Number s [] parityCross = Some true /\ streamProof s parityCross = false /\
  checkContract s parityCross = None /\
  verify 0 Number capOne [] throughAll = Some true /\ streamProof capOne throughAll = false.
Proof. vm_compute. repeat split. Qed.

Print Assumptions stream_invariance.
Print Assumptions public_not_compositional.
Print Assumptions per_shape_split.
Print Assumptions cases_or_runs.
Print Assumptions tuple_cases_or_runs.
Print Assumptions cases_or_gap.
Print Assumptions first_literal_runs.
Print Assumptions first_shape_gap.
Print Assumptions guard_runs.
Print Assumptions guard_gap.
Print Assumptions one_cases_runs.
Print Assumptions one_cases_gap.
Print Assumptions zero_stream.
Print Assumptions value_dependent.
Print Assumptions unlisted_laws.
Print Assumptions dead_code_lenient.
Print Assumptions dead_code_strict.
Print Assumptions then_literal.
Print Assumptions literal_binding_fixpoint.
Print Assumptions unfolding_tested.
Print Assumptions loss_counts.
Print Assumptions other_judgments.

(* Stream t zero and Silent describe exactly the same traces, yet only
   Silent exempts a consumer from typing (zero_stream above). *)
Theorem zero_is_silent t tr :
  describesStream (Stream t zero) tr <-> describesStream Silent tr.
Proof.
  unfold describesStream, good, counted, zero; simpl. split.
  - intros [Sf [_ C]]. destruct tr; simpl in *; auto; [contradiction|inversion C].
  - intros [->| ->]; simpl; intuition.
Qed.
Print Assumptions zero_is_silent.

(* Part two: SPEC.md and Unknown.v at c04cf53. *)
Require Import Core Erasure Sizes Relational Symbolic Safety CallPaths SharedWorlds Feasibility ContractPaths
  ContractCheck ContractLaws StreamBounds Unknown Review9Checks Review11Checks Review12Checks
  Review13Checks Review14Checks UnknownChecks.

(* ---- SPEC, the paragraph on Self alone. ---- *)
Theorem self_alone :
  (forall d n, run d Self (Num n) = Cut) /\
  checkContract (Number, single) Self = Some true.
Proof.
  split; [|vm_compute; reflexivity].
  induction d; intro n; [reflexivity|]. exact (IHd n).
Qed.

(* ---- SPEC table, "Positivity after increment". The unknown side listed
   there is Then incDec Self; incDec_everywhere is about Then Self incDec.
   For the listed side the symbolic paths do NOT agree in every context:
   they differ on a tuple input. ---- *)
Theorem listed_pair_not_everywhere :
  ~ sameUsing (lookupFor q1) (Then incDec Self) Self.
Proof.
  intro H. specialize (H [] OpaqueTuple (fun _ => false)). vm_compute in H. discriminate.
Qed.

(* ---- Reports. The six unknown sides of the SPEC table. ---- *)
Example reports_on_limits :
  reasons s A = Some (1, NoEstimate, SymbolicFault 0) /\
  reasons s E = Some (1, NoEstimate, SymbolicFault 0) /\
  reasons s (afterwards (atThree bad)) = Some (0, NoEstimate, SymbolicFault 0) /\
  reasons capOne throughAll = Some (0, UpperTooHigh, MissingInformation 0) /\
  reasons qm (afterCall splitFive) = Some (0, NoEstimate, MissingInformation 1) /\
  reasons q1 (Then incDec Self) = Some (0, LowerTooLow, MissingInformation 2) /\
  reasons s parityCross = Some (0, NoEstimate, SymbolicFault 0).
Proof. vm_compute. repeat split. Qed.

(* NoEstimate hides the interval the SPEC prose cites: the inner estimate
   0..2 exists but AssertOne turns it into Unproved for the whole body. *)
Example estimate_hidden :
  transfer qm splitFive [] Number emit = Stream Number (B 0 (Some 2)) /\
  option_map estimate (explainUnknown qm (afterCall splitFive)) = Some Unproved.
Proof. vm_compute. repeat split. Qed.

(* The reason is not a function of the open run. *)
Theorem report_not_run_invariant :
  allRunsEqual q1 (Then (AssertOne splitFive) Self) (beforeCall splitFive) /\
  reasons q1 (Then (AssertOne splitFive) Self) = Some (0, NoEstimate, MissingInformation 2) /\
  reasons q1 (beforeCall splitFive) = Some (0, LowerTooLow, MissingInformation 2).
Proof.
  split; [|vm_compute; split; reflexivity].
  intros call n _. unfold beforeCall. cbn [evalIn].
  assert (E : evalIn call [] splitFive (Num n) = ret (Num 5)) by (destruct n; reflexivity).
  now rewrite E.
Qed.
(* In the documented examples the labels invert: a safe body reports a
   fault, an unsafe one reports missing information. *)
Example labels_invert :
  reasons s (afterwards (atThree bad)) = Some (0, NoEstimate, SymbolicFault 0) /\
  V (afterwards (atThree bad)) = Some true /\
  reasons (Any,many) (guardFirst Self) = Some (0, NoEstimate, MissingInformation 1) /\
  checkWith [unboundedMixed] (guardFirst Self) = Some false.
Proof. vm_compute. repeat split. Qed.
(* The default suite has the same size for every contract tried. *)
Example suite_size :
  map (fun q => List.length (examplesFor q)) [qm; q1; s; capOne; (Number,single); (Any,many)] =
  [328; 328; 328; 328; 328; 328].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions self_alone.
Print Assumptions listed_pair_not_everywhere.
Print Assumptions reports_on_limits.
Print Assumptions estimate_hidden.
Print Assumptions report_not_run_invariant.
Print Assumptions labels_invert.
Print Assumptions suite_size.
```
