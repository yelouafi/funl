# Tenth review, of the model at e352f32

A check of [REVIEW-9-RESPONSE.md](REVIEW-9-RESPONSE.md), including its
closing reflection, and of the four new modules: [Symbolic.v](Symbolic.v),
[Safety.v](Safety.v), [BinaryCounts.v](BinaryCounts.v) and
[Review9Checks.v](Review9Checks.v). The language is still held fixed. The
question is unchanged: is the core sound, and do expressions that run
identically get the same verdict? [REVIEW.md](REVIEW.md) to
[REVIEW-9.md](REVIEW-9.md) cover the earlier models.

Every Coq claim below that is not already in the model is a `Lemma`,
`Theorem` or `Example` in the appendix, compiled against the thirty-two
model modules. In the appendix `V e` abbreviates
`verify 0 Number signature [] e`.

## Verified

- The thirty-two modules, the appendices of REVIEW-8 and REVIEW-9, and the
  regrouping example in the response compile under Coq 8.16.1.
  `coqchk -silent` passes on each. All 204 `Print Assumptions` report
  `Closed under the global context`. There is no `Admitted` and no axiom.
- The modules also compile under Coq 8.18.0. The appendix below was
  compiled under 8.18.0 only.

## What holds

- **The three leaks of REVIEW-9 are closed.** `constCases`, `incDec` and
  `eachDead` are decided. The method is a bound on how many predecessors a
  body can take before it needs a call, and one representative input per
  class (`symbolic`, `representatives`). The bound comes from the
  expression, so the result covers every number.
- **The boundary theorem is real.** On numeric inputs with no fixed
  arguments, an unknown safety result implies an input whose run with
  calls cut does not finish (`uncertainty`). Bodies that never demand a
  call are decided, and equal open runs give equal verdicts
  (`independent_decided`, `independent_coherence`). This includes bodies
  with `Each` and `TupleCases`. No counterexample was found.
- **One safety entry point with three honest results.**
  - `verify_open` and `verify_closed`: proved means safe for every
    implementation of the calls that meets the contract, and safe at every
    depth once the recursion is closed.
  - `verify_counter`: refuted is always backed by a legal implementation
    and a numeric input that violate the contract.
  - `verify_includes` keeps every approval of `acceptsIn`.
    `safety_includes_shared` keeps every definite `openCheck` result at
    the chosen key.
- **No unsoundness was found.** Probes with `Each`, `TupleCases`, nested
  cases, chains of `Inc`, `AssertOne Self` and `All Self` matched the
  evaluator (`probes`).
- **Counts and safety do not contradict each other.** When `verify` proves
  a body and `count` returns a number, the number lies within the declared
  bounds (`verify_count_consistent`, not in the model).
- **`doubling_count` is general** and the count at 1000 is computed.
- **The response reports its own counterexample**, the regrouping example,
  and draws a lesson from it. That is the right habit. The lesson is
  examined next.

## The reflection

The response ends with an account of the whole experiment. Its history is
accurate: the separation of failure from fault, then of safety, counts and
progress, and the list of what each summary forgot (a total count forgets
kinds, counts by kind forget order, separate call results forget that two
calls agree).

Its new lesson is this:

> The laws hold for the information we compute. They can still fail for
> the procedure that decides which proofs to try.

and, of the regrouping example, "The remaining counterexample is a
limitation of our proof search." The findings below show that this is
half right, and that the wrong half decides the next step.

### 1. The incoherence is not one spelling

`safety` tries four things in order and takes the first definite result:

1. `accepts`;
2. the shared table, for the optional contract;
3. `sweep`, a run with calls cut on one representative per class;
4. a structural rule, at two shapes only. For `Then a b`, the left part
   must pass `sweep` at `(Number, single)`, and the right part is proved
   recursively. For `Cases`, both arms are proved recursively.

No rule descends into `Or`, `LetIn`, `One`, `All`, `AssertOne`,
`TupleCases` or the left of a `Then`. A proof found by rule 4 is therefore
lost under any of them.

```coq
G := guardedUse Self
W := Cases signature G G

V W                    = Some true
V (Then Input W)       = Some true
V (Then W Input)       = None
V (Or W (Fail Number)) = None
V (Or (Fail Number) W) = None
V (LetIn W (Var 0))    = None
V (One W)              = None
```

- `W` uses one method and a case split. There is no mixed proof in it
  (`spine_only`).
- The rewritten forms run as `W` at every depth: right unit, both units of
  `Or`, and `LetIn e (Var 0)` (`spine_same_runs`).
- Associativity fails with no trailing identity. `Then (Then Inc C) G` is
  proved and `Then Inc (Then C G)` is unknown, with equal runs for every
  call (`assoc_fails`).
- Distribution over a choice, the law of REVIEW-7, fails again.
  `Then (Or incDec (Fail Number)) G` is proved and the distributed form is
  unknown (`distribution_fails`).
- `verify` is not a congruence. `V W = V G`, and three contexts give the
  two different verdicts (`not_congruent`).

The property itself is invariant: `obligation q (Then e Input) <->
obligation q e` (`obligation_right_unit`). So each `None` above is
incompleteness of the checker (`unproved_but_true`).

### 2. It is the interface between proofs, not the order of search

The rule for `Then a b` passes one fact about `a` to the proof of `b`: `a`
gives exactly one number and demands no call. When `a` contains a call
there is no fact to pass. Reordering the four methods does not change
that.

The response says that in the regrouping example "the ordered result
already contains the same information on both sides". On an unknown input
the ordered analysis returns `Unknown` for both sides (`domain_is_blind`).
The two sides agree because neither holds anything.

At a concrete input the picture is different. For every `n`,

```coq
openAt [n] mixedProof n = Some true
openAt [n] (Then mixedProof Input) n = openAt [n] mixedProof n
```

(`pointwise_already_coherent`). The second line follows from the model's
own congruence theorem. The ordered analysis with a shared table already
proves both spellings, one input at a time. What is missing is the same
analysis for all inputs at once.

So the failure is the one of the earlier rounds. A verdict is decided by
rules attached to positions in the syntax, and the facts that cross a
position are too few. It is a loss of information at an interface. The
term "proof search" hides this.

### 3. The scope of the boundary theorem

- The theorem is about `safety`: domain `Number`, no fixed arguments. For
  any other interface `verify` is `acceptsIn` and nothing more.
- There the call-free pair of REVIEW-7 returns. `merged` and `separate`
  run identically. At domain `Any`, and at domain `Number` with one fixed
  argument, `verify` gives `None` and `Some true` (`other_interfaces`).

### 4. The key is a precision parameter

`verify` takes a key for the shared table. A different key can move a
result between unknown and definite: `guardedUse (atLiteral 3)` is `None`
at key 0 and `Some false` at key 3, and `twice3` is `None` at key 0 and
`Some true` at key 3 (`key_dependence`). Two keys never give opposite
definite results, by the model's `verify_agreement`. No rule chooses the
key.

### 5. Counts

- The leak of REVIEW-9 is gone from `verify` and remains in `count`:
  `via 0` gives `Count 1` and `via 2` gives `Inconclusive` (`via_now`).
- The compact count depends on spelling. `doublingU` wraps the recursive
  arm of `doubling` in a right unit and runs identically. `compact` returns
  `None` for it, and `count` falls back to the ordered analysis
  (`compact_right_unit`).
- `count` and `verify` are two answers to the count question. They are
  consistent, and no theorem derives one from the other.

### 6. Cost

Measured here with `vm_compute` under Coq 8.18.0, single runs.

- `sweep` holds every answer. Take `merged` followed by `k` steps of `Or
  Input Input`, under a contract with lower bound 1, which `accepts`
  rejects. `verify` takes 0.02 s at `k = 15`, 0.77 s at 20 and 3.2 s at 22.
  Under `(Number, many)` the body at 17 is accepted in 0.02 s.
- `count` on `doublingU` takes 0.40 s at input 20 and 1.85 s at 22. On
  `doubling` at 22 it takes 0.001 s.
- The classes are cheap. A chain of 200 cases before `guardedUse Self`
  takes 0.003 s.

## The direction

The response proposes to keep the language fixed and to "transport a
safety proof" across two laws of sequencing, the right unit and
regrouping. Keeping the language fixed is right. The test is the wrong
shape.

- Finding 1 shows that the laws to transport are the whole table, at
  every position, with congruence on top.
- Each transport rule is one more rule attached to a spelling. The
  response itself warns against "a rule recognizing a trailing `Input`".
  Transport rules differ from that in degree.

Finding 2 points at another step. The ordered analysis is already
coherent per input, by theorems in the model. Make it work for all inputs
and make the verdict a function of its value. The value needs three
things at once:

1. **A symbolic entry.** The input as an unknown number with an offset, so
   that `Inc` followed by a predecessor returns to the same key. The
   budget argument of `Symbolic.v` justifies a finite set of classes.
2. **The ordered effect with a shared table keyed by that symbolic
   number.** This exists. Its laws and its congruence are proved.
3. **A reply that is legal and untracked**, for a call at an unknown key,
   in place of `Unknown`. Everything that `accepts` proves would then be
   inside the same value, including `chain`.

`accepts` and `sweep` would become projections of this analysis, and the
structural rule of `safety` would go. Invariance under the units,
associativity, distribution and congruence would follow from the laws of
the operators.

This is a proposal. It is not prototyped. Item 3 needs a soundness proof
against calls that are not correlated, and it is not shown that the value
subsumes `accepts` on every body.

The last claim of the reflection deserves agreement: nothing found so far
shows that a functional logic language rules out a predictable discipline.
Ten rounds show something narrower. Each time a verdict was assembled
from separate checks joined at syntactic positions, a law of the evaluator
broke it. Each time a verdict was a function of one value with proved
operator laws, the laws held as far as the value reached.

## Still open from the earlier reviews

- No tuple filter for an `Any` input.
- `productive` does not model `One` cutting demand or a map over a recursive
  stream. Progress has several partial judgments (`total`, `productive`,
  `repeatable`, the swept repetition) and no single one.
- Size facts are lost through `All`.
- Fixed-argument and output sizes are untracked.
- Lower bounds under plain `accepts` are self-justifying, by design.
- The checkers disagree on dead code.
- No differential test against the Machine.

## Not checked

- The funl Machine was not run.
- That every incoherence of `verify` on numeric inputs is of the kind in
  finding 1. No other kind was found.
- That a refutation by `sweep` is also a violation in the closed program.
  It should be, since such a run finishes without a call.
- The proposal under "The direction".
- The timings are single runs on one machine.

## Appendix: checks

After building the thirty-two modules, `coqc -Q . "" Review10.v` on the
following.

```coq
Require Import Core Erasure Checks ShapeCounts FilterCoherence Relational RankedCalls RankedChecks
  Review7Checks Review8Checks Symbolic Safety Batches BinaryCounts Review9Checks.
From Coq Require Import List Bool Arith Lia NArith.
Import ListNotations.

Definition V e := verify 0 Number signature [] e.
Definition G := guardedUse Self.
(* One proof method (the shared table) plus a case split: no "mixed" proof. *)
Definition W := Cases signature G G.

Lemma append_done s : append s Done = s.
Proof. induction s; simpl; congruence. Qed.

(* ---- 3a/3b. The fallback rules descend only through the right of
   Then and through Cases. Every other position loses the proof. ---- *)
Theorem spine_only :
  V W = Some true /\ accepts Number signature W = false /\ openCheck 0 W = None /\
  V (Then Input W) = Some true /\
  V (Then W Input) = None /\
  V (Or W (Fail Number)) = None /\ V (Or (Fail Number) W) = None /\
  V (LetIn W (Var 0)) = None /\ V (One (One W)) = None /\ V (One W) = None.
Proof. repeat split; reflexivity. Qed.
Theorem spine_same_runs fixed d x :
  runIn fixed d (Then W Input) x = runIn fixed d W x /\
  runIn fixed d (Or W (Fail Number)) x = runIn fixed d W x /\
  runIn fixed d (Or (Fail Number) W) x = runIn fixed d W x /\
  runIn fixed d (LetIn W (Var 0)) x = runIn fixed d W x /\
  runIn fixed d (One (One W)) x = runIn fixed d (One W) x.
Proof.
  repeat split; revert fixed d x; apply run_congruence; intros call env x.
  - change (bind (evalIn call env W x) ret = evalIn call env W x). apply bind_identity.
  - change (append (evalIn call env W x) Done = evalIn call env W x). apply append_done.
  - reflexivity.
  - change (bind (evalIn call env W x) (fun v => ret v) = evalIn call env W x). apply bind_identity.
  - cbn [evalIn]. destruct (evalIn call env W x); reflexivity.
Qed.

(* Associativity fails with no trailing identity. *)
Definition C := Cases signature (Fail Number) Input.
Theorem assoc_fails :
  (forall call env x, evalIn call env (Then (Then Inc C) G) x = evalIn call env (Then Inc (Then C G)) x) /\
  V (Then (Then Inc C) G) = Some true /\ V (Then Inc (Then C G)) = None.
Proof.
  split; [intros; cbn [evalIn]; apply bind_group|split; reflexivity].
Qed.
(* Distribution over the producer (the round-7 law) fails. *)
Theorem distribution_fails :
  (forall call env x, evalIn call env (Then (Or incDec (Fail Number)) G) x =
                      evalIn call env (Or (Then incDec G) (Then (Fail Number) G)) x) /\
  V (Then (Or incDec (Fail Number)) G) = Some true /\
  V (Or (Then incDec G) (Then (Fail Number) G)) = None.
Proof. split; [intros; apply eval_distributes|split; reflexivity]. Qed.
(* Not a congruence: equal verdicts of parts, different verdicts of wholes. *)
Theorem not_congruent :
  V W = V G /\ V (Then W Input) <> V (Then G Input) /\
  V (Or W (Fail Number)) <> V (Or G (Fail Number)) /\ V (One W) <> V (One G).
Proof. repeat split; discriminate. Qed.

(* The semantic property itself is invariant: None is pure incompleteness. *)
Theorem obligation_right_unit q e : obligation q (Then e Input) <-> obligation q e.
Proof.
  assert (E : forall call x, evalIn call [] (Then e Input) x = evalIn call [] e x).
  { intros. change (bind (evalIn call [] e x) ret = evalIn call [] e x). apply bind_identity. }
  split; intros H call L x X; [rewrite <- E|rewrite E]; auto.
Qed.
Corollary unproved_but_true :
  obligation signature (Then mixedProof Input) /\ V (Then mixedProof Input) = None.
Proof.
  split; [|reflexivity]. apply obligation_right_unit.
  exact (verify_open 0 Number signature [] mixedProof eq_refl [] (Forall2_nil _)).
Qed.

(* ---- Diagnosis. The ordered domain, run at a concrete input with
   that input as the key, already proves BOTH spellings, and agrees on
   them by its own congruence theorem. What is missing is only the
   all-inputs (symbolic entry) version of this analysis. ---- *)
Theorem pointwise_already_coherent n :
  openAt [n] mixedProof n = Some true /\
  openAt [n] (Then mixedProof Input) n = openAt [n] mixedProof n.
Proof.
  split.
  - unfold openAt, row, mixedProof, incDec, guardedUse. cbn [assignments].
    unfold everyReply, replies.
    cbn [assignments fold_right analyze sequence choice unitEffect keyed successor numeric].
    unfold consult, assign. rewrite Nat.eqb_refl. reflexivity.
  - apply openAt_congruent. exact (proj1 (proj2 (units mixedProof Number))).
Qed.
(* The symbolic (Entry) run of the same domain knows nothing on either
   side: the law holds there between two Unknowns. *)
Example domain_is_blind calls :
  analyze calls mixedProof [] Entry = Unknown /\
  analyze calls (Then mixedProof Input) [] Entry = Unknown.
Proof. split; reflexivity. Qed.

(* ---- 1. Scope of the headline claims. ---- *)
(* "Inconclusive requires a demanded call" is about safety, i.e. Number
   domain and no fixed arguments. verify elsewhere is plain acceptsIn,
   and the round-7 pair is back, on call-free bodies. *)
Theorem other_interfaces :
  callFree merged = true /\ callFree separate = true /\
  (forall fixed fuel x, runIn fixed fuel merged x = runIn fixed fuel separate x) /\
  verify 0 Any oneNumber [] merged = None /\ verify 0 Any oneNumber [] separate = Some true /\
  verify 0 Number oneNumber [Number] merged = None /\
  verify 0 Number oneNumber [Number] separate = Some true /\
  verify 0 Number oneNumber [] merged = Some true.
Proof. split; [|split; [|split; [exact same_filter|]]]; repeat split; reflexivity. Qed.
(* The key is a free precision parameter: it moves results between
   unknown and definite (never between the two definite answers). *)
Definition twice3 := LetIn (Then (atLiteral 3) FilterNum) (Then (atLiteral 3) Inc).
Example key_dependence :
  verify 0 Number signature [] (guardedUse (atLiteral 3)) = None /\
  verify 3 Number signature [] (guardedUse (atLiteral 3)) = Some false /\
  verify 0 Number signature [] twice3 = None /\
  verify 3 Number signature [] twice3 = Some true.
Proof. repeat split; reflexivity. Qed.

(* ---- 2. Soundness probes: every definite answer matched the evaluator. ---- *)
Example probes :
  V (Then Each Inc) = Some false /\
  verify 0 Number (Number,many) [] (Then (All (Or Input Inc)) Each) = Some true /\
  V (TupleCases signature Input Input) = Some false /\
  V (Then (Lit (Num 7)) (Cases signature Input (Cases signature Input (Cases signature Input
       (Cases signature (Then (Lit (Tup [])) Inc) Input))))) = Some true /\
  V (Then Inc (Then Inc (Cases signature Input (Cases signature Input
       (Cases signature (Then (Lit (Tup [])) Inc) Input))))) = Some false /\
  V (AssertOne Self) = Some false /\ V (All Self) = Some false /\
  verify 0 Number (Tuple,single) [] (All Self) = None.
Proof. repeat split; reflexivity. Qed.

(* ---- 3c/4. Counts are a separate judgment. ---- *)
(* Consistent with verify wherever both are definite (not in the files). *)
Theorem verify_count_consistent key q u e n i :
  verify key Number q [] e = Some true -> count u e n = Count i ->
  lo (snd q) <= N.to_nat i /\ capped (hi (snd q)) (N.to_nat i).
Proof.
  intros Vf Ct.
  pose proof (verify_closed key Number q [] e Vf [] (Forall2_nil _) (S n) (Num n) I) as M.
  destruct (count_total u e n i Ct (S n)) as [[_ [Lo Hi]] Cm].
  specialize (Cm (Nat.lt_succ_diag_r n)).
  change (runIn [] (S n) e (Num n)) with (run (S n) e (Num n)) in M.
  destruct M as [_ [L H]]. specialize (L Cm). specialize (Lo Cm).
  unfold Sizes.exactly in Lo, Hi. simpl in Lo, Hi.
  assert (E : size (run (S n) e (Num n)) = N.to_nat i) by lia.
  rewrite <- E. split; assumption.
Qed.
(* The round-9 leak is gone from verify (old acceptance) but not from count. *)
Example via_now :
  V (via 0) = Some true /\ V (via 2) = Some true /\
  count Any (via 0) 1 = Count 1%N /\ count Any (via 2) 1 = Inconclusive.
Proof. repeat split; reflexivity. Qed.
(* The binary count is itself spelling-sensitive: a right unit sends it
   back to the materialised sequence (same answer, exponential cost). *)
Definition doublingU := Cases (Number,many) (Lit (Num 0)) (Then (Or Self Self) Input).
Theorem compact_right_unit :
  (forall fixed d x, runIn fixed d doublingU x = runIn fixed d doubling x) /\
  compact Number doubling 12 = Some 4096%N /\ compact Number doublingU 12 = None /\
  count Number doublingU 12 = Count 4096%N.
Proof.
  split; [|repeat split; reflexivity]. apply run_congruence.
  intros call env [[|n]|xs]; try reflexivity.
  change (bind (append (call (Num n)) (call (Num n))) ret = append (call (Num n)) (call (Num n))).
  apply bind_identity.
Qed.

Print Assumptions spine_same_runs.
Print Assumptions assoc_fails.
Print Assumptions distribution_fails.
Print Assumptions obligation_right_unit.
Print Assumptions unproved_but_true.
Print Assumptions pointwise_already_coherent.
Print Assumptions other_interfaces.
Print Assumptions verify_count_consistent.
Print Assumptions compact_right_unit.
```
