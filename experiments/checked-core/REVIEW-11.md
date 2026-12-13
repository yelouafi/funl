# Eleventh review, of the model at 48ed0f7

A check of [REVIEW-10-RESPONSE.md](REVIEW-10-RESPONSE.md) and of the four
new modules: [CallPaths.v](CallPaths.v), [SharedWorlds.v](SharedWorlds.v),
[PathLaws.v](PathLaws.v) and [Review10Checks.v](Review10Checks.v). The
language is still held fixed. The question is unchanged: is the core
sound, and do expressions that run identically get the same verdict?
[REVIEW.md](REVIEW.md) to [REVIEW-10.md](REVIEW-10.md) cover the earlier
models.

Every Coq claim below that is not already in the model is a `Lemma`,
`Theorem` or `Example` in the appendix, compiled against the thirty-six
model modules. In the appendix `V e` abbreviates
`verify 0 Number signature [] e`.

## Verified

- The thirty-six modules and the appendices of REVIEW-8, REVIEW-9 and
  REVIEW-10 compile under Coq 8.16.1. `coqchk -silent` passes on each. All
  250 `Print Assumptions` report `Closed under the global context`: 230 in
  the modules and 20 in the appendices. There is no `Admitted` and no
  axiom.
- The modules also compile under Coq 8.18.0. The appendix below was
  compiled under 8.18.0 only.
- The paper cited by the response exists as described: Nguyễn,
  Tobin-Hochstadt and Van Horn, "Higher-order symbolic execution for
  contract verification and refutation" (arXiv 1507.04817, JFP 2016). Its
  section 3.2.3 was not opened.

## What holds

This round changes the shape of the model. The response withdraws the
proposal to transport proofs and builds the shared symbolic analysis that
REVIEW-10 proposed, with two improvements of its own: keys that include
sums and returned numbers, and a tree of questions in place of a budget of
classes.

- **One value, and the verdict is a function of it.** `decideOpen`
  compiles a body to a plan. A world answers the questions that the plan
  asks. `same e f` means that the two plans give the same ordered result
  in every world, environment and input. `decision_same` proves that `same`
  bodies get the same verdict, for any witness suite.
- **The laws are theorems on that value.** `path_units`,
  `path_associativity`, `path_distribution`, `path_once` and `path_assert`
  cover both units of `Then` and of `Or`, left zero, both associativities,
  distribution over a choice of producers, `LetIn a (Var 0)`, and the laws
  of `One` and `AssertOne`.
- **Congruence is a theorem.** `in_context` covers every compound
  constructor, with the replaced expression used zero, one or many times.
  `verdict_in_context` then preserves all three verdicts.
- **Further laws hold** and are proved in the appendix: `LetIn Input
  (Then (Var 0) Self)` is `Self`, `One Input` is `Input`, `Then (Lit
  (Num 2)) Inc` is `Lit (Num 3)`, and `AssertOne Input` is `Input`
  (`more_laws`). A case with two equal constant arms gets the verdict of
  the constant under any suite (`constant_case`).
- **The counterexamples of REVIEW-10 are closed.** `spine`, `regrouping`,
  `shared_numbers` and `literal_sharing` are as stated.
- **No unsoundness was found.**
  - `decision_open` and `decision_closed`: an approval gives the open
    property and safety at every depth, for any suite. Approval ranges
    over every abstract world, which is more than the concrete ones. Two
    keys that denote one number may get different replies in a world. That
    can lose a proof and cannot create one.
  - `replay` and `decision_counter`: a refutation comes with a legal call
    and an input from the suite that violate the contract.
  - Two suites never give opposite definite answers (`suites_agree`, not
    in the model). A suite can only move a result between unknown and
    refuted.
- **`sweep_refutes_closed`** settles a point left open in REVIEW-10.

The response asks for "a failure of one of the stated laws with the
witness suite held fixed". There is none. `decision_same` rules it out.

## Findings

### 1. The gap is wider than the reassociation of a sum

The response gives one pair with equal runs and different verdicts: a call
at `(x + 1) + x` and a call at `x + (x + 1)` (`arithmetic_boundary`). The
same gap appears with no call.

```coq
plusOneB := LetIn (Lit (Num 1)) (AddVar 0)
e1  := Then plusOneB (Cases signature bad Input)
e1' := Then Inc      (Cases signature bad Input)

decideOpen e1  = None
decideOpen e1' = Some true
V e1           = Some true
```

- `e1` adds the literal 1 and takes a predecessor. A world may answer that
  `x + 1` is zero. The body calls nothing, every path of it is definite,
  and it runs as `e1'` on every number (`call_free_unknown`).
- In the zero arm of a case on `x`, a second test of `x + x` may be
  answered "nonzero" (`zero_of_sum_unknown`).
- Other spellings of a key lose a proof in the same way: `x + 2` as two
  increments or as `+ 2`, `x + x` or `(pred x + 1) + x`, and a call on a
  returned number reached through `Inc` or through `+ 1`
  (`key_spellings`, `key_spellings_same_runs`).

REVIEW-10 recorded that `verify` decides every body that demands no call
(`independent_decided`). `decideOpen` does not have that property.

### 2. The shape of the gap, on bodies without an opaque step

`covered e` is the model's condition that every path of the plan is
definite. For two covered bodies with equal open runs:

- the witness found in any suite is the same (`covered_same_witness`);
- a refutation of one is a refutation of the other
  (`covered_refutation_coherent`).

Neither theorem is in the model. Together with soundness they leave one
possible disagreement on covered bodies: `Some true` against `None`. Its
cause is always a world that no function and no input can produce. This
is a precise target. Remove the infeasible worlds, and equal open runs
give equal verdicts on covered bodies, up to the search for a witness.

### 3. An opaque step can hide a refutation

`decideOpen` treats the contents of a tuple as unknown.

- `firstElement := Then (All Input) (One Each)` is accepted by `accepts`
  and by `verify`. `decideOpen` returns `None` (`accepted_but_unknown`).
- `hidden := Or (Then (Lit (Tup [])) Each) bad` runs as `bad`.
  `decideOpen bad = Some false` and `decideOpen hidden = None`. `verify`
  refutes both (`hole_hides_refutation`).

The response states the first limit. The second is a refuted program that
becomes unknown under a rewrite that changes no run.

### 4. Another checker, with one contract

- `decideOpen` has no contract parameter. It checks `(Any, optional)` on a
  numeric input with no fixed arguments.
- `verify` covers the other contracts and interfaces, the call-free
  bodies of finding 1, and bodies with `Each` and `TupleCases`.
  `decideOpen` covers every spelling of REVIEW-10, `dynamic`, and literal
  keys with no key to choose.
- Definite answers of the two agree (`agrees_with_verify`).
- The response says "I have no general subsumption proof for `accepts` or
  `sweep`." No accepted covered body was found that `decideOpen` leaves
  unknown. There is no theorem.

A user still has no single entry point.

### 5. Cost

Measured here with `vm_compute` under Coq 8.18.0, single runs.

- **Calls on returned numbers.** Each returned number is a new key. A
  chain of such calls has 138, 930 and 5250 leaves at lengths 2, 4 and 6.
  `decideOpen` takes 0.08 s at length 6, 2.1 s at 9 and 31 s at 12.
  `accepts` passes the chain of length 12 at once.
- **Distinct literal keys.** 1821, 5466 and 16401 leaves for 6, 7 and 8
  keys. `decideOpen` takes 0.15 s at 8 keys and 1.8 s at 10.
- **Cases on the input** are linear: 200 nested cases, 201 leaves, 0.42 s.
- **Many answers in one leaf** were cheap in the cases tried: `2 ^ 14`
  answers are refuted in 0.01 s.

## The direction

The design has converged on the structure that the last four reviews
asked for: one value, a verdict that is a function of it, laws proved on
the operators, and invariance in context proved once. The remaining work
is about precision and scope. It no longer concerns the architecture.

The response proposes "a verified arithmetic normalization" of the two
sums. A normal form is needed. It is one of four parts.

1. **A canonical linear form** for a key: a constant plus coefficients
   over atoms, where an atom is the input or a returned number. This
   closes reassociation, commutation, and `Inc` against `+ 1`.
2. **The zero test on that form.** A sum is zero exactly when its constant
   is zero and each atom with a positive coefficient is zero. This closes
   `zero_of_sum_unknown`.
3. **Facts from earlier answers.** After the answer "`x` is nonzero, with
   predecessor `p`", the key `x` is `p + 1`. The normal form depends on
   the path. This closes `(pred x + 1) + x`.
4. **Congruence for calls.** Equal arguments give equal replies, including
   the returned number.

The general statement behind the four is the feasibility of a world:
linear arithmetic over the naturals with one unknown function. Approve
when every feasible world is safe. With finding 2 that would give the
theorem the project has been looking for, on covered bodies: equal open
runs give equal verdicts, up to the search for a witness. Recursion does
not stand in the way, because the check is about open runs under a fixed
contract for the calls.

Two steps come before more precision.

- **Settle the entry point.** Give `decideOpen` a contract parameter and
  prove that it subsumes `accepts` on covered bodies, or call it from
  `verify`.
- **State where unknown can come from.** For a covered body, `None` means
  an infeasible world (the contract holds) or a suite that is too small
  (it does not). For other bodies add an opaque step. The ingredients are
  in the model. The statement is the theorem that REVIEW-9 asked for.

These are proposals. That the feasibility question is decidable is
believed and not proved here. The restricted check is not built.

## Still open from the earlier reviews

- No tuple filter for an `Any` input.
- Progress has several partial judgments and no single one.
- Size facts are lost through `All`.
- Fixed-argument and output sizes are untracked.
- Lower bounds under plain `accepts` are self-justifying, by design.
- The checkers disagree on dead code.
- Counts: the `via` leak and the fallback on `doublingU` remain, as the
  response says.
- No differential test against the Machine.

## Not checked

- The funl Machine was not run.
- That `accepts Number signature e = true` implies
  `decideOpen e = Some true` on covered bodies.
- That every pair of covered bodies with equal runs and verdicts `Some
  true` and `None` falls under one of the four causes listed.
- That the check restricted to feasible worlds is complete on covered
  bodies.
- The timings are single runs on one machine.

## Appendix: checks

After building the thirty-six modules, `coqc -Q . "" Review11.v` on the
following.

```coq
Require Import Core Erasure Termination ShapeCounts Relational Review7Checks Review8Checks RankedChecks
  Symbolic Safety BinaryCounts Review9Checks CallPaths SharedWorlds PathLaws Review10Checks.
From Coq Require Import List Bool Arith Lia NArith.
Import ListNotations.

Definition bad := Then (Lit (Tup [])) Inc.
Definition V e := verify 0 Number signature [] e.
Definition plusOneB := LetIn (Lit (Num 1)) (AddVar 0).

(* ---- 3a. Unknown with NO call and NO tuple operation. ---- *)
(* x+1 by addition, then predecessor: the world may call x+1 zero. *)
Definition e1 := Then plusOneB (Cases signature bad Input).
Definition e1' := Then Inc (Cases signature bad Input).
Theorem call_free_unknown :
  (forall call env n, evalIn call env e1 (Num n) = evalIn call env e1' (Num n)) /\
  callFree e1 = true /\ covered e1 = true /\
  decideOpen e1 = None /\ decideOpen e1' = Some true /\ V e1 = Some true.
Proof.
  split; [|repeat split; vm_compute; reflexivity].
  intros call env n. cbn [e1 e1' plusOneB evalIn addLocal nth_error ret bind append].
  rewrite Nat.add_1_r. reflexivity.
Qed.
(* In the zero arm, x+x is tested again and may be called nonzero. *)
Definition e2 := Cases signature (Then twiceInput (Cases signature Input bad)) Input.
Theorem zero_of_sum_unknown :
  (forall call env n, evalIn call env e2 (Num n) = evalIn call env (Cases signature Input Input) (Num n)) /\
  callFree e2 = true /\ decideOpen e2 = None /\
  decideOpen (Cases signature Input Input) = Some true /\ V e2 = Some true.
Proof.
  split; [intros call env [|n]; reflexivity|repeat split; vm_compute; reflexivity].
Qed.

(* ---- 3a. Key spellings beyond re-association. ---- *)
Definition gk a b := LetIn (Then a (Then Self FilterNum)) (Then b (Then Self Inc)).
Definition plusTwoA := Then Inc Inc.
Definition plusTwoB := LetIn (Lit (Num 2)) (AddVar 0).
Definition rebuiltSum := LetIn Input (Then rebuild (AddVar 0)).
Theorem key_spellings :
  (* x+1: Inc vs adding the literal 1 *)
  decideOpen (gk Inc Inc) = Some true /\ decideOpen (gk Inc plusOneB) = None /\
  (* x+2: two increments vs adding the literal 2 *)
  decideOpen (gk plusTwoA plusTwoA) = Some true /\ decideOpen (gk plusTwoA plusTwoB) = None /\
  (* x+x vs (pred x + 1)+x *)
  decideOpen (gk twiceInput twiceInput) = Some true /\ decideOpen (gk twiceInput rebuiltSum) = None /\
  (* a payload key works when spelled identically, not across Inc / +1 *)
  decideOpen (gk (Then Self FilterNum) (Then Self FilterNum)) = Some true /\
  decideOpen (gk (Then Inc (Then Self FilterNum)) (Then plusOneB (Then Self FilterNum))) = None.
Proof. vm_compute. repeat split. Qed.
Theorem key_spellings_same_runs call env x :
  evalIn call env (gk Inc plusOneB) x = evalIn call env (gk Inc Inc) x /\
  evalIn call env (gk plusTwoA plusTwoB) x = evalIn call env (gk plusTwoA plusTwoA) x.
Proof.
  split; destruct x as [n|xs]; try reflexivity;
    cbn [gk plusOneB plusTwoA plusTwoB evalIn addLocal nth_error ret bind append];
    rewrite ?Nat.add_1_r, ?(Nat.add_comm n 2); reflexivity.
Qed.

(* ---- 3a/4. Holes: an accepted body left unknown, and a hole that
   hides a refutation of an identically running body. ---- *)
Definition firstElement := Then (All Input) (One Each).
Theorem accepted_but_unknown :
  accepts Number signature firstElement = true /\ V firstElement = Some true /\
  decideOpen firstElement = None /\ covered firstElement = false.
Proof. vm_compute. repeat split. Qed.
Definition hidden := Or (Then (Lit (Tup [])) Each) bad.
Theorem hole_hides_refutation :
  (forall call env x, evalIn call env hidden x = evalIn call env bad x) /\
  decideOpen hidden = None /\ decideOpen bad = Some false /\ V hidden = Some false.
Proof. split; [reflexivity|vm_compute; repeat split]. Qed.

(* ---- 3. Shape of the remaining gap on hole-free bodies:
   refutations ARE invariant under equal runs; only proofs are not. ---- *)
Lemma covered_fails e t : covered e = true ->
  (fails (program e) t = false <->
   meets signature (evalIn (implementation t) [] e (Num (input t)))).
Proof.
  intro H. pose proof (proj1 (allPaths_spec resolved (program e) blank) H
    (concrete (input t) (implementation t)) (fun q b E => ltac:(discriminate))) as C.
  unfold resolved in C. unfold fails.
  destruct (observePath _) as [b|] eqn:E; [|discriminate].
  rewrite <- (concrete_result e _ _ _ (conforms t) E). destruct b; intuition discriminate.
Qed.
Definition sameOpenRuns e f := forall call n, legal call ->
  evalIn call [] e (Num n) = evalIn call [] f (Num n).
Theorem covered_same_witness trials e f :
  covered e = true -> covered f = true -> sameOpenRuns e f ->
  witness trials (program e) = witness trials (program f).
Proof.
  intros A B R. assert (F : forall t, fails (program e) t = fails (program f) t).
  { intro t.
    destruct (fails (program e) t) eqn:X, (fails (program f) t) eqn:Y; auto.
    - apply (covered_fails f t B) in Y. rewrite <- (R _ _ (conforms t)) in Y.
      apply (covered_fails e t A) in Y. congruence.
    - apply (covered_fails e t A) in X. rewrite (R _ _ (conforms t)) in X.
      apply (covered_fails f t B) in X. congruence. }
  unfold witness. induction trials; simpl; auto. now rewrite F, IHtrials.
Qed.
Theorem covered_refutation_coherent trials e f :
  covered e = true -> covered f = true -> sameOpenRuns e f ->
  decideWith trials e = Some false -> decideWith trials f = Some false.
Proof.
  intros A B R D.
  assert (N : ~ universal f).
  { intro U. assert (Ue : universal e).
    { intros call L [n|xs] X; [|contradiction]. rewrite (R call n L). exact (U call L (Num n) I). }
    pose proof (proj2 (decision_exact _ _ _ D) Ue). discriminate. }
  unfold decideWith, decidePlan in *.
  destruct (proves (program f)) eqn:P.
  - exfalso. apply N. apply (decision_open trials). unfold decideWith, decidePlan. now rewrite P.
  - rewrite <- (covered_same_witness trials e f A B R).
    destruct (proves (program e)); [discriminate|].
    destruct (witness trials (program e)); [reflexivity|discriminate].
Qed.

(* ---- 1. Suites: definite answers never flip. ---- *)
Theorem suites_agree s t e a b :
  decideWith s e = Some a -> decideWith t e = Some b -> a = b.
Proof.
  intros A B. apply Bool.eq_true_iff_eq.
  rewrite (decision_exact _ _ _ A), (decision_exact _ _ _ B). reflexivity.
Qed.

(* ---- 3b. More laws that hold for [same] (not in PathLaws). ---- *)
Theorem more_laws :
  same (LetIn Input (Then (Var 0) Self)) Self /\ same (One Input) Input /\
  same (Then (Lit (Num 2)) Inc) (Lit (Num 3)) /\ same (AssertOne Input) Input.
Proof.
  repeat split; intros env x w.
  - cbn [compile]. rewrite view_pipe. cbn [view bindPath singleton].
    rewrite view_pipe. cbn [view bindPath singleton compile nth_error concatPath].
    now rewrite !concat_unit.
Qed.
(* Program-level agreement is enough for the verdict even when [same]
   fails on tuple inputs: a numeric case with equal constant arms. *)
Theorem constant_case trials :
  decideWith trials (Cases signature (Lit (Num 0)) (Lit (Num 0))) = decideWith trials (Lit (Num 0)).
Proof.
  unfold decideWith, decidePlan.
  assert (P : samePlan (program (Cases signature (Lit (Num 0)) (Lit (Num 0)))) (program (Lit (Num 0)))).
  { intro w. cbn. destruct (w (Zero, Initial)); reflexivity. }
  now rewrite (proves_same _ _ P), (witness_same trials _ _ P).
Qed.

Print Assumptions call_free_unknown.
Print Assumptions key_spellings_same_runs.
Print Assumptions hole_hides_refutation.
Print Assumptions covered_same_witness.
Print Assumptions covered_refutation_coherent.
Print Assumptions suites_agree.
Print Assumptions more_laws.
Print Assumptions constant_case.
```
