Require Import Core Erasure Sizes Symbolic Safety StreamBounds StreamInclusion ContractLaws
  PathLaws Discipline ValueSubstitution EffectOrder Principal Composition DisciplineLaws
  DisciplineChecks Review12Checks Review15Checks.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

(* The evaluator can observe the order of alternatives through One.
   The current stream algebra loses it even under arbitrary consumers. *)
Lemma unordered q a b : sameStream q (Or a b) (Or b a).
Proof.
  intros G x k. cbn [transfer].
  destruct (transfer q a G x k) as [| |t [l [m|]]],
           (transfer q b G x k) as [| |u [n [p|]]]; try reflexivity;
    destruct t,u; unfold together, plus; simpl; rewrite ?(Nat.add_comm l n), ?(Nat.add_comm m p); reflexivity.
Qed.

Lemma order_erased q a b c : context c -> forall G x r,
 Typed q G x (c (Or a b)) r <-> Typed q G x (c (Or b a)) r.
Proof. apply stream_invariance. apply unordered. Qed.

Definition n := Lit (Num 1).
Definition t := Lit (Tup []).
Example clash :
  runsSame (One (Or n t)) n /\ runsSame (One (Or t n)) t /\
  (forall q G x r, Typed q G x (One (Or n t)) r <-> Typed q G x (One (Or t n)) r).
Proof. split; [apply first_literal_runs|]. split; [apply first_literal_runs|].
  intros q G x r. exact (order_erased q n t One (underOne _ here) G x r).
Qed.

(* This difference needs no recursive call and no zero-count signature. *)
Definition gate := LetIn FilterNum Inc.
Definition leftOne := Then (One (Cases s n t)) gate.
Definition rightOne := Then (Cases s (One n) (One t)) gate.
Example one_case_nonzero :
  runsSame leftOne rightOne /\
  forall q, ~ Typed q [] Number leftOne (Number,optional) /\
             Typed q [] Number rightOne (Number,optional).
Proof.
  split; [intros call env [[|i]|xs]; reflexivity|].
  intro q. rewrite <- !decide_typing. split; [discriminate|reflexivity].
Qed.

Example tuple_cases_gap :
  ~ Typed oneNum [] Tuple (Or (TupleCases s five N) (TupleCases s N five)) oneNum /\
    Typed oneNum [] Tuple (TupleCases s (Or five N) (Or N five)) oneNum.
Proof. rewrite <- !decide_typing. split; [discriminate|reflexivity]. Qed.

Print Assumptions order_erased.
Print Assumptions one_case_nonzero.
Print Assumptions tuple_cases_gap.

(* Generalize unfolding_tested from the sample to all well-typed bodies
   with an empty fixed environment. This is one-way typing preservation,
   not an equality of runs at the same unfolding depth. *)
Lemma inferred_let_mono q G x e k : monotone k ->
  monotone (fun y => transfer q e (y::G) x k).
Proof.
  intros M y z N.
  assert (T : typedSlots (z::G) (y::G) Local).
  { intros [|i] u E; simpl in *.
    - inversion E; subst. now exists y.
    - exists u. split; auto using narrower_refl. }
  pose proof (most_precise _ _ _ _ _ _ (synthesis q e (z::G) x k)
    _ _ _ _ T (narrower_refl x) M) as P.
  now rewrite (subst_identity e Local (fun i => eq_refl)) in P.
Qed.
Lemma consumer_change q G x e k h :
  monotone k -> (forall y, precise (h y) (k y)) ->
  precise (transfer q e G x h) (transfer q e G x k).
Proof.
  intros M H.
  assert (A : acceptsMore h k) by
    (intros y z N; eapply precise_trans; [apply H|apply M; auto]).
  pose proof (most_precise _ _ _ _ _ _ (synthesis q e G x k)
    _ _ _ _ (identity_typed G) (narrower_refl x) A) as P.
  now rewrite (subst_identity e Local (fun i => eq_refl)) in P.
Qed.
Theorem inline_precise q body : Typed q [] Number body q ->
  forall e G x k, monotone k ->
  precise (transfer q (unfoldSelf body e) G x k) (transfer q e G x k).
Proof.
  intro D. induction e; intros G x k M; cbn [unfoldSelf transfer]; try apply precise_refl.
  - apply more_together; auto.
  - eapply precise_trans; [apply consumer_change with (k:=fun y => transfer q e2 G y k);
      [apply inferred_monotone|intro]; auto|apply IHe1; now apply inferred_monotone].
  - apply more_feed; auto. apply more_once. apply IHe. exact emit_mono.
  - apply more_feed; auto. apply more_gather. apply IHe. exact emit_mono.
  - apply more_feed; auto. apply more_ensure. apply IHe. exact emit_mono.
  - destruct x; try exact I. apply more_either; auto.
  - destruct x; try exact I.
    assert (T : typedSlots [] G Local) by (intros [|i] u E; discriminate).
    pose proof (postcompose _ _ _ _ _ _ D k M k
      (fun y => eq_ind_r (precise (k y)) (precise_refl (k y)) (scale_single (k y)))) as P.
    pose proof (most_precise _ _ _ _ _ _ P _ _ _ _ T (narrower_refl Number) M) as H.
    now rewrite (subst_identity body Local (fun i => eq_refl)) in H.
  - eapply precise_trans; [apply consumer_change with (k:=fun y => transfer q e2 (y::G) x k);
      [apply inferred_let_mono|intro]; auto|apply IHe1; now apply inferred_let_mono].
  - destruct x; try exact I. apply more_either; auto.
Qed.

Theorem unfolding_preserves q body : Typed q [] Number body q ->
  forall e G x claim, Typed q G x e claim -> Typed q G x (unfoldSelf body e) claim.
Proof.
  intros D e G x r T. unfold Typed in *. apply (principal _ _ _ _ _ _ emit_mono).
  eapply precise_trans; [apply inline_precise; [exact D|exact emit_mono]|].
  now apply (principal _ _ _ _ _ _ emit_mono).
Qed.
Print Assumptions unfolding_preserves.

(* A compositional interface that forgets order cannot both type a
   known first numeric answer and reject a known first tuple as numeric. *)
Theorem order_required (accept : expr -> Prop) :
  (forall a b, accept (One (Or a b)) <-> accept (One (Or b a))) ->
  (forall e, accept e -> good Number single (evalIn stop [] e (Num 0))) ->
  ~ accept (One (Or n t)).
Proof.
  intros C S A. apply (proj1 (C n t)) in A. exact (proj1 (proj1 (S _ A))).
Qed.

(* The case operator likewise forgets which condition produces an answer. *)
Definition atZero := Cases s five N.
Definition atSucc := Cases s N five.
Lemma arm_forgotten q : sameStream q atZero atSucc.
Proof.
  intros G x k. destruct x; cbn [atZero atSucc five N transfer]; try reflexivity.
  destruct (k Number) as [| |u [l [m|]]]; try reflexivity;
    unfold either, hull, zero; simpl; now rewrite ?Nat.min_0_r, ?Nat.max_0_r.
Qed.
Theorem correlation_clash :
  (forall q G x r, Typed q G x (Or atZero atSucc) r <->
                   Typed q G x (Or atZero atZero) r) /\
  evalIn stop [] (Or atZero atSucc) (Num 0) = ret (Num 5) /\
  evalIn stop [] (Or atZero atZero) (Num 0) = items [5;5].
Proof.
  split; [|split; reflexivity].
  intros q G x r. symmetry. exact (stream_invariance q _ _ (fun a => Or atZero a)
     (arm_forgotten q) (underOr _ _ (fixed _) here) G x r).
Qed.

(* Copying a body with a fixed variable under a binder can capture it. *)
Definition captured := Cases oneNum (Var 0) (LetIn (Lit (Tup [])) Self).
Example fixed_capture :
  Typed oneNum [Number] Number captured oneNum /\
  ~ Typed oneNum [Number] Number (unfoldSelf captured captured) oneNum /\
  runIn [Num 9] 2 captured (Num 1) = ret (Num 9) /\
  runIn [Num 9] 2 (unfoldSelf captured captured) (Num 1) = ret (Tup []).
Proof. rewrite <- !decide_typing. repeat split; discriminate. Qed.
Print Assumptions order_required.
Print Assumptions correlation_clash.
Print Assumptions fixed_capture.
