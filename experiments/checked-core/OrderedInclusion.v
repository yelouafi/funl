(* No loss of earlier typings. Compare a prefix observation with a
   full traversal on the same circuit, then lift through derivations. *)
Require Import Erasure Sizes StreamBounds StreamInclusion OrderedAnswers.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

(* A zero maximum is always compiled to Stop before entering a circuit. *)
Fixpoint normalized c : Prop :=
  match c with
  | Scale n a => hi n <> Some 0 /\ normalized a
  | Both a b | Branch a b => normalized a /\ normalized b
  | _ => True
  end.
Lemma feed_normal p : canonical p -> normalized (feedCircuit p).
Proof. destruct p as [| |[x|[| |]] b]; cbn; tauto. Qed.
Lemma wire_normal c f : normalized c -> (forall x, normalized (f x)) ->
  normalized (wire c f).
Proof. induction c; cbn [wire normalized]; intuition. Qed.
Lemma ordered_normal q e : forall G x, normalized (ordered q e G x).
Proof.
  induction e; intros G x; cbn [ordered compile]; try exact I;
    try solve [destruct x; exact I];
    try solve [destruct (nth_error G index) as [[| | |]|]; destruct x; exact I].
  - destruct x; cbn [normalized]; intuition discriminate.
  - split; auto.
  - apply wire_normal; auto.
  - apply feed_normal. destruct (scan _ _) as [| |c []]; cbn; intuition discriminate.
  - apply feed_normal, canonical_gather.
  - apply feed_normal, canonical_ensure.
  - destruct x; cbn [normalized]; auto.
  - destruct x; try exact I; apply feed_normal, canonical_reply.
  - apply wire_normal; auto.
  - destruct x; unfold tupleBranch; cbn [normalized]; auto.
Qed.
Lemma normalized_canonical c : normalized c -> canonical (evalCircuit c emit).
Proof.
  induction c; cbn [normalized evalCircuit]; intuition
    (auto using canonical_emit, canonical_either, canonical_together, canonical_scale).
Qed.

(* The first answer, when known, has a subclass of the old result.
   A positive old lower bound excludes a normal miss. *)
Definition tracks h p : Prop :=
  match p with
  | Unproved => True
  | Silent => h = Miss
  | Stream d b =>
    match h with
    | Hit c s => below c d /\ (0 < lo b -> s = true)
    | _ => False
    end
  end.
Lemma track_branch a b p r : tracks a p -> tracks b r ->
    tracks (possibilities a b) (either p r).
Proof.
  destruct p as [| |c u],r as [| |d v]; cbn [either tracks]; intros A B;
    try exact I; subst; try reflexivity.
  all: try destruct a as [| |x s]; try destruct b as [| |y t];
    cbn [possibilities tracks]; try contradiction;
    unfold hull, zero; cbn [lo]; intuition (try lia).
  - apply merge_below; eauto using below_trans, merge_left, merge_right.
  - apply andb_true_iff. split; auto; enough (0 < lo u /\ 0 < lo v) by tauto; lia.
Qed.
Lemma track_both a b p r : tracks a p -> tracks b r ->
    tracks (priority a b) (together p r).
Proof.
  destruct p as [| |c u],r as [| |d v]; cbn [together tracks]; intros A B;
    try exact I; subst; try exact B; try reflexivity.
  - rewrite priority_right. exact A.
  - destruct a as [| |x []],b as [| |y t]; try contradiction;
      cbn [priority tracks]; unfold plus; cbn [lo].
    + destruct A as [L _]. split; [eauto using below_trans, merge_left|auto].
    + destruct A as [L F], B as [R G]. split.
      * apply merge_below; eauto using below_trans, merge_left, merge_right.
      * intro H. apply G. enough (lo u = 0) by lia.
        destruct (lo u); [reflexivity|discriminate (F (Nat.lt_0_succ _))].
Qed.
Lemma track_scale b a p : tracks a p -> tracks (repeatFront b a) (scale b p).
Proof.
  destruct p as [| |c u]; cbn [scale tracks]; intro A; try exact I.
  - now subst.
  - destruct a; try contradiction. destruct A. split; auto.
    unfold times. cbn [lo]. intro B. apply andb_true_iff. rewrite Nat.leb_le. split; [nia|apply H0; nia].
Qed.
Lemma scan_tracks c : tracks (scan c firstRow) (evalCircuit c emit).
Proof.
  induction c; cbn [evalCircuit scan]; auto using track_both, track_branch, track_scale.
  - unfold emit. rewrite entry. split; auto using below_refl.
  - reflexivity.
  - exact I.
Qed.
Lemma first_improves c : normalized c ->
    precise (frontEffect (scan c firstRow)) (once (evalCircuit c emit)).
Proof.
  intro N. pose proof (normalized_canonical c N) as C. pose proof (scan_tracks c) as T.
  destruct (evalCircuit c emit) as [| |d [[|l] [[|h]|]]];
    cbn [tracks canonical] in *; try exact I; try contradiction.
  { rewrite T. exact I. }
  all: destruct (scan c firstRow) as [| |a []]; try contradiction.
  all: split; [exact (proj1 T)|try reflexivity]; destruct T as [_ H]; specialize (H ltac:(cbn;lia)); discriminate.
Qed.

Theorem ordered_refines q G x e k p (D : Derive q G x e k p) :
  forall h, better h k -> precise (evalCircuit (ordered q e G x) h) p.
Proof.
  induction D; intros f K; cbn [ordered compile evalCircuit].
  - exact I.
  - eapply precise_trans; eauto.
  - apply K.
  - apply K.
  - exact I.
  - destruct x; try discriminate; apply K.
  - destruct x; try discriminate; exact I.
  - destruct x; try discriminate; apply K.
  - exact I.
  - apply more_scale; [apply subcount_refl|apply (more_over (Group Number) (Group Number) f k);
      auto using below_refl].
  - apply more_together; auto.
  - unfold seqRows. rewrite wire_correct. apply IHD. intro y. rewrite read_row. auto.
  - unfold firstCircuit. rewrite feed_correct. apply more_feed; auto.
    eapply precise_trans; [apply first_improves, ordered_normal|].
    apply more_once. apply IHD, better_refl.
  - unfold collectRows. rewrite feed_correct, read_row. apply more_feed; auto.
    apply more_gather. apply IHD, better_refl.
  - unfold collectRows. rewrite feed_correct, read_row. apply more_feed; auto.
    apply more_ensure. apply IHD, better_refl.
  - auto.
  - apply either_sup; apply H0; [reflexivity|exact K|reflexivity|exact K].
  - destruct x; try discriminate; unfold numOnly; rewrite feed_correct;
      apply more_feed; auto using precise_refl.
  - rewrite H. apply K.
  - rewrite H. destruct x,y; try discriminate; apply K.
  - unfold bindRows. rewrite wire_correct. apply IHD. intro y. rewrite read_row. auto.
  - auto.
  - unfold tupleBranch. cbn [evalCircuit]. repeat apply either_sup; apply H0; auto; reflexivity.
  - rewrite H. destruct x,y; try discriminate; apply K.
Qed.
Theorem ordered_retains q G x e r : Typed q G x e r -> OrderedTyped q G x e r.
Proof.
  intros T D a V W. exact (ordered_refines _ _ _ _ _ _ (T D a V W) _ (better_refl _)).
Qed.
Corollary ordered_retains_annotations q G x e r :
    checkAnnotation q G x e r = true -> orderedAnnotation q G x e r = true.
Proof. rewrite annotation_exact, ordered_annotation. intuition auto using ordered_retains. Qed.
Print Assumptions first_improves.
Print Assumptions ordered_refines.
Print Assumptions ordered_retains.
Print Assumptions ordered_retains_annotations.
