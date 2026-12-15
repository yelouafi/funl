(* Direct meaning of an internal judgment at any consumer. No guarantee
   on a component marked unknown. The other can still be informative. *)
Require Import Safety FilterCoherence.
Require Export SetSound.
From Coq Require Import List Lia.

Definition within p t :=
  match p with
  | Unknown => True
  | Quiet => t = Done \/ t = Cut
  | Out s n => good Any n t /\ answers (fun v => contains s (classify v) = true) t
  end.
Lemma tags_preserve n t x : good Any n t -> good Any n (bind t (tagResult x)).
Proof.
  assert (H : safe Any t -> safe Any (bind t (tagResult x))) by (induction t; simpl; intuition).
  assert (C : complete (bind t (tagResult x)) -> complete t) by (clear H; induction t; simpl; auto).
  assert (E : size (bind t (tagResult x)) = size t) by (clear H C; induction t; simpl; congruence).
  unfold good,counted. rewrite E. intuition.
Qed.
Lemma within_iff p t : within p t <-> supports p t.
Proof.
  destruct p as [| |s n].
  - split; [intro; split; [exact I|intro; exact I]|intro; exact I].
  - split; [intros [->| ->]; split; try intro; solve [left;reflexivity|right;reflexivity]|intros [A _];exact A].
  - split.
    + intros [G A]. split.
      * split; [exact G|]. eapply lift_answers; [|exact A]. intros v V.
        pose proof (proj1 (project_below Exact s _) (below_refl _) _ V) as H.
        apply H. reflexivity.
      * intro x. split; [apply tags_preserve,G|]. clear G.
        induction t; try exact I. destruct A as [V T]. split; [|apply IHt,T].
        pose proof (proj1 (project_below (mark x) s _) (below_refl _) _ V) as H.
        apply H. rewrite tag_class. reflexivity.
    + intros [[G _] H]. split; [exact G|apply marked_answers; intro x; exact (proj2 (H x))].
Qed.

Lemma know_back h t : describes (frontEffect h) (first t) -> knows h t.
Proof.
  destruct h as [| |s []], t; cbn [frontEffect first knows describes good counted];
    unfold good,counted in *; simpl; intuition (try discriminate; try lia).
Qed.
Lemma tag_first t x : bind (first t) (tagResult x) = first (bind t (tagResult x)).
Proof. destruct t; reflexivity. Qed.
Definition validViews (p : views) t :=
  within (fst p) t /\ within (firstOut (snd p)) (first t).
Lemma views_bind c t k f :
    models c t -> (forall v, validViews (k (classify v)) (f v)) ->
    validViews (see c k) (bind t f).
Proof.
  intros [M F] V. unfold validViews in *. setoid_rewrite within_iff in V.
  split; apply within_iff; split.
  - rewrite see_whole. apply M. intro v. unfold asTable. rewrite entry. exact (proj1 (proj1 (V v))).
  - intro x. rewrite see_whole,bind_group. apply M. intro v. unfold asTable.
    rewrite entry. exact (proj2 (proj1 (V v)) x).
  - rewrite first_project,see_first. apply know_first,F. intro v. apply know_back.
    unfold asDemand. rewrite <- first_project. exact (proj1 (proj2 (V v))).
  - intro x. rewrite first_project,see_first,tag_first,bind_group. apply know_first,F.
    intro v. apply know_back. unfold asDemand. rewrite <- first_project,<- tag_first.
    exact (proj2 (proj2 (V v)) x).
Qed.
Theorem set_judgment_sound q env v e k p call f :
    Judge setReading q (map classify env) (classify v) e k p ->
    legalFor q call -> (forall w, validViews (atRow k (classify w)) (f w)) ->
    validViews p (bind (evalIn call env e v) f).
Proof.
  rewrite judge_exact. intros <- L V.
  pose proof (set_analysis q e (map classify env) k (classify v)) as E.
  unfold analyzeSets in E. rewrite E. apply views_bind; auto using set_sound.
Qed.
Print Assumptions within_iff.
Print Assumptions set_judgment_sound.
