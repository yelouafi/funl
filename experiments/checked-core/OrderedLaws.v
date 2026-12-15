(* Recheck all 23 rewrites at both observations. Full-effect equality
   alone cannot justify a rewrite under One. *)
Require Import ContractLaws PathLaws ClassEquations OrderedAnswers.
From Coq Require Import List Bool.
Import ListNotations.

Definition sameOrdered q a b :=
  forall G x, alike (ordered q a G x) (ordered q b G x).
Lemma sameOrdered_refl q a : sameOrdered q a a.
Proof. intros G x. apply alike_refl. Qed.
Lemma sameOrdered_sym q a b : sameOrdered q a b -> sameOrdered q b a.
Proof. intros H G x. apply alike_sym, H. Qed.
Lemma sameOrdered_trans q a b c :
  sameOrdered q a b -> sameOrdered q b c -> sameOrdered q a c.
Proof. intros A B G x. eapply alike_trans; [apply A|apply B]. Qed.

Lemma ordered_context q a b C : context C -> sameOrdered q a b ->
  sameOrdered q (C a) (C b).
Proof.
  intros X H. induction X; intros G x; cbn [ordered seqRows bindRows tupleBranch];
    try apply alike_refl; try apply H.
  - apply alike_both; auto.
  - apply alike_wire; auto.
  - apply alike_wire; auto.
  - destruct x; auto using alike_refl, alike_branch.
  - destruct x; unfold tupleBranch; auto using alike_refl, alike_branch.
  - unfold firstCircuit. rewrite (proj2 (IHX G x)). apply alike_refl.
  - unfold collectRows. rewrite !read_row, (proj1 (IHX G x)). apply alike_refl.
  - unfold collectRows. rewrite !read_row, (proj1 (IHX G x)). apply alike_refl.
Qed.

Lemma wire_id c : wire c Read = c.
Proof. induction c; cbn [wire]; congruence. Qed.
Lemma wire_assoc c f g :
  wire (wire c f) g = wire c (fun x => wire (f x) g).
Proof. induction c; cbn [wire]; congruence. Qed.
Lemma alike_single a : alike (Scale single a) a.
Proof. split; intro k; [apply scale_single|apply repeat_one]. Qed.

Lemma ordered_structural q a b : law a b -> sameOrdered q a b.
Proof.
  intro E. destruct E; intros G x;
    cbn [ordered compile seqRows bindRows wire nth_error]; try apply alike_refl.
  all: unfold seqRows, bindRows.
  - rewrite wire_id. apply alike_refl.
  - split; intro k; cbn [evalCircuit scan]; [destruct (evalCircuit _ _); reflexivity|apply priority_right].
  - split; intro k; cbn [evalCircuit scan]; [destruct (evalCircuit _ _); reflexivity|reflexivity].
  - rewrite wire_id. apply alike_refl.
  - split; intro k; [apply together_assoc|apply priority_assoc].
  - rewrite wire_assoc. apply alike_refl.
  - unfold firstCircuit. rewrite first_again. apply alike_refl.
  - unfold firstCircuit. cbn [scan]. rewrite priority_same. apply alike_refl.
  - unfold collectRows. rewrite !read_row, feed_correct, feed_emit, ensure_twice. apply alike_refl.
  - unfold firstCircuit, collectRows. rewrite first_assert. apply alike_refl.
Qed.
Lemma ordered_equation q a b : equation a b -> sameOrdered q a b.
Proof.
  intro E. destruct E; [now apply ordered_structural| | |]; intros G x;
    cbn [ordered compile bindRows wire]; try apply alike_refl.
  rewrite (ordered_slots q a (classify v::G) G (replace v)) by (intros [|i]; reflexivity).
  apply alike_refl.
Qed.
Lemma ordered_extra q a b : extra a b -> sameOrdered q a b.
Proof.
  intro E. destruct E; intros G x; cbn [ordered compile seqRows wire];
    try apply alike_refl; try apply alike_single.
  - unfold collectRows. rewrite read_row. cbn [evalCircuit]. unfold emit. rewrite entry.
    apply alike_single.
  - destruct x; apply alike_refl.
  - destruct x; apply alike_refl.
  - destruct x; apply alike_refl.
Qed.

Theorem ordered_laws q a b : rewrite23 a b -> sameOrdered q a b.
Proof.
  intro E. induction E.
  - induction H; eauto using sameOrdered_refl, ordered_equation, sameOrdered_sym,
      sameOrdered_trans, ordered_context.
  - now apply ordered_extra.
  - now apply sameOrdered_sym.
  - eapply sameOrdered_trans; eauto.
  - now apply ordered_context.
Qed.
Lemma ordered_summary_equal q a b : sameOrdered q a b ->
    forall G x, orderedSummary q G x a = orderedSummary q G x b.
Proof.
  intros E G x. apply overLocals_ext. intro D. f_equal. apply table_ext. intro y.
  rewrite !read_row. apply E.
Qed.
Corollary ordered_interchange q a b : sameOrdered q a b ->
  forall C, context C -> forall G x r,
    (OrderedTyped q G x (C a) r <-> OrderedTyped q G x (C b) r) /\
    orderedAnnotation q G x (C a) r = orderedAnnotation q G x (C b) r.
Proof.
  intros E C X G x r. rewrite <- !ordered_decides.
  unfold orderedAnnotation, orderedCheck.
  now rewrite (ordered_summary_equal _ _ _ (ordered_context q _ _ C X E)).
Qed.
Theorem ordered_coherence a b : rewrite23 a b ->
  runsSame a b /\
  (forall fixed depth v, runIn fixed depth a v = runIn fixed depth b v) /\
  (forall q, sameOrdered q a b) /\
  (forall q G x r, OrderedTyped q G x a r <-> OrderedTyped q G x b r) /\
  (forall q G x r, orderedAnnotation q G x a r = orderedAnnotation q G x b r).
Proof.
  intro E. split; [exact (proj1 (observation23 _ _ E))|].
  split; [exact (proj1 (coherence23 _ _ E))|].
  split; [intro q; now apply ordered_laws|].
  split; intros q G x r; apply (ordered_interchange _ _ _ (ordered_laws q _ _ E) _ here G x r).
Qed.
Print Assumptions ordered_laws.
Print Assumptions ordered_coherence.
