(* The value substitution and its operational theorem are unchanged.
   Lift the shape-level hypothesis to an exact choice of each source atom. *)
Require Import Core StreamInclusion ValueSubstitution Classes ClassTyping ClassPrincipal.
From Coq Require Import List.
Import ListNotations.

Definition slotAtom (G : list atom) s :=
  match s with Local i => nth_error G i | Constant v => Some (classify v) end.
Definition mapsSlots (G H : list atom) (s : slotMap) :=
  forall i a, nth_error G i = Some a -> slotAtom H (s i) = Some a.
Lemma under_maps G H s y : mapsSlots G H s -> mapsSlots (y::G) (y::H) (under s).
Proof.
  intros M [|i] a E; simpl in *; auto. specialize (M i a E). now destruct (s i).
Qed.
Lemma assigned_slot G D s t : assigns G D -> slotType G s = Some t ->
  exists a, slotAtom D s = Some a /\ matches t a.
Proof.
  intros A. destruct s as [i|v]; simpl.
  - revert i. induction A; intros [|i]; simpl; try discriminate.
    + intros E; inversion E; subst. eauto.
    + apply IHA.
  - intro E. inversion E; subst. exists (classify v). split; auto.
    apply classify_spec. destruct v; exact I.
Qed.
Lemma choose_atoms G H s D : typedSlots G H s -> assigns H D ->
  exists A, assigns G A /\ mapsSlots A D s.
Proof.
  intros S V. revert s S. induction G as [|t G IH]; intros s S.
  - exists []. split; [constructor|intros [|i] a E;discriminate].
  - destruct (S 0 t eq_refl) as [u [T N]].
    destruct (assigned_slot _ _ _ _ V T) as [a [A X]].
    destruct (IH (fun i => s (Datatypes.S i))) as [B [Y M]].
    { intros i v E. exact (S (Datatypes.S i) v E). }
    exists (a::B). split.
    + constructor; [exact (narrower_trans _ _ _ X N)|exact Y].
    + intros [|i] b E; simpl in E; [now inversion E;subst|exact (M i b E)].
Qed.

Theorem substitute_rows q G x e k p (D : Derive q G x e k p) :
  forall H s, mapsSlots G H s -> Derive q H x (substValues s e) k p.
Proof.
  induction D; intros F m M; cbn [substValues]; try solve [constructor; auto].
  - eapply DSub; eauto.
  - eapply DThen; eauto.
  - specialize (M _ _ H). destruct (m i); simpl in M.
    + now apply DVar.
    + inversion M; subst. apply DLit.
  - specialize (M _ _ H). destruct (m i); simpl in M.
    + eapply DAdd; eauto.
    + inversion M; subst. apply principal. cbn [operand]; rewrite infer_let; cbn [infer].
      rewrite entry, all_entry, entry. simpl. destruct x, (classify v);
        try discriminate; apply precise_refl.
  - eapply DLet; [apply IHD; exact M|]. intros. apply H0, under_maps; exact M.
  - apply DCons. intros h y N T. apply (H0 h y N T), under_maps; exact M.
  - specialize (M _ _ H). destruct (m i); simpl in M.
    + eapply DPrepend; eauto.
    + inversion M; subst. apply principal. cbn [operand]; rewrite infer_let; cbn [infer].
      rewrite entry, all_entry, entry. simpl. destruct x, (classify v);
        try discriminate; apply precise_refl.
Qed.

Theorem substitution q G x e claim H s y :
  Typed q G x e claim -> typedSlots G H s -> narrower y x ->
  Typed q H y (substValues s e) claim.
Proof.
  intros T S N D a V A. destruct (choose_atoms _ _ _ _ S V) as [F [U M]].
  exact (substitute_rows _ _ _ _ _ _ (T F a U (narrower_trans _ _ _ A N)) D s M).
Qed.
Corollary substitute_value q G t x e claim v :
  Typed q (t::G) x e claim -> has t v -> Typed q G x (substValues (replace v) e) claim.
Proof. intros D V. eapply substitution; eauto using replace_typed, narrower_refl. Qed.
Corollary weakening q G t x e claim :
  Typed q G x e claim -> Typed q (t::G) x (substValues shift e) claim.
Proof. intros D. eapply substitution; eauto using shift_typed, narrower_refl. Qed.
Corollary narrow_input q G x y e claim : narrower y x ->
  Typed q G x e claim -> Typed q G y e claim.
Proof. intros N T D a V A. exact (T D a V (narrower_trans _ _ _ A N)). Qed.

(* Including missing entries gives equality, needed for literal binding. *)
Definition sameSlots G H (s : slotMap) := forall i, slotAtom H (s i) = nth_error G i.
Lemma same_under G H s y : sameSlots G H s -> sameSlots (y::G) (y::H) (under s).
Proof. intros E [|i]; [reflexivity|]. simpl. rewrite <- E. now destruct (s i). Qed.
Lemma same_slots_infer q e : forall G H s k, sameSlots G H s ->
  infer q (substValues s e) H k = infer q e G k.
Proof.
  induction e; intros G H s k E; cbn [substValues];rewrite ?infer_let; cbn [infer]; try reflexivity;
    try solve [now rewrite (IHe G _ _ _ E)];
    try solve [rewrite (IHe1 G _ _ _ E), (IHe2 G _ _ _ E); reflexivity].
  - rewrite <- E. now destruct (s index).
  - rewrite <- E. destruct (s index) as [j|v]; [reflexivity|].
    cbn [operand]; rewrite infer_let; cbn [infer]. apply table_ext. intro x. rewrite entry, all_entry, entry. reflexivity.
  - apply table_ext. intro x. rewrite !entry, (IHe1 G _ _ _ E).
    f_equal. f_equal. apply table_ext. intro a. rewrite !entry.
    now rewrite (IHe2 (a::G) _ _ _ (same_under _ _ _ a E)).
  - rewrite (IHe1 G _ _ _ E), (IHe2 _ _ _ _ (same_under _ _ _ Zero E)),
      (IHe2 _ _ _ _ (same_under _ _ _ Pos E)). reflexivity.
  - rewrite <- E. destruct (s index) as [j|v]; [reflexivity|].
    cbn [operand]; rewrite infer_let; cbn [infer]. apply table_ext. intro x. rewrite entry, all_entry, entry. reflexivity.
Qed.
Print Assumptions substitution.
Print Assumptions substitute_value.
Print Assumptions weakening.
Print Assumptions narrow_input.
Print Assumptions same_slots_infer.
