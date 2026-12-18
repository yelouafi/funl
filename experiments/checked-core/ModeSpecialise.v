(* A certified generation can be specialised in the public evaluator.
   The extra inputs need no mode of their own for this semantic lemma.
   Clients still require a declaration to make such a call. *)
Require Export ModeErasure.
Import ListNotations.

Lemma more_outputs s p b ts : overlay s p = Some b -> incl (outputs b ts) (outputs s ts).
Proof.
  intros E t H. apply in_flat_map in H as [[i|v] [I H]]; [|contradiction].
  apply in_flat_map. exists (Slot i). split; auto.
  rewrite (overlay_get s p b (Slot i) E) in H.
  destruct (get s (Slot i)), (get p (Slot i)); simpl in *; tauto.
Qed.
Lemma more_allowed s p b ts : overlay s p = Some b -> allowed s ts = true -> allowed b ts = true.
Proof.
  intro E. unfold allowed.
  assert (V:forallb (validTerm b) ts = forallb (validTerm s) ts).
  { induction ts; simpl; auto. rewrite (valid_overlay s p b a E), IHts; auto. }
  rewrite V. rewrite !andb_true_iff. intros [A B]. split; auto.
  clear V A. induction ts as [|[i|v] ts IH]; auto.
  change (distinct ((if present (get s (Slot i)) then [] else [i]) ++ outputs s ts) = true) in B.
  change (distinct ((if present (get b (Slot i)) then [] else [i]) ++ outputs b ts) = true).
  rewrite (overlay_get s p b (Slot i) E).
  destruct (get s (Slot i)), (get p (Slot i)); cbn [prefer present app distinct] in *; auto.
  - apply IH. apply andb_true_iff in B; tauto.
  - apply andb_true_iff in B as [N B]. apply andb_true_iff; split; auto.
    rewrite negb_true_iff in *. destruct (existsb _ (outputs b ts)) eqn:G; auto.
    apply existsb_exists in G as [t [I H]].
    assert (existsb (Nat.eqb i) (outputs s ts) = true).
    { apply existsb_exists. exists t. split; auto. apply (more_outputs _ _ _ _ E),I. }
    congruence.
Qed.

Definition special (f h:frame -> trace) :=
  forall s p b, overlay s p = Some b -> normal (f s) -> h b = restrict p (f s).
Lemma eq_special x y : special (fun s => equate s x y) (fun s => equate s x y).
Proof.
  intros s p b E N. apply equation; auto.
  unfold equate in *. rewrite (valid_overlay s p b x E), (valid_overlay s p b y E).
  rewrite (overlay_get s p b x E), (overlay_get s p b y E).
  destruct (validTerm s x && validTerm s y); [|exact N].
  destruct (get s x), (get s y), x,y; try exact N; try (apply no_fault in N; contradiction);
    cbn [prefer]; repeat match goal with |- context [get p ?t] => destruct (get p t) end;
    try destruct (_ =? _); repeat constructor.
Qed.

Lemma project t k h p q :
  normal (bind t k) ->
  (forall s b, In (Give s) t -> overlay s p = Some b ->
     normal (k s) -> h b = restrict q (k s)) ->
  (forall s, In (Give s) t -> overlay s p = None -> normal (k s) -> restrict q (k s) = []) ->
  bind (restrict p t) h = restrict q (bind t k).
Proof.
  intros N K D. induction t as [|[s|e] t IH]; [reflexivity| |inversion N; simpl in *; contradiction].
  change (normal (k s ++ bind t k)) in N. apply normal_app in N as [L R].
  change (bind (select p s ++ restrict p t) h = restrict q (k s ++ bind t k)).
  rewrite bind_app, restrict_app.
  rewrite (IH R (fun a b H => K a b (or_intror H)) (fun a H => D a (or_intror H))).
  f_equal. unfold select in *. destruct (overlay s p) as [b|] eqn:E; auto.
  rewrite bind_unit. eapply K; eauto. left; auto.
  symmetry. apply D; auto. left; auto.
Qed.
Lemma invoke_special f h i ts : special (f i) (h i) -> returns f ->
   special (invoke f i ts) (invoke h i ts).
Proof.
  intros A F s p b E. unfold invoke.
  destruct (allowed s ts) eqn:V; [|intro N; apply no_fault in N; contradiction].
  rewrite (more_allowed _ _ _ _ E V). intro N.
  rewrite (A _ _ _ (overlay_load _ _ _ _ E) (normal_bind _ _ N)).
  apply project; auto.
  - intros r u H G _. rewrite restrict_unit. unfold select.
    rewrite (overlay_save ts s p b r E V (F _ _ _ H)),G. reflexivity.
  - intros r H G _. rewrite restrict_unit. unfold select.
    rewrite (overlay_save ts s p b r E V (F _ _ _ H)),G. reflexivity.
Qed.
Lemma run_special f h g : (forall i, special (f i) (h i)) -> returns f ->
  special (run f g) (run h g).
Proof.
  intros A F. induction g; cbn [run]; try apply eq_special; try (apply invoke_special; auto);
    intros s p b E N.
  - rewrite restrict_unit. unfold select. now rewrite E.
  - reflexivity.
  - unfold readSlot in *. rewrite (overlay_get s p b x E).
    destruct (get s x); [|apply no_fault in N; contradiction].
    cbn [prefer present]. rewrite restrict_unit. unfold select. now rewrite E.
  - apply normal_app in N. rewrite restrict_app. f_equal; [apply IHg1|apply IHg2]; tauto.
  - rewrite (IHg1 _ _ _ E (normal_bind _ _ N)). apply project; [exact N| |].
    + intros r u _ G H. apply IHg2; auto.
    + intros r _ G H. apply (drops _ r); auto. apply run_stable,returns_stable,F.
  - assert (G: overlay (None::s) (None::p) = Some (None::b)) by (simpl; rewrite E; reflexivity).
    rewrite (IHg _ _ _ G (normal_bind _ _ N)). apply project; [exact N| |].
    + intros [|x r] u _ D _; [discriminate|].
      apply overlay_cons in D as [w [-> [_ W]]]. rewrite restrict_unit.
      unfold select. cbn [tl]. now rewrite W.
    + intros r H D _. pose proof (run_stable _ (returns_stable f F) g _ _ H) as T.
      destruct r as [|x r]; [inversion T|]. rewrite restrict_unit. unfold select.
      cbn [tl]. destruct x; simpl in D; destruct (overlay r p); try discriminate; reflexivity.
  - apply no_fault in N. contradiction.
Qed.
Theorem erased_special ds : forall i, special (monitored ds i) (program ds i).
Proof.
  induction ds as [|d ds IH]; intros [|i]; try apply IH; intros s p b E N;
    try (apply no_fault in N; contradiction).
  cbn [monitored] in *. unfold execute in *.
  destruct (lookup _ s); [|apply no_fault in N; contradiction].
  rewrite (finish_transparent _ N). apply run_special; auto using monitored_returns.
  eapply normal_bind, N.
Qed.
Lemma without_test ds i d s b c :
  ok (certify ds) = true -> nth_error ds i = Some d ->
  lookup (modes d) s = Some c -> extends s b ->
  program ds i b = filter (matches b) (program ds i s).
Proof.
  revert i. induction ds as [|a ds IH]; intros [|i] C N L E; try discriminate.
  - inversion N; subst.
    destruct (monitored_certified_modes _ _ C s _ L) as [T _].
    rewrite <- (erase_mode _ _ _ _ C L), <- (restrict_full _ _ _ T).
    apply erased_special; auto using overlay_more. eapply clean_normal; eauto.
  - apply IH; auto. apply ok_require in C. apply C.
Qed.
Print Assumptions without_test.
