Require Export ModeAgreement.
Import ListNotations.

Lemma transport_bind t k h :
  normal (bind t k) ->
  (forall r, normal (k r) -> k r = h r) ->
  bind t k = bind t h.
Proof.
  intros A K. induction t as [|[r|e] t IH]; [reflexivity| |inversion A; simpl in *; contradiction].
  change (normal (k r ++ bind t k)) in A.
  apply normal_app in A as [L R].
  change (k r ++ bind t k = h r ++ bind t h).
  now rewrite (K r L),(IH R).
Qed.
Lemma transport_run f h g :
  (forall i s, normal (f i s) -> f i s = h i s) ->
  forall s, normal (run f g s) -> run f g s = run h g s.
Proof.
  intros F. induction g; intros s N; cbn [run] in *; try reflexivity.
  - apply normal_app in N as [L R]. now rewrite IHg1,IHg2.
  - rewrite <- (IHg1 s (normal_bind _ _ N)). apply transport_bind; auto.
  - rewrite (IHg _ (normal_bind _ _ N)). reflexivity.
  - unfold invoke in *. destruct (allowed s args); [|reflexivity].
    rewrite (F _ _ (normal_bind _ _ N)). reflexivity.
Qed.
Lemma finish_transparent t : normal (bind t finish) -> bind t finish = t.
Proof.
  intro N. rewrite <- (bind_return t) at 2.
  apply transport_bind; auto. intros r H. unfold finish in *.
  destruct (full r); auto. now apply no_fault in H.
Qed.
Lemma bare_library ds : forall i s, normal (monitored ds i s) ->
  monitored ds i s = program ds i s.
Proof.
  induction ds as [|d ds IH]; intros [|i] s H; unfold program in *; cbn [monitored map bare] in *; try reflexivity; try apply IH; auto.
  unfold execute in *. destruct (lookup (modes d) s); [|now apply no_fault in H].
  rewrite (finish_transparent _ H). apply transport_run; auto. eapply normal_bind,H.
Qed.
Theorem erase_clean ds g s :
  normal (run (monitored ds) g s) ->
  run (monitored ds) g s = run (program ds) g s.
Proof. apply transport_run,bare_library. Qed.
Theorem erase_accepted ds g s l u :
  infer ds g s = Bounds l u ->
  run (monitored ds) g s = run (program ds) g s.
Proof.
  intros E. apply erase_clean. pose proof (monitored_infer_sound ds g s) as H.
  rewrite E in H. eapply clean_normal. exact (proj1 H).
Qed.

Theorem infer_sound ds g s :
  covers (extends s) (infer ds g s) (run (program ds) g s).
Proof.
  pose proof (monitored_infer_sound ds g s) as H.
  destruct (infer ds g s) eqn:E; [|exact I].
  rewrite <- (erase_accepted _ _ _ _ _ E). exact H.
Qed.

Theorem erase_mode d ds s c :
  ok (certify (d::ds)) = true -> lookup (modes d) s = Some c ->
  monitored (d::ds) 0 s = program (d::ds) 0 s.
Proof.
  intros C L. apply bare_library. eapply clean_normal.
  exact (proj1 (monitored_certified_modes d ds C s c L)).
Qed.
Theorem certified_modes d ds : ok (certify (d::ds)) = true ->
  meets d (program (d::ds) 0).
Proof.
  intros C s c L. rewrite <- (erase_mode d ds s c C L).
  apply (monitored_certified_modes d ds C s c L).
Qed.
Theorem mode_agreement d ds s b c c' :
  ok (certify (d::ds)) = true ->
  lookup (modes d) s = Some c -> lookup (modes d) b = Some c' ->
  extends s b ->
  program (d::ds) 0 b = filter (matches b) (program (d::ds) 0 s).
Proof.
  intros C L R E. rewrite <- (erase_mode _ _ _ _ C L), <- (erase_mode _ _ _ _ C R).
  exact (monitored_mode_agreement _ _ _ _ _ _ C L R E).
Qed.

(* Consequence of the two unary promises. Even hidden implementations
   cannot generate the same number twice if every test returns at most one. *)
Corollary no_double d ds a :
  ok (certify (d::ds)) = true ->
  lookup (modes d) [None] = Some (Spec [false] 2 (Some 2)) ->
  lookup (modes d) [Some a] = Some (Spec [true] 0 (Some 1)) ->
  program (d::ds) 0 [None] <> [Give [Some a]; Give [Some a]].
Proof.
  intros C L R D.
  pose proof (mode_agreement d ds _ _ _ _ C L R
    ltac:(constructor; [left; auto|constructor])) as E.
  rewrite D in E. cbn [filter matches overlay compatible] in E. rewrite Nat.eqb_refl in E.
  destruct (certified_modes d ds C _ _ R) as [_ [_ B]]. rewrite E in B.
  simpl in B. lia.
Qed.
Print Assumptions mode_agreement.
Print Assumptions no_double.
Print Assumptions erase_accepted.
Print Assumptions same_bodies.
Print Assumptions infer_sound.
Print Assumptions certified_modes.
