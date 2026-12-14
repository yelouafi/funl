(* A modular cut rule. Separately checked contracts can be composed
   without inspecting either expression again. The richer rule DThen
   remains available when a single intermediate shape would lose facts. *)
Require Import Core Erasure Sizes BranchCompatibility StreamBounds StreamInclusion
  Discipline ValueSubstitution EffectOrder Principal.
From Coq Require Import List Bool.
Import ListNotations.

Lemma scale_feed a p k : scale a (feed p k) = feed (scale a p) k.
Proof.
  destruct p as [| |t b]; try reflexivity. simpl.
  destruct (k t); simpl; now rewrite ?times_assoc.
Qed.
Lemma scale_single p : scale single p = p.
Proof. destruct p; simpl; now rewrite ?single_times. Qed.
Lemma feed_compose p k h z :
  (forall t, precise (h t) (feed (k t) z)) ->
  precise (feed p h) (feed (feed p k) z).
Proof.
  intro A. destruct p; try apply precise_refl. simpl. rewrite <- scale_feed.
  apply more_scale; auto using subcount_refl.
Qed.

Lemma feed_choice p r z : monotone z ->
  precise (together (feed p z) (feed r z)) (feed (together p r) z).
Proof.
  intro M. destruct p as [| |t b], r as [| |u c]; try apply precise_refl; try exact I.
  - simpl. destruct (scale c (z u)); apply precise_refl.
  - simpl. destruct (scale b (z t)); apply precise_refl.
  - simpl. eapply precise_trans with
      (r := together (scale b (z (join t u))) (scale c (z (join t u)))).
    + apply more_together; apply more_scale; try apply subcount_refl;
        apply M; destruct t,u; reflexivity.
    + destruct (z (join t u)) as [| |v d]; try apply precise_refl.
      cbn [scale together]. rewrite times_sum.
      replace (join v v) with v by (destruct v; reflexivity). apply precise_refl.
Qed.

Lemma either_sup p r s : precise p s -> precise r s -> precise (either p r) s.
Proof. destruct s; simpl; auto using cert_either. now intros -> ->. Qed.
Lemma either_bounds p r : precise p (either p r) /\ precise r (either p r).
Proof.
  destruct p as [| |t b], r as [| |u c]; simpl; auto;
    unfold fits; simpl; rewrite ?hull_left, ?hull_right;
    try destruct t; try destruct u; auto.
Qed.
Lemma feed_case p r z : monotone z ->
  precise (either (feed p z) (feed r z)) (feed (either p r) z).
Proof.
  intro M. destruct (either_bounds p r). apply either_sup; now apply more_feed.
Qed.

Theorem postcompose q G x e k p (D : Derive q G x e k p) :
  forall z, monotone z -> forall h, (forall y, precise (h y) (feed (k y) z)) ->
  Derive q G x e h (feed p z).
Proof.
  induction D; intros z M f F.
  - constructor.
  - eapply DSub; [eapply IHD; eauto|now apply more_feed].
  - eapply DSub; [apply DInput|apply F].
  - eapply DSub; [apply DLit|apply F].
  - apply DFail.
  - eapply DSub; [apply DKeep|apply F].
  - apply DDrop.
  - eapply DSub; [apply DFilter|]. rewrite <- scale_feed.
    apply more_scale; auto using subcount_refl.
  - eapply DSub; [apply DInc|apply F].
  - eapply DSub; [apply DEach|]. rewrite <- scale_feed.
    apply more_scale; auto using subcount_refl.
  - eapply DSub; [apply DOr; [apply IHD1|apply IHD2]; eauto|now apply feed_choice].
  - apply DThen with (h := fun y => feed (h y) z).
    + apply IHD; auto using precise_refl.
    + intro y. apply H0; auto.
  - eapply DSub; [apply DOne; exact D|now apply feed_compose].
  - eapply DSub; [apply DAll; exact D|now apply feed_compose].
  - eapply DSub; [apply DAssert; exact D|now apply feed_compose].
  - eapply DSub; [apply DCases; [apply IHD1|apply IHD2]; eauto|now apply feed_case].
  - eapply DSub; [apply DSelf|]. rewrite <- scale_feed.
    apply more_scale; auto using subcount_refl.
  - eapply DSub; [apply DVar; exact H|apply F].
  - eapply DSub; [apply DAdd; exact H|apply F].
  - apply DLet with (h := fun y => feed (h y) z).
    + apply IHD; auto using precise_refl.
    + intro y. apply H0; auto.
  - eapply DSub; [apply DTupleCases; [apply IHD1|apply IHD2]; eauto|now apply feed_case].
  - eapply DSub; [apply DCons; exact H|apply F].
Qed.

Definition interfaceFor u (r : spec) : consumer :=
  fun y => if subtype y u then Stream (fst r) (snd r) else Unproved.
Lemma interface_mono u r : monotone (interfaceFor u r).
Proof.
  intros x y N. unfold interfaceFor. destruct (subtype y u) eqn:Y; [|exact I].
  rewrite (narrower_trans x y u N Y). apply precise_refl.
Qed.
Lemma use_interface q G x a u b t c :
  Typed q G x a (u,b) ->
  Derive q G x a (interfaceFor u (t,c)) (Stream t (times b c)).
Proof.
  intro D. pose proof (postcompose _ _ _ _ _ _ D _ (interface_mono u (t,c))
    (interfaceFor u (t,c))) as P.
  cbn [fst snd feed] in P.
  assert (A : forall y, precise (interfaceFor u (t,c) y)
                                (scale single (interfaceFor u (t,c) y))).
  { intro y. rewrite scale_single. apply precise_refl. }
  specialize (P A). unfold interfaceFor in P. rewrite (narrower_refl u) in P. exact P.
Qed.

Theorem then_cut q G x a b u d t c :
  Typed q G x a (u,d) -> Typed q G u b (t,c) ->
  Typed q G x (Then a b) (t,times d c).
Proof.
  intros A B. eapply DThen; [exact (use_interface _ _ _ _ _ _ t c A)|].
  intro y. unfold interfaceFor. destruct (subtype y u) eqn:N; [|constructor].
  exact (narrow_input _ _ _ _ _ _ N B).
Qed.

Lemma narrow_binder q G x b r u y :
  narrower y u -> Typed q (u::G) x b r -> Typed q (y::G) x b r.
Proof.
  intros N D.
  assert (S0 : typedSlots (u::G) (y::G) Local).
  { intros [|i] t T; simpl in *.
    - inversion T; subst. now exists y.
    - exists t. split; auto using narrower_refl. }
  pose proof (substitution _ _ _ _ _ _ _ _ _ _ D S0 (narrower_refl x) emit_mono) as R.
  now rewrite (subst_identity b Local (fun i => eq_refl)) in R.
Qed.
Theorem let_cut q G x a b u d t c :
  Typed q G x a (u,d) -> Typed q (u::G) x b (t,c) ->
  Typed q G x (LetIn a b) (t,times d c).
Proof.
  intros A B. eapply DLet; [exact (use_interface _ _ _ _ _ _ t c A)|].
  intro y. unfold interfaceFor. destruct (subtype y u) eqn:N; [|constructor].
  exact (narrow_binder _ _ _ _ _ _ _ N B).
Qed.

(* User-supplied intermediate and per-answer contracts. The two checks
   are independent. A failed split can still have a direct derivation. *)
Definition checkThen q G x a b (mid perAnswer : spec) :=
  checkAnnotation q G x a mid && checkAnnotation q G (fst mid) b perAnswer.
Theorem checked_then q G x a b mid perAnswer :
  checkThen q G x a b mid perAnswer = true ->
  Typed q G x (Then a b) (fst perAnswer, times (snd mid) (snd perAnswer)).
Proof.
  destruct mid, perAnswer. unfold checkThen. rewrite andb_true_iff, !annotation_exact.
  intros [[_ [_ A]] [_ [_ B]]]. eapply then_cut; eauto.
Qed.

Print Assumptions postcompose.
Print Assumptions then_cut.
Print Assumptions let_cut.
Print Assumptions checked_then.
