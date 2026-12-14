(* A proof of no lost typings, beyond the finite samples of Review 16.
   This compares the two declarative disciplines, not checkContract. *)
Require Import Core Erasure Safety ContractCheck StreamBounds StreamInclusion Discipline Principal
  Classes ClassTyping ClassOrder ClassSound ClassPrincipal ClassComposition.
From Coq Require Import List Bool Arith.
Import ListNotations.

Definition liftEffect p :=
  match p with
  | StreamBounds.Unproved => Unproved
  | StreamBounds.Silent => Silent
  | StreamBounds.Stream t b => Stream (Group t) b
  end.
Definition refines (k : table) (h : consumer) :=
  forall a t, matches t a -> precise (k a) (liftEffect (h t)).
Lemma lift_order p r : Discipline.precise p r -> precise (liftEffect p) (liftEffect r).
Proof.
  destruct r as [| |t b]; simpl; auto; [now intros ->|].
  destruct p; simpl; try discriminate; auto. unfold fits. rewrite andb_true_iff, below_group. now simpl.
Qed.
Lemma refines_emit : refines emit StreamBounds.emit.
Proof.
  intros a t A. unfold emit. rewrite entry. split; [apply below_group;exact A|apply subcount_refl].
Qed.
Lemma lift_scale b p : liftEffect (StreamBounds.scale b p) = scale b (liftEffect p).
Proof. destruct p; reflexivity. Qed.
Lemma lift_feed p r k h : precise p (liftEffect r) -> refines k h ->
  precise (feed p k) (liftEffect (StreamBounds.feed r h)).
Proof.
  intros P K. eapply precise_trans; [apply more_feed; [exact P|apply better_refl]|].
  destruct r as [| |t b]; try apply precise_refl. cbn [liftEffect feed StreamBounds.feed].
  rewrite lift_scale. apply more_scale; [apply subcount_refl|]. apply over_iff. intros; apply K; auto.
Qed.
Lemma lift_gather p :
  precise (gather (liftEffect p)) (liftEffect (StreamBounds.gather p)).
Proof.
  destruct p as [| |[| |] b]; try exact I;
    try (destruct (1 <=? lo b) eqn:E; cbn [gather liftEffect coarse]; rewrite E);
    split; try apply below_group; reflexivity.
Qed.
Lemma lift_ensure p : ensure (liftEffect p) = liftEffect (ensureOne p).
Proof. destruct p; simpl; auto. destruct (subcount b single); reflexivity. Qed.
Lemma lift_once p : once (liftEffect p) = liftEffect (StreamBounds.once p).
Proof. destruct p; reflexivity. Qed.
Lemma lift_choice p r :
  liftEffect (StreamBounds.together p r) = together (liftEffect p) (liftEffect r).
Proof. destruct p,r; reflexivity. Qed.
Lemma lift_case p r :
  liftEffect (StreamBounds.either p r) = either (liftEffect p) (liftEffect r).
Proof. destruct p,r; reflexivity. Qed.
Lemma lift_reply q : valid q = true -> precise (reply q) (claimOf q).
Proof.
  destruct q as [t [l [[|n]|]]]; try solve [intros; apply precise_refl].
  destruct l; [reflexivity|discriminate].
Qed.
Lemma matched_local G D : assigns G D -> forall i t, nth_error G i = Some t ->
  exists y, nth_error D i = Some y /\ matches t y.
Proof.
  induction 1; intros [|i] t E; simpl in *; try discriminate; [inversion E;subst;eauto|auto].
Qed.

Lemma silent_scale b p : subcount zero b = true -> precise Silent (scale b p).
Proof.
  intro H. destruct p as [| |c a]; try exact I.
  change (subcount zero (times b a) = true).
  rewrite <- (zero_times a). apply times_sub; auto using subcount_refl.
Qed.

Theorem lift_derivation q G x e h p (T : Discipline.Derive q G x e h p) :
  valid q = true -> forall D a k, assigns G D -> matches x a -> refines k h ->
  Derive q D a e k (liftEffect p).
Proof.
  intro V. induction T; intros F w f A W K.
  - constructor.
  - eapply DSub; [apply IHT; eauto|now apply lift_order].
  - eapply DSub; [apply DInput|now apply K].
  - eapply DSub; [apply DLit|apply K; destruct v as [[|n]|[|n ns]]; reflexivity].
  - constructor.
  - eapply DSub; [apply DKeep; exact W|now apply K].
  - apply DDrop; auto.
  - rewrite lift_scale. destruct w.
    + eapply DSub; [apply DKeep;reflexivity|]. rewrite <- (scale_single (f Zero)).
      apply more_scale; [reflexivity|apply K;reflexivity].
    + eapply DSub; [apply DKeep;reflexivity|]. rewrite <- (scale_single (f Pos)).
      apply more_scale; [reflexivity|apply K;reflexivity].
    + eapply DSub; [apply DDrop;reflexivity|]. apply silent_scale; reflexivity.
    + eapply DSub; [apply DDrop;reflexivity|]. apply silent_scale; reflexivity.
  - eapply DSub; [apply DInc;exact W|apply K;reflexivity].
  - rewrite lift_scale. destruct w; try discriminate.
    + eapply DSub; [apply DEmpty|]. apply silent_scale; reflexivity.
    + eapply DSub; [apply DEach|]. apply more_scale; [reflexivity|]. apply over_iff. intros; apply K; auto.
  - rewrite lift_choice. apply DOr; auto.
  - eapply DThen with (h := infer q b F f).
    + apply IHT; auto. intros y t Y. apply principal. auto.
    + intro. apply synthesis.
  - eapply DSub; [apply DOne, IHT; auto using refines_emit|].
    apply lift_feed; auto. rewrite lift_once. apply precise_refl.
  - eapply DSub; [apply DAll, IHT; auto using refines_emit|].
    apply lift_feed; auto using lift_gather.
  - eapply DSub; [apply DAssert, IHT; auto using refines_emit|].
    apply lift_feed; auto. rewrite lift_ensure. apply precise_refl.
  - rewrite lift_case. destruct w; try discriminate.
    + apply DZero. eapply DSub; [apply IHT1; auto|apply either_bounds].
    + apply DPos. intros. eapply DSub; [apply IHT2; eauto|apply either_bounds].
  - eapply DSub; [apply DSelf;exact W|].
    exact (lift_feed _ (StreamBounds.Stream (fst q) (snd q)) _ _ (lift_reply q V) K).
  - destruct (matched_local _ _ A _ _ H) as [y0 [E Y]].
    eapply DSub; [apply DVar;exact E|now apply K].
  - destruct (matched_local _ _ A _ _ H) as [y [E Y]].
    eapply DSub; [eapply DAdd; eauto|apply K;destruct w,y;reflexivity].
  - eapply DLet with (h := tabulate (fun y => infer q b (y::F) f w)).
    + apply IHT; auto. intros y t Y. rewrite entry. apply principal. apply H0; auto. now constructor.
    + intro y. rewrite entry. apply synthesis.
  - rewrite lift_case. destruct w; try discriminate.
    + apply DNil. eapply DSub; [apply IHT1; auto|apply either_bounds].
    + apply DCons. intros y z Y Z. eapply DSub; [apply IHT2; auto; now constructor|apply either_bounds].
  - destruct (matched_local _ _ A _ _ H) as [y [E Y]].
    eapply DSub; [eapply DPrepend; eauto|apply K;reflexivity].
Qed.
Theorem retains_typings q G x e claim :
  valid q = true -> Discipline.Typed q G x e claim -> Typed q G x e claim.
Proof.
  intros V T D a A X. exact (lift_derivation _ _ _ _ _ _ T V D a emit A X refines_emit).
Qed.
Corollary retains_annotations q G x e claim :
  Principal.checkAnnotation q G x e claim = true -> checkAnnotation q G x e claim = true.
Proof.
  rewrite Principal.annotation_exact, annotation_exact. intuition eauto using retains_typings.
Qed.
Print Assumptions retains_typings.
Print Assumptions retains_annotations.

(* Some new approvals are unknown to the frozen checker, but its concrete
   counterexamples always exclude a derivation at the same interface. *)
Theorem frozen_compatible q e : Typed q [] Number e q -> checkContract q e <> Some false.
Proof.
  intros T R. apply (counter_fails _ _ (check_counter q (examplesFor q) e R)).
  intros call L v V. exact (typing_sound _ _ _ _ _ T call L [] v (Forall2_nil _) V).
Qed.
Print Assumptions frozen_compatible.
