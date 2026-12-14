(* Modular composition through an ordinary shape/count annotation. *)
Require Import Core Erasure StreamBounds StreamInclusion Classes ClassOrder
  ClassTyping ClassPrincipal.
From Coq Require Import List Bool.
Import ListNotations.

Lemma scale_feed a p k : scale a (feed p k) = feed (scale a p) k.
Proof.
  destruct p as [| |c b]; try reflexivity. cbn [feed scale].
  destruct (over c k); simpl; now rewrite ?times_assoc.
Qed.
Lemma scale_single p : scale single p = p.
Proof. destruct p; simpl; now rewrite ?single_times. Qed.
Lemma feed_compose p (k h z : table) :
  (forall a, precise (h a) (feed (k a) z)) ->
  precise (feed p h) (feed (feed p k) z).
Proof.
  intro F. destruct p as [| |c b]; try apply precise_refl. cbn [feed]. rewrite <- scale_feed.
  apply more_scale; [apply subcount_refl|]. apply over_iff. intros x X.
  eapply precise_trans; [apply F|apply more_feed; auto using over_member, better_refl].
Qed.
Lemma feed_choice p r z :
  precise (together (feed p z) (feed r z)) (feed (together p r) z).
Proof.
  destruct p as [| |c b],r as [| |d a]; try apply precise_refl; try exact I.
  - simpl. destruct (scale a (over d z)); apply precise_refl.
  - simpl. destruct (scale b (over c z)); apply precise_refl.
  - cbn [feed together]. eapply precise_trans with
      (r := together (scale b (over (merge c d) z)) (scale a (over (merge c d) z))).
    + apply more_together; apply more_scale; try apply subcount_refl;
        apply more_over; auto using better_refl, merge_left, merge_right.
    + destruct (over (merge c d) z) as [| |u i]; try apply precise_refl.
      cbn [scale together]. rewrite times_sum.
      replace (merge u u) with u by (destruct u as [[| | |]|[| |]]; reflexivity).
      apply precise_refl.
Qed.

Theorem postcompose q G x e k p (D : Derive q G x e k p) :
  forall (z f : table), (forall y, precise (f y) (feed (k y) z)) ->
  Derive q G x e f (feed p z).
Proof.
  induction D; intros z0 f F.
  - constructor.
  - eapply DSub; [eapply IHD; eauto|apply more_feed; auto using better_refl].
  - eapply DSub; [apply DInput|apply F].
  - eapply DSub; [apply DLit|apply F].
  - apply DFail.
  - eapply DSub; [apply DKeep;exact H|apply F].
  - apply DDrop; auto.
  - eapply DSub; [apply DInc;exact H|apply F].
  - apply DEmpty.
  - eapply DSub; [apply DEach|]. exact (feed_compose (Stream (Group Number) nonempty) k f z0 F).
  - eapply DSub; [apply DOr; [apply IHD1|apply IHD2]; eauto|apply feed_choice].
  - apply DThen with (h := tabulate (fun y => feed (h y) z0)).
    + apply IHD. intro y. rewrite entry. apply precise_refl.
    + intro y. rewrite entry. apply H0; auto.
  - eapply DSub; [apply DOne;exact D|now apply feed_compose].
  - eapply DSub; [apply DAll;exact D|now apply feed_compose].
  - eapply DSub; [apply DAssert;exact D|now apply feed_compose].
  - apply DZero; auto.
  - apply DPos. intros. apply H0; auto.
  - eapply DSub; [apply DSelf;exact H|now apply feed_compose].
  - eapply DSub; [apply DVar;exact H|apply F].
  - eapply DSub; [eapply DAdd; eauto|apply F].
  - apply DLet with (h := tabulate (fun y => feed (h y) z0)).
    + apply IHD. intro y. rewrite entry. apply precise_refl.
    + intro y. rewrite entry. apply H0; auto.
  - apply DNil; auto.
  - apply DCons. intros. apply H0; auto.
  - eapply DSub; [eapply DPrepend; eauto|apply F].
Qed.

Definition interfaceFor u p :=
  tabulate (fun y => if subtype (family y) u then p else Unproved).
Lemma use_interface q G x a u b t c :
  Derive q G x a emit (claimOf (u,b)) ->
  Derive q G x a (interfaceFor u (claimOf (t,c))) (claimOf (t,times b c)).
Proof.
  intro D. set (k := interfaceFor u (claimOf (t,c))).
  assert (A : forall y, precise (k y) (feed (emit y) k)).
  { intro y. unfold emit. rewrite entry. cbn [feed over]. rewrite scale_single. apply precise_refl. }
  eapply DSub; [exact (postcompose _ _ _ _ _ _ D k k A)|].
  change (precise (scale b (over (Group u) k)) (scale b (claimOf (t,c)))).
  apply more_scale; [apply subcount_refl|]. apply over_iff. intros y Y.
  unfold k, interfaceFor. rewrite entry. unfold belongs, matches, narrower in Y.
  rewrite Y. apply precise_refl.
Qed.
Theorem then_cut q G x a b u d t c :
  Typed q G x a (u,d) -> Typed q G u b (t,c) ->
  Typed q G x (Then a b) (t,times d c).
Proof.
  intros A B D y V Y. eapply DThen; [exact (use_interface _ _ _ _ _ _ t c (A D y V Y))|].
  intro z. unfold interfaceFor. rewrite entry. destruct (subtype (family z) u) eqn:E.
  - now apply B.
  - constructor.
Qed.
Theorem let_cut q G x a b u d t c :
  Typed q G x a (u,d) -> Typed q (u::G) x b (t,c) ->
  Typed q G x (LetIn a b) (t,times d c).
Proof.
  intros A B D y V Y. eapply DLet; [exact (use_interface _ _ _ _ _ _ t c (A D y V Y))|].
  intro z. unfold interfaceFor. rewrite entry. destruct (subtype (family z) u) eqn:E.
  - apply B; auto. now constructor.
  - constructor.
Qed.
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
