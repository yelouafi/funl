(* A decision theorem for the declarative rules. No change to the older
   algorithms. Only the stream transformer is used for proof search. *)
Require Import Core Erasure StreamBounds StreamInclusion Discipline
  ValueSubstitution EffectOrder.
From Coq Require Import List Bool.
Import ListNotations.

Section Inference.
Variable q : spec.

(* Every computed summary has a derivation, including the vacuous top. *)
Theorem synthesis e : forall G x k,
  Derive q G x e k (transfer q e G x k).
Proof.
  induction e; intros G x k; cbn [transfer]; try solve [constructor; auto].
  - destruct x; constructor.
  - destruct x; constructor.
  - destruct x; constructor.
  - apply DThen with (h := fun y => transfer q e2 G y k); auto.
  - destruct x; constructor; auto.
  - destruct x; constructor.
  - destruct (nth_error G index) as [y|] eqn:E; [eapply DVar; eauto|constructor].
  - destruct x, (nth_error G index) as [[| |]|] eqn:E; constructor; auto.
  - apply DLet with (h := fun y => transfer q e2 (y::G) x k); auto.
  - destruct x; constructor; auto.
  - destruct x, (nth_error G index) as [[| |]|] eqn:E; constructor; auto.
Qed.

Lemma narrow_number x : narrower x Number -> x = Number.
Proof. destruct x; simpl; auto; discriminate. Qed.
Lemma narrow_tuple x : narrower x Tuple -> x = Tuple.
Proof. destruct x; simpl; auto; discriminate. Qed.

(* Generalizing the induction to simultaneous substitutions is essential.
   The consumer chosen by DThen may be imprecise at every shape. Compare
   its entries with those synthesized on the narrower intermediate inputs. *)
Theorem most_precise G x e k p (D : Derive q G x e k p) :
  forall H s y h, typedSlots G H s -> narrower y x -> acceptsMore h k ->
    precise (transfer q (substValues s e) H y h) p.
Proof.
  induction D; intros dest s i0 h0 S0 X K; cbn [substValues transfer];
    try (apply narrow_number in X; subst i0);
    try (apply narrow_tuple in X; subst i0).
  - exact I.
  - eapply precise_trans; eauto.
  - now apply K.
  - apply K. apply narrower_refl.
  - reflexivity.
  - apply K. apply narrower_refl.
  - reflexivity.
  - destruct i0.
    + apply keep_optional. apply K. apply narrower_refl.
    + apply drop_optional.
    + apply more_scale; [apply K; apply narrower_refl|apply subcount_refl].
  - apply K. apply narrower_refl.
  - apply more_scale; [apply K; apply narrower_refl|apply subcount_refl].
  - apply more_together; auto.
  - apply IHD; auto. intros u v N. auto.
  - apply more_feed; auto. apply more_once. apply IHD; auto. exact emit_mono.
  - apply more_feed; auto. apply more_gather. apply IHD; auto. exact emit_mono.
  - apply more_feed; auto. apply more_ensure. apply IHD; auto. exact emit_mono.
  - apply more_either; auto using narrower_refl.
  - apply more_scale; [apply K; apply narrower_refl|apply subcount_refl].
  - destruct (S0 _ _ H) as [u [U N]]. destruct (s i); simpl in U.
    + cbn [transfer]. rewrite U. now apply K.
    + inversion U; subst. now apply K.
  - destruct (S0 _ _ H) as [u [U N]]. apply narrow_number in N. subst u.
    destruct (s i) as [j|[n|ns]]; simpl in U; try discriminate.
    + cbn [operand transfer]. rewrite U. apply K. apply narrower_refl.
    + apply K. apply narrower_refl.
  - apply IHD; auto. intros u v N. apply H0; auto using under_typed.
  - apply more_either; auto using narrower_refl. apply IHD2; auto using under_typed, narrower_refl.
  - destruct (S0 _ _ H) as [u [U N]]. apply narrow_number in N. subst u.
    destruct (s i) as [j|[n|ns]]; simpl in U; try discriminate.
    + cbn [operand transfer]. rewrite U. apply K. apply narrower_refl.
    + apply K. apply narrower_refl.
Qed.
End Inference.

(* Subsumption and weakening can be used inside a derivation. *)
Theorem principal q G x e k p : monotone k ->
  (Derive q G x e k p <-> precise (transfer q e G x k) p).
Proof.
  intro M. split.
  - intro D. pose proof (most_precise _ _ _ _ _ _ D G Local x k
      (identity_typed G) (narrower_refl x) M) as P.
    now rewrite (subst_identity e Local (fun i => eq_refl)) in P.
  - intro P. eapply DSub; [apply synthesis|exact P].
Qed.

Theorem substitution q G x e k p H s y h :
  Derive q G x e k p -> typedSlots G H s -> narrower y x -> acceptsMore h k ->
  Derive q H y (substValues s e) h p.
Proof.
  intros D V X K. eapply DSub; [apply synthesis|].
  exact (most_precise _ _ _ _ _ _ D _ _ _ _ V X K).
Qed.
Corollary substitute_value q G t x e claim v :
  Typed q (t::G) x e claim -> has t v ->
  Typed q G x (substValues (replace v) e) claim.
Proof.
  intros D V. exact (substitution _ _ _ _ _ _ _ _ _ _ D
    (replace_typed _ _ _ V) (narrower_refl x) emit_mono).
Qed.
Corollary weakening q G t x e claim :
  Typed q G x e claim -> Typed q (t::G) x (substValues shift e) claim.
Proof.
  intro D. exact (substitution _ _ _ _ _ _ _ _ _ _ D
    (shift_typed G t) (narrower_refl x) emit_mono).
Qed.
Corollary narrow_input q G x y e claim : narrower y x ->
  Typed q G x e claim -> Typed q G y e claim.
Proof.
  intros N D. pose proof (substitution _ _ _ _ _ _ _ _ _ _ D
    (identity_typed G) N emit_mono) as R.
  now rewrite (subst_identity e Local (fun i => eq_refl)) in R.
Qed.

Definition checkClaim q G x e (claim : spec) :=
  certifies (transfer q e G x emit) (fst claim) (snd claim).
Theorem decide_typing q G x e claim :
  checkClaim q G x e claim = true <-> Typed q G x e claim.
Proof. symmetry. apply principal. exact emit_mono. Qed.

(* Connect precisely one stage of the frozen checker to these rules. *)
Corollary stream_exact q e : streamProof q e = true <-> Typed q [] Number e q.
Proof. apply decide_typing. Qed.

Print Assumptions synthesis.
Print Assumptions most_precise.
Print Assumptions principal.
Print Assumptions substitution.
Print Assumptions substitute_value.
Print Assumptions weakening.
Print Assumptions narrow_input.
Print Assumptions decide_typing.
Print Assumptions stream_exact.

(* Logical bounds also make sense on partial traces: Cut satisfies even
   an inconsistent interval. Require well-formed intervals at the boundary
   where a user supplies contracts. Legacy tags inside expr remain inert. *)
Definition checkAnnotation q G x e claim :=
  valid q && valid claim && checkClaim q G x e claim.
Theorem annotation_exact q G x e claim :
  checkAnnotation q G x e claim = true <->
  valid q = true /\ valid claim = true /\ Typed q G x e claim.
Proof. unfold checkAnnotation. rewrite !andb_true_iff, decide_typing. tauto. Qed.
Print Assumptions annotation_exact.
