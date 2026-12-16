(* A reading interprets rows as properties of concrete traces. Its laws
   are local to the operations. Neither the solver nor a representation
   of whole programs is needed to justify a derivation. *)
Require Import Safety StreamBounds Review7Checks FilterCoherence.
Require Export OrderedRules.
From Coq Require Import List.
Import ListNotations.
Set Implicit Arguments.

Section Semantics.
Context {A : Type} (R : reading A) (M : A -> trace -> Prop).

Definition acceptsConsumer (k : four A) (f : value -> trace) :=
  forall v, M (atRow k (classify v)) (f v).

Definition handles (op : A -> four A -> A) (transform : trace -> trace) :=
  forall p t k f, M p t -> acceptsConsumer k f ->
    M (op p k) (bind (transform t) f).

(* A bad row provides no guarantee, so its meaning must include every
   trace. In contrast, the empty row can account for silent exhaustion
   or a cut before any answer. The public projection may only weaken
   the guarantee. *)
Record SoundReading : Prop := {
  empty_ok : forall t, t = Done \/ t = Cut -> M (emptyRow R) t;
  bad_ok : forall t, M (badRow R) t;
  identity_ok : acceptsConsumer (identityRows R) ret;
  append_ok : forall p r t u,
    M p t -> M r u -> M (appendRows R p r) (append t u);
  join_ok : forall p r t, M p t \/ M r t -> M (joinRows R p r) t;
  repeat_row_ok : forall (P : value -> Prop) p n t f,
    good Any n t -> answers P t -> (forall v, P v -> M p (f v)) ->
    M (repeatRow R n p) (bind t f);
  take_ok : handles (takeRow R) first;
  gather_row_ok : handles (gatherRow R) collect;
  assert_ok : handles (assertRow R) check;
  public_ok : forall p t, M p t -> describes (public R p) t
}.

Hypothesis laws : SoundReading.

Lemma offer_sound p t k f : describes p t -> acceptsConsumer k f ->
  M (offer R p k) (bind t f).
Proof.
  destruct p as [| |c n]; cbn [offer].
  - intros. apply (bad_ok laws).
  - intros [->| ->] _; apply (empty_ok laws); [now left|now right].
  - intros [G A0] K. eapply (repeat_row_ok laws); [exact G|exact A0|].
    intros v V. specialize (K v). unfold hasClass in V.
    destruct c as [a|[| |]].
    { unfold belongs in V. now rewrite V in K. }
    all: destruct (classify v); try discriminate; eauto using (join_ok laws).
Qed.

Theorem judge_sound q G x e k p (D : Judge R q G x e k p) :
  forall call, legalFor q call -> forall env v f,
    map classify env = G -> classify v = x -> acceptsConsumer k f ->
    M p (bind (evalIn call env e v) f).
Proof.
  pose proof laws as [E B Id App J Rep Take Gather Assert Pub].
  induction D; intros call L env w f V W K; cbn [evalIn]; try rewrite bind_ret; subst.
  - apply K.
  - apply K.
  - apply E. now left.
  - destruct w as [[|n]|[|n ns]]; try (apply E; now left); rewrite bind_ret; apply K.
  - destruct w as [[|n]|[|n ns]]; try apply B; rewrite bind_ret.
    + exact (K (Num 1)).
    + exact (K (Num (S (S n)))).
  - destruct w as [[|n]|[|n ns]]; try apply B; [apply E; now left|].
    apply offer_sound; [apply each_ok|exact K].
  - rewrite bind_choice. apply App; eauto.
  - (* Then supplies the consumer obtained by deriving the second term. *)
    rewrite bind_group. eapply IHD; [exact L|reflexivity|reflexivity|].
    intro v. eapply H0; eauto.
  - apply Take; [|exact K].
    specialize (IHD call L env w ret eq_refl eq_refl Id). now rewrite bind_identity in IHD.
  - apply Gather; [|exact K].
    specialize (IHD call L env w ret eq_refl eq_refl Id). now rewrite bind_identity in IHD.
  - apply Assert; [|exact K].
    specialize (IHD call L env w ret eq_refl eq_refl Id). now rewrite bind_identity in IHD.
  - destruct w as [[|n]|[|n ns]]; try discriminate. eauto.
  - destruct w as [[|[|n]]|[|m ns]]; try discriminate; apply J; [left|right]; eauto.
  - apply B.
  - destruct w as [[|n]|[|a ns]]; try apply B; (apply offer_sound; [apply reply_ok,L; exact I|exact K]).
  - unfold lookup. rewrite nth_error_map. destruct (nth_error env i); [rewrite bind_ret; apply K|apply B].
  - unfold addLocal,addRow. rewrite nth_error_map.
    destruct w as [[|n]|[|a ns]], (nth_error env i) as [[[|m]|[|b ms]]|];
      try apply B; rewrite bind_ret;
      match goal with |- M _ (f ?v) => exact (K v) end.
  - (* LetIn keeps the input and extends the assignment for each answer. *)
    rewrite bind_group. eapply IHD; [exact L|reflexivity|reflexivity|].
    intro v. eapply (H0 (classify v) call L (v::env)); eauto.
  - destruct w as [[|n]|[|n ns]]; try discriminate. eauto.
  - destruct w as [[|n]|[|head ns]]; try discriminate.
    apply J. destruct head; [left|right]; apply J; destruct ns; [left|right|left|right];
      [eapply IHD1|eapply IHD2|eapply IHD3|eapply IHD4]; eauto.
  - apply B.
  - unfold consLocal,consRow. rewrite nth_error_map.
    destruct w as [[|n]|[|a ns]], (nth_error env i) as [[[|m]|[|b ms]]|];
      try apply B; rewrite bind_ret;
      match goal with |- M _ (f ?v) => exact (K v) end.
Qed.

Theorem derivable_sound q G x e r : Derivable R q G x e r ->
  forall call, legalFor q call -> forall env v, Forall2 has G env -> has x v ->
    meets r (evalIn call env e v).
Proof.
  intros D call L env v V W.
  assert (A0 : assigns G (map classify env)).
  { clear D. induction V; simpl; constructor; auto. now apply classify_spec. }
  destruct (D _ _ A0 (proj2 (classify_spec x v) W)) as [p [J H]].
  pose proof (judge_sound J L env v eq_refl eq_refl (identity_ok laws)) as T.
  rewrite bind_identity in T. apply claim_iff.
  eapply subsumption; [exact H|exact (public_ok laws T)].
Qed.

Theorem derivable_recursion q G fixed e : Forall2 has G fixed ->
  Derivable R q G Number e q -> forall depth, legalFor q (runIn fixed depth e).
Proof.
  intros V D. induction depth; intros v W.
  - apply cut_good.
  - exact (derivable_sound D IHdepth v V W).
Qed.
End Semantics.
Print Assumptions judge_sound.
Print Assumptions derivable_sound.
Print Assumptions derivable_recursion.

(* Review 20. A meaning which admits every trace also admits Wrong.
   No public promise of safety can be derived from such a meaning. *)
Lemma vacuous_public A (R : reading A) :
  SoundReading R (fun _ _ => True) -> forall p, public R p = Unproved.
Proof.
  intros L p. pose proof (public_ok L p Wrong I) as H.
  destruct (public R p) as [| |c b]; [reflexivity|destruct H; discriminate|].
  destruct H as [G _]. unfold good in G. cbn in G. tauto.
Qed.

Theorem vacuous_types_nothing A (R : reading A) q G x e r :
  SoundReading R (fun _ _ => True) -> ~ Derivable R q G x e r.
Proof.
  intros L D.
  pose (sample := fun t => match t with Tuple => Empty | _ => Zero end).
  assert (S : forall t, matches t (sample t)) by (intros []; reflexivity).
  assert (V : assigns G (map sample G)).
  { clear D. induction G; constructor; auto. }
  destruct (D _ _ V (S x)) as [p [_ H]].
  rewrite (@vacuous_public _ _ L) in H. exact H.
Qed.
Print Assumptions vacuous_public.
Print Assumptions vacuous_types_nothing.
