(* Narrowing and inlining require monotonicity through a set-valued
   collector. Projecting only to the public shape would be insufficient. *)
Require Import Erasure Sizes StreamBounds StreamInclusion Review15Checks.
Require Export SetRefinement.
From Coq Require Import List Bool.
Import ListNotations.

Lemma select_iff s k p : precise (evalCircuit (pickSet Branch s Read) k) p <->
  forall x, contains s x = true -> precise (k x) p.
Proof.
  parts s; cbn [pickSet pickPart evalCircuit]; rewrite ?either_iff.
  all: split; [intros H x E; destruct x; try discriminate; tauto|intro H; repeat split; apply H; reflexivity].
Qed.
Lemma select_more s t k h :
    (forall x, contains s x = true -> contains t x = true) -> better k h ->
    precise (evalCircuit (pickSet Branch s Read) k) (evalCircuit (pickSet Branch t Read) h).
Proof.
  intros S K. rewrite select_iff. intros x M. eapply precise_trans; [apply K|].
  apply (proj1 (select_iff t h _) (precise_refl _)),S,M.
Qed.
Lemma select_front s k :
  frontEffect (scan (pickSet Branch s Read) k) = evalCircuit (pickSet Branch s Read) (embed k).
Proof. parts s; cbn [pickSet pickPart scan evalCircuit]; now rewrite ?possibilities_embed. Qed.
Lemma deliver_embed p k : canonical (totalAs Exact p) ->
  frontEffect (scan (deliver p) k) = once (evalCircuit (deliver p) (embed k)).
Proof.
  destruct p as [| |s n]; try reflexivity. intro N. cbn [deliver scan evalCircuit].
  rewrite repeat_embed by exact N. now rewrite select_front.
Qed.
Definition tighter p r := forall g, precise (totalAs g p) (totalAs g r).
Lemma deliver_full p r k h : tighter p r -> better k h ->
    precise (evalCircuit (deliver p) k) (evalCircuit (deliver r) h).
Proof.
  intros A K. pose proof (A Exact) as E. destruct p as [| |s n], r as [| |t m];
    cbn [totalAs precise] in E; try contradiction; try exact I.
  - cbn [deliver evalCircuit]. destruct (evalCircuit _ _); try exact I.
    cbn [scale precise]. rewrite <- (zero_times b). apply times_sub; auto using subcount_refl.
  - apply more_scale; [exact (proj2 E)|]. apply select_more; auto.
    intros x V. apply detects. apply (proj1 (A (mark x))). now apply detects.
Qed.
Lemma deliver_more p r : canonical (totalAs Exact p) -> canonical (totalAs Exact r) ->
    tighter p r -> improves (deliver p) (deliver r).
Proof.
  intros P R H. split; intros k h K.
  - now apply deliver_full.
  - unfold stronger. rewrite !deliver_embed by assumption.
    apply more_once, deliver_full; auto using embed_better.
Qed.
Lemma take_more a b : improves a b -> improves (takeSet a) (takeSet b).
Proof.
  intro H. apply deliver_more; try (rewrite first_project; apply first_canonical).
  intro g. rewrite !first_project,!head_as. apply (proj2 H). intro x. apply precise_refl.
Qed.
Lemma assert_more a b : improves a b -> improves (assertSet a) (assertSet b).
Proof.
  intro H. apply deliver_more; try (rewrite assert_project; apply canonical_ensure).
  intro g. rewrite !assert_project,!full_as. apply more_ensure,H,better_refl.
Qed.

(* A syntactic substitution can introduce a previously missing local.
   Simultaneously allow replacing Self by a better implementation. *)
Lemma transport_set q body
    (Call : forall G x, improves (setCircuit q body G x) (setCircuit q Self G x)) e :
  forall G H s, mapsSlots G H s -> forall x,
    improves (setCircuit q (unfoldSelf body (substValues s e)) H x) (setCircuit q e G x).
Proof.
  induction e; intros G H s M x; cbn [substValues unfoldSelf setCircuit compile];
    try solve [apply improves_refl; exact I].
  - destruct x; apply improves_refl; exact I.
  - destruct x; apply improves_refl; exact I.
  - destruct x; apply improves_refl; cbn; intuition discriminate.
  - apply improves_both; [apply IHe1|apply IHe2]; auto.
  - apply improves_wire; [apply IHe1|intro; apply IHe2]; auto.
  - apply take_more. apply IHe; auto.
  - unfold collectRows. rewrite !read_row. apply improves_feed; try apply canonical_gather.
    apply more_gather, improves_full, IHe; auto.
  - apply assert_more, IHe; auto.
  - destruct x; try apply improves_bad; [apply IHe1|apply improves_branch; apply IHe2]; auto.
  - apply Call.
  - destruct (nth_error G index) as [a|] eqn:E; [|apply improves_bad].
    specialize (M _ _ E). destruct (s index); cbn [slotAtom] in M;
      cbn [unfoldSelf setCircuit compile]; [rewrite M|injection M as M; rewrite M]; apply improves_refl; exact I.
  - destruct (nth_error G index) as [a|] eqn:E; [|apply improves_bad].
    specialize (M _ _ E). destruct (s index); cbn [slotAtom] in M;
      cbn [operand unfoldSelf setCircuit compile bindRows wire nth_error];
      [rewrite M|injection M as M; rewrite M]; destruct a,x; apply improves_refl; exact I.
  - apply improves_wire; [now apply IHe1|]. intro y. apply IHe2, under_maps, M.
  - destruct x; try apply improves_bad; [now apply IHe1|].
    apply improves_branch; apply improves_branch; apply IHe2, under_maps, M.
  - destruct (nth_error G index) as [a|] eqn:E; [|apply improves_bad].
    specialize (M _ _ E). destruct (s index); cbn [slotAtom] in M;
      cbn [operand unfoldSelf setCircuit compile bindRows wire nth_error];
      [rewrite M|injection M as M; rewrite M]; destruct a,x; apply improves_refl; exact I.
Qed.

Theorem set_substitution q G x e r H s y :
    SetTyped q G x e r -> typedSlots G H s -> narrower y x ->
    SetTyped q H y (substValues s e) r.
Proof.
  rewrite !set_rules. intros T S N D a V A. destruct (choose_atoms _ _ _ _ S V) as [F [U M]].
  pose proof (transport_set q Self (fun G x => improves_refl _ (set_normal q Self G x))
    e F D s M a) as P. rewrite unfold_identity in P.
  exact (precise_trans _ _ _ (improves_full _ _ P) (T F a U (narrower_trans _ _ _ A N))).
Qed.

Lemma set_inline q body : SetTyped q [] Number body q ->
    forall G x, improves (setCircuit q body G x) (setCircuit q Self G x).
Proof.
  intros T G x.
  assert (S : typedSlots [] (map family G) Local) by (intros [|i] a E; discriminate).
  pose proof (set_substitution q _ _ _ _ _ _ Number T S eq_refl) as V.
  rewrite (subst_identity _ _ (fun _ => eq_refl)),set_rules in V.
  assert (A : assigns (map family G) G).
  { clear S V. induction G; constructor; auto. destruct a; reflexivity. }
  assert (H : matches Number x -> improves (setCircuit q body G x) (feedCircuit (reply q))).
  { intro X. specialize (V G x A X). apply refines_contract; auto using set_normal, canonical_reply.
    unfold reply. destruct (hi (snd q)) as [[|n]|] eqn:E; try exact V.
    pose proof (normalized_canonical _ (set_normal q body G x)) as C.
    unfold claimOf in V. destruct q as [t [m h]]. cbn in E. subst h.
    destruct (evalCircuit _ _) as [| |c [l [[|h]|]]]; simpl in *; intuition (try discriminate);
      unfold subcount in *; simpl in *; destruct (Nat.leb m l); discriminate. }
  destruct x; [apply H|apply H|apply improves_bad|apply improves_bad]; reflexivity.
Qed.
Theorem set_unfolding_preserves q body : SetTyped q [] Number body q ->
    forall e G x r, SetTyped q G x e r -> SetTyped q G x (unfoldSelf body e) r.
Proof.
  intros T e G x r. rewrite !set_rules. intros D env a V X.
  assert (M : mapsSlots env env Local) by (intros i y E; exact E).
  pose proof (transport_set q body (set_inline q body T) e env env Local M a) as P.
  rewrite (subst_identity _ _ (fun _ => eq_refl)) in P.
  exact (precise_trans _ _ _ (improves_full _ _ P) (D _ _ V X)).
Qed.
Print Assumptions deliver_more.
Print Assumptions set_substitution.
Print Assumptions set_unfolding_preserves.
