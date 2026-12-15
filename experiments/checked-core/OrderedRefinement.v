(* Replacing a component by a more precise one must improve both
   observations. This is the order needed for substitution and inlining. *)
Require Import Erasure Sizes StreamBounds StreamInclusion Review15Checks
  OrderedInclusion OrderedAnswers.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Definition embed (k : demand) := tabulate (fun x => frontEffect (k x)).
Definition stronger a b := precise (frontEffect a) (frontEffect b).
Definition strongerRows (k h : demand) := forall x, stronger (k x) (h x).
Lemma embed_better k h : strongerRows k h -> better (embed k) (embed h).
Proof. intros A x. unfold embed. rewrite !entry. apply A. Qed.
Lemma possibilities_embed a b :
    frontEffect (possibilities a b) = either (frontEffect a) (frontEffect b).
Proof. destruct a as [| |c []], b as [| |d []]; reflexivity. Qed.
Lemma repeat_embed b a : hi b <> Some 0 ->
    frontEffect (repeatFront b a) = once (scale b (frontEffect a)).
Proof.
  destruct a as [| |c []],b as [[|l] [[|h]|]]; cbn; try congruence;
    intro; unfold take1, times, optional; simpl; now rewrite ?Nat.mul_0_r.
Qed.
Lemma feed_embed p k : canonical p ->
    frontEffect (scan (feedCircuit p) k) = once (feed p (embed k)).
Proof.
  destruct p as [| |c b]; try reflexivity. intro N.
  destruct c as [a|[| |]]; cbn [scan feedCircuit feed over]; rewrite repeat_embed by exact N;
    rewrite ?possibilities_embed; unfold embed; now rewrite ?entry.
Qed.

(* Give the circuit a continuation with exactly the indicated fronts.
   The previous comparison at emit now applies to an arbitrary demand. *)
Lemma prefix_precise c k : normalized c ->
    precise (frontEffect (scan c k)) (once (evalCircuit c (embed k))).
Proof.
  intro N. set (f := fun x => feedCircuit (frontEffect (k x))).
  assert (F : forall x, normalized (f x)).
  { intro x. apply feed_normal. destruct (k x) as [| |d []]; cbn; intuition discriminate. }
  pose proof (first_improves _ (wire_normal c f N F)) as T.
  rewrite scan_wire, wire_correct in T.
  assert (E : interpret f emit = embed k).
  { apply table_ext. intro x. unfold embed. rewrite entry, read_row. unfold f.
    now rewrite feed_correct, feed_emit. }
  rewrite E in T. rewrite <- (scan_ext c (fun x => scan (f x) firstRow) k); auto.
  intro x. apply first_again.
Qed.

Lemma more_priority a b c d : stronger a c -> stronger b d ->
    stronger (priority a b) (priority c d).
Proof.
  intros A B. destruct c as [| |u []]; [exact I| | |].
  - destruct a; try contradiction. exact B.
  - destruct a as [| |v []]; try contradiction; try (discriminate A); try exact A.
    destruct A as [_ H]. discriminate.
  - assert (F : frontEffect (priority (Hit u false) d) =
        once (together (frontEffect (Hit u false)) (frontEffect d))).
    { destruct d as [| |v []]; reflexivity. }
    unfold stronger. rewrite F.
    eapply precise_trans; [|apply more_once, more_together; [exact A|exact B]].
    pose proof (prefix_precise (Both (Read Zero) (Read Pos))
      (fun x => match x with Zero => a | _ => b end) (conj I I)) as T. exact T.
Qed.
Lemma more_possibilities a b c d : stronger a c -> stronger b d ->
    stronger (possibilities a b) (possibilities c d).
Proof.
  unfold stronger. rewrite !possibilities_embed. intros A B. apply either_sup;
    eapply precise_trans; [exact A|apply either_bounds|exact B|apply either_bounds].
Qed.

Definition improves a b :=
  (forall k h, better k h -> precise (evalCircuit a k) (evalCircuit b h)) /\
  (forall k h, strongerRows k h -> stronger (scan a k) (scan b h)).
Lemma improves_bad a : improves a Reject.
Proof. split; intros; exact I. Qed.
Lemma improves_feed p r : canonical p -> canonical r -> precise p r ->
    improves (feedCircuit p) (feedCircuit r).
Proof.
  intros P R A. split; intros k h K.
  - rewrite !feed_correct. now apply more_feed.
  - unfold stronger. rewrite (feed_embed p k P), (feed_embed r h R).
    apply more_once, more_feed; auto using embed_better.
Qed.
Lemma improves_both a b c d : improves a c -> improves b d ->
    improves (Both a b) (Both c d).
Proof.
  intros [A B] [C D]. split; intros k h K; [apply more_together|apply more_priority]; auto.
Qed.
Lemma improves_branch a b c d : improves a c -> improves b d ->
    improves (Branch a b) (Branch c d).
Proof.
  intros [A B] [C D]. split; intros k h K.
  - apply either_sup; eapply precise_trans; [apply A|apply either_bounds|apply C|apply either_bounds]; auto.
  - apply more_possibilities; auto.
Qed.
Lemma improves_wire a b f g : improves a b -> (forall x, improves (f x) (g x)) ->
    improves (wire a f) (wire b g).
Proof.
  intros [A B] H. split; intros k h K.
  - rewrite !wire_correct. apply A. intro x. rewrite !read_row. now apply H.
  - rewrite !scan_wire. apply B. intro x. now apply H.
Qed.
Lemma improves_full a b : improves a b -> precise (evalCircuit a emit) (evalCircuit b emit).
Proof. intro H. apply H, better_refl. Qed.
Lemma improves_first a b : improves a b -> improves (firstCircuit a) (firstCircuit b).
Proof.
  intro H. apply improves_feed; try (destruct (scan _ _) as [| |c []]; cbn; intuition discriminate).
  apply (proj2 H). intro x. apply precise_refl.
Qed.

Lemma improves_refl c : normalized c -> improves c c.
Proof.
  induction c; cbn [normalized]; intro N.
  - split; intros k h K; apply K.
  - split; intros; exact I.
  - apply improves_bad.
  - apply improves_both; intuition.
  - apply improves_branch; intuition.
  - destruct N as [P H]. destruct (IHc H) as [A B]. split; intros k h K.
    + apply more_scale; auto using subcount_refl.
    + unfold stronger. cbn [scan]. rewrite !repeat_embed by exact P.
      apply more_once, more_scale; auto using subcount_refl. now apply B.
Qed.

(* A syntactic substitution can introduce a previously missing local.
   Simultaneously allow replacing Self by a better implementation. *)
Lemma transport_order q body
    (Call : forall G x, improves (ordered q body G x) (ordered q Self G x)) e :
  forall G H s, mapsSlots G H s -> forall x,
    improves (ordered q (unfoldSelf body (substValues s e)) H x) (ordered q e G x).
Proof.
  induction e; intros G H s M x; cbn [substValues unfoldSelf ordered compile];
    try solve [apply improves_refl; exact I].
  - destruct x; apply improves_refl; exact I.
  - destruct x; apply improves_refl; exact I.
  - destruct x; apply improves_refl; cbn; intuition discriminate.
  - apply improves_both; [apply IHe1|apply IHe2]; auto.
  - apply improves_wire; [apply IHe1|intro; apply IHe2]; auto.
  - apply improves_first. apply IHe; auto.
  - unfold collectRows. rewrite !read_row. apply improves_feed; try apply canonical_gather.
    apply more_gather, improves_full, IHe; auto.
  - unfold collectRows. rewrite !read_row. apply improves_feed; try apply canonical_ensure.
    apply more_ensure, improves_full, IHe; auto.
  - destruct x; try apply improves_bad; [apply IHe1|apply improves_branch; apply IHe2]; auto.
  - apply Call.
  - destruct (nth_error G index) as [a|] eqn:E; [|apply improves_bad].
    specialize (M _ _ E). destruct (s index); cbn [slotAtom] in M;
      cbn [unfoldSelf ordered compile]; [rewrite M|injection M as M; rewrite M]; apply improves_refl; exact I.
  - destruct (nth_error G index) as [a|] eqn:E; [|apply improves_bad].
    specialize (M _ _ E). destruct (s index); cbn [slotAtom] in M;
      cbn [operand unfoldSelf ordered compile bindRows wire nth_error];
      [rewrite M|injection M as M; rewrite M]; destruct a,x; apply improves_refl; exact I.
  - apply improves_wire; [now apply IHe1|]. intro y. apply IHe2, under_maps, M.
  - destruct x; try apply improves_bad; [now apply IHe1|].
    apply improves_branch; apply improves_branch; apply IHe2, under_maps, M.
  - destruct (nth_error G index) as [a|] eqn:E; [|apply improves_bad].
    specialize (M _ _ E). destruct (s index); cbn [slotAtom] in M;
      cbn [operand unfoldSelf ordered compile bindRows wire nth_error];
      [rewrite M|injection M as M; rewrite M]; destruct a,x; apply improves_refl; exact I.
Qed.

Lemma unfold_identity e : unfoldSelf Self e = e.
Proof. induction e; cbn [unfoldSelf]; congruence. Qed.
Theorem ordered_substitution q G x e r H s y :
    OrderedTyped q G x e r -> typedSlots G H s -> narrower y x ->
    OrderedTyped q H y (substValues s e) r.
Proof.
  intros T S N D a V A. destruct (choose_atoms _ _ _ _ S V) as [F [U M]].
  pose proof (transport_order q Self (fun G x => improves_refl _ (ordered_normal q Self G x))
    e F D s M a) as P. rewrite unfold_identity in P.
  exact (precise_trans _ _ _ (improves_full _ _ P) (T F a U (narrower_trans _ _ _ A N))).
Qed.

(* Plugging a consumer straight into a circuit is at least as precise
   as projecting to an ordinary contract and feeding the consumer. *)
Lemma circuit_cut c k :
    precise (evalCircuit c k) (feed (evalCircuit c emit) k).
Proof.
  induction c; cbn [evalCircuit]; try apply precise_refl.
  - unfold emit. rewrite entry. cbn [feed over]. rewrite scale_single. apply precise_refl.
  - eapply precise_trans; [apply more_together; eauto|apply feed_choice].
  - apply either_sup; eapply precise_trans; [exact IHc1| |exact IHc2|];
      apply more_feed; auto using better_refl; apply either_bounds.
  - rewrite <- scale_feed. apply more_scale; auto using subcount_refl.
Qed.
Lemma refines_contract c p : normalized c -> canonical p -> precise (evalCircuit c emit) p ->
    improves c (feedCircuit p).
Proof.
  intros N C A. split; intros k h K.
  - rewrite feed_correct. eapply precise_trans; [apply circuit_cut|now apply more_feed].
  - unfold stronger. rewrite feed_embed by exact C.
    eapply precise_trans; [apply prefix_precise; auto|].
    apply more_once. eapply precise_trans; [apply circuit_cut|apply more_feed; auto using embed_better].
Qed.
Lemma ordered_inline q body : OrderedTyped q [] Number body q ->
    forall G x, improves (ordered q body G x) (ordered q Self G x).
Proof.
  intros T G x.
  assert (S : typedSlots [] (map family G) Local) by (intros [|i] a E; discriminate).
  pose proof (ordered_substitution q _ _ _ _ _ _ Number T S eq_refl) as V.
  rewrite (subst_identity _ _ (fun _ => eq_refl)) in V.
  assert (A : assigns (map family G) G).
  { clear S V. induction G; constructor; auto. destruct a; reflexivity. }
  assert (H : matches Number x -> improves (ordered q body G x) (feedCircuit (reply q))).
  { intro X. specialize (V G x A X). apply refines_contract; auto using ordered_normal, canonical_reply.
    unfold reply. destruct (hi (snd q)) as [[|n]|] eqn:E; try exact V.
    pose proof (normalized_canonical _ (ordered_normal q body G x)) as C.
    unfold result, claimOf in V. destruct q as [t [m h]]. cbn in E. subst h.
    destruct (evalCircuit _ _) as [| |c [l [[|h]|]]]; simpl in *; intuition (try discriminate);
      unfold subcount in *; simpl in *; destruct (Nat.leb m l); discriminate. }
  destruct x; [apply H|apply H|apply improves_bad|apply improves_bad]; reflexivity.
Qed.
Theorem ordered_unfolding_preserves q body : OrderedTyped q [] Number body q ->
    forall e G x r, OrderedTyped q G x e r -> OrderedTyped q G x (unfoldSelf body e) r.
Proof.
  intros T e G x r D env a V X.
  assert (M : mapsSlots env env Local) by (intros i y E; exact E).
  pose proof (transport_order q body (ordered_inline q body T) e env env Local M a) as P.
  rewrite (subst_identity _ _ (fun _ => eq_refl)) in P.
  exact (precise_trans _ _ _ (improves_full _ _ P) (D _ _ V X)).
Qed.
Print Assumptions ordered_substitution.
Print Assumptions refines_contract.
Print Assumptions ordered_unfolding_preserves.
