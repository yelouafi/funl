(* Semantic interpretation of the four-class rules. Adapted from the
   independent soundness proof for the first prototype of Review 16.
   No inference algorithm occurs in the proof of typing_sound. *)
Require Import Core Erasure Safety StreamBounds StreamInclusion
  Review7Checks FilterCoherence Classes ClassTyping.
From Coq Require Import List Bool Lia Arith.
Import ListNotations.

Definition hasClass c v := belongs c (classify v).
Definition describes p s : Prop :=
  match p with
  | Unproved => True
  | Silent => s = Done \/ s = Cut
  | Stream c b => good Any b s /\ answers (hasClass c) s
  end.
Definition consumer_ok (k : table) (f : value -> trace) :=
  forall v, describes (k (classify v)) (f v).

Lemma claim_iff q s : describes (claimOf q) s <-> meets q s.
Proof.
  destruct q as [t b]. unfold claimOf, meets, good; simpl.
  assert (A : safe Any s /\ answers (hasClass (Group t)) s <-> safe t s).
  { induction s; simpl; try tauto.
    assert (V : has Any v) by exact I.
    pose proof (classify_spec t v). unfold hasClass, belongs in *. tauto. }
  unfold good.
  tauto.
Qed.
Lemma just v : describes (emit (classify v)) (ret v).
Proof. unfold emit; rewrite entry. split; [apply ret_good; exact I|now split]. Qed.
Lemma emit_ok : consumer_ok emit ret.
Proof. intro; apply just. Qed.
Lemma silent_stream c s : describes Silent s -> describes (Stream c zero) s.
Proof. intros [->| ->]; split; simpl; auto using cut_good; unfold good, counted; simpl; auto. Qed.
Lemma lift_answers (P Q : value -> Prop) s :
  (forall v, P v -> Q v) -> answers P s -> answers Q s.
Proof. intro H. induction s; simpl; intuition. Qed.
Lemma app_answers (P : value -> Prop) s r :
  answers P s -> answers P r -> answers P (append s r).
Proof. induction s; simpl; intuition. Qed.
Lemma subsumption p r s : precise p r -> describes p s -> describes r s.
Proof.
  destruct p as [| |c a],r as [| |d b]; simpl; try contradiction; auto.
  - intros A H. destruct (silent_stream d _ H) as [G T].
    split; [apply (widen Any Any zero b); auto|exact T].
  - intros [C B] [G T]. split; [apply (widen Any Any a b); auto|].
    exact (lift_answers _ _ _ (fun v => C (classify v)) T).
Qed.
Lemma choice_ok p r a b : describes p a -> describes r b -> describes (together p r) (append a b).
Proof.
  destruct p as [| |c i], r as [| |d j]; simpl; auto.
  - intros [->| ->] B; simpl; auto.
  - intros [->| ->] B; simpl; auto using cut_good.
  - intros [A H] B. rewrite <- (plus_right i).
    destruct (silent_stream c b B). split; auto using plus_good, app_answers.
  - intros [A H] [B K]. split; auto using plus_good.
    apply app_answers.
    + exact (lift_answers _ _ _ (fun v => merge_left c d (classify v)) H).
    + exact (lift_answers _ _ _ (fun v => merge_right c d (classify v)) K).
Qed.
Lemma times_ok c b d j s f : describes (Stream c b) s ->
  (forall v, hasClass c v -> describes (Stream d j) (f v)) ->
  describes (Stream d (times b j)) (bind s f).
Proof.
  intros [G A] K. split.
  - eapply (times_good_on (hasClass c)); [exact G|exact A|intros v _ V; exact (proj1 (K v V))].
  - clear G. induction s; simpl in *; auto. destruct A as [V R].
    apply app_answers; [exact (proj2 (K v V))|auto].
Qed.
Lemma no_answers c b s : describes (Stream c b) s -> hi b = Some 0 -> describes Silent s.
Proof. intros [[S [_ H]] _] E. rewrite E in H. destruct s; simpl in *; intuition lia. Qed.
Lemma feed_ok p s k f :
  describes p s -> consumer_ok k f -> describes (feed p k) (bind s f).
Proof.
  destruct p as [| |c b]; [exact (fun _ _ => I)|intros [->| ->]; simpl;auto|].
  intros G K. assert (A : forall v, hasClass c v -> describes (over c k) (f v)).
  { intros v H. eapply subsumption; [apply over_member; exact H|apply K]. }
  unfold feed. destruct (over c k); [exact I| |eapply times_ok; eauto].
  apply (no_answers (Group Any) (times b zero)).
  - eapply times_ok; [exact G|intros; apply silent_stream; auto].
  - now rewrite times_zero.
Qed.
Lemma once_ok p s : describes p s -> describes (once p) (first s).
Proof.
  destruct p; [exact (fun _ => I)|intros [->| ->]; simpl;auto|].
  intros [G A]. split; auto using first_good. destruct s; simpl in *; intuition.
Qed.
Lemma ensure_ok p s : describes p s -> describes (ensure p) (check s).
Proof.
  destruct p; try exact (fun _ => I). unfold ensure. destruct (subcount b single) eqn:C; [|exact (fun _ => I)].
  intros [G A]. split; [apply check_good; apply (widen Any Any b); auto|].
  destruct s as [| | |v [| | |w r]]; simpl in *; intuition.
Qed.
Lemma collect_length s ns r : collect s = Give (Tup ns) r -> complete s /\ length ns = size s.
Proof.
  revert ns r. induction s; intros ns r E; simpl in E; try discriminate.
  - inversion E; now split.
  - destruct v; try discriminate. destruct (collect s) as [| | |[m|ms] t] eqn:R; try discriminate.
    inversion E; subst. destruct (IHs ms t eq_refl). simpl; auto.
Qed.
Lemma gather_ok p s : describes p s -> describes (gather p) (collect s).
Proof.
  destruct p; [exact (fun _ => I)|intros [->| ->]; [apply (just (Tup []))|split;auto using cut_good;exact I]|].
  unfold gather. destruct (subtype (coarse c) Number) eqn:E; [|exact (fun _ => I)].
  intro D. assert (T : meets (Number,b) s).
  { apply claim_iff. eapply subsumption; [|exact D]. split; [apply below_group;exact E|apply subcount_refl]. }
  destruct T as [S [L H]]. destruct (collect_result s S) as [R | [ns R]]; rewrite R.
  - split; auto using cut_good; exact I.
  - split; [apply ret_good;exact I|]. destruct (collect_length _ _ _ R) as [F N].
    specialize (L F). split; [|exact I]. destruct (1 <=? lo b) eqn:P.
    + apply Nat.leb_le in P. destruct ns; [simpl in N,L;lia|reflexivity].
    + destruct ns; reflexivity.
Qed.

Lemma lookup_atom env i a : nth_error (map classify env) i = Some a ->
  exists v, nth_error env i = Some v /\ classify v = a.
Proof. rewrite nth_error_map. destruct (nth_error env i); simpl; [intro H;inversion H;eauto|discriminate]. Qed.
Lemma reply_ok q s : meets q s -> describes (reply q) s.
Proof.
  intro M. apply claim_iff in M. unfold reply. destruct (hi (snd q)) as [[|n]|] eqn:E;
    try exact M. eapply no_answers; eauto.
Qed.
Lemma each_ok n ns : describes (Stream (Group Number) nonempty) (items (n::ns)).
Proof.
  apply (claim_iff (Number,nonempty)). destruct (items_good (n::ns)) as [S C].
  split; [exact S|]. unfold counted, nonempty; simpl; intuition lia.
Qed.

Theorem derivation_sound q G x e k p (D : Derive q G x e k p) :
  forall call, legalFor q call -> forall env v f,
    map classify env = G -> classify v = x -> consumer_ok k f ->
    describes p (bind (evalIn call env e v) f).
Proof.
  induction D; intros call L env w f V W K; cbn [evalIn]; try rewrite bind_ret; subst.
  - exact I.
  - eapply subsumption; eauto.
  - apply K.
  - apply K.
  - now left.
  - apply classify_spec in H. destruct w; try contradiction. rewrite bind_ret. apply K.
  - apply classify_spec in H. destruct w; try contradiction. now left.
  - apply classify_spec in H. destruct w; try contradiction. rewrite bind_ret. exact (K (Num (S n))).
  - destruct w as [[|n]|[|n ns]]; try discriminate; now left.
  - destruct w as [[|n]|[|n ns]]; try discriminate.
    exact (feed_ok _ _ _ _ (each_ok n ns) K).
  - rewrite bind_choice. apply choice_ok; eauto.
  - rewrite bind_group. eapply IHD; eauto. intro v. eauto.
  - apply feed_ok; auto. apply once_ok.
    specialize (IHD call L env w ret eq_refl eq_refl emit_ok). now rewrite bind_identity in IHD.
  - apply feed_ok; auto. apply gather_ok.
    specialize (IHD call L env w ret eq_refl eq_refl emit_ok). now rewrite bind_identity in IHD.
  - apply feed_ok; auto. apply ensure_ok.
    specialize (IHD call L env w ret eq_refl eq_refl emit_ok). now rewrite bind_identity in IHD.
  - destruct w as [[|n]|[|n ns]]; try discriminate; eauto.
  - destruct w as [[|n]|[|n ns]]; try discriminate.
    eapply (H0 (classify (Num n))); eauto. apply classify_spec. exact I.
  - apply classify_spec in H. apply feed_ok; auto. apply reply_ok, L; exact H.
  - destruct (lookup_atom _ _ _ H) as [v [E T]]. unfold lookup. rewrite E, bind_ret, <- T. apply K.
  - destruct (lookup_atom _ _ _ H) as [v [E T]]. subst.
    apply classify_spec in H0,H1. unfold addLocal. rewrite E. destruct w,v; try contradiction.
    rewrite bind_ret. pose proof (K (Num (n + n0))) as R. destruct n,n0; exact R.
  - rewrite bind_group. eapply IHD; eauto. intro v. eapply H0; eauto.
  - destruct w as [[|n]|[|n ns]]; try discriminate; eauto.
  - destruct w as [[|n]|[|n ns]]; try discriminate.
    eapply (H0 (classify (Num n)) (classify (Tup ns))); eauto; apply classify_spec; exact I.
  - destruct (lookup_atom _ _ _ H) as [v [E T]]. subst.
    apply classify_spec in H0,H1. unfold consLocal. rewrite E. destruct w as [m|ns],v as [n|vs]; try contradiction.
    rewrite bind_ret. exact (K (Tup (n :: ns))).
Qed.

Theorem typing_sound q G x e claim : Typed q G x e claim ->
  forall call, legalFor q call -> forall env v, Forall2 has G env -> has x v ->
    meets claim (evalIn call env e v).
Proof.
  intros D call L env v V W.
  assert (A : assigns G (map classify env)).
  { clear D. induction V; simpl; constructor; auto. now apply classify_spec. }
  specialize (D _ _ A (proj2 (classify_spec x v) W)).
  pose proof (derivation_sound _ _ _ _ _ _ D call L env v ret eq_refl eq_refl emit_ok) as S.
  rewrite bind_identity in S. now apply claim_iff.
Qed.
Theorem typed_recursion q G fixed e : Forall2 has G fixed ->
  Typed q G Number e q -> forall depth, legalFor q (runIn fixed depth e).
Proof.
  intros V D. induction depth; intros v W.
  - apply cut_good.
  - exact (typing_sound _ _ _ _ _ D _ IHdepth fixed v V W).
Qed.
Print Assumptions derivation_sound.
Print Assumptions typing_sound.
Print Assumptions typed_recursion.
