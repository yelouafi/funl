(* A consumer describes what will happen to ONE answer of each shape.
   Apply it to a whole stream by multiplying intervals. No position or
   unfolding budget is needed, even when the upper bound is infinite.

   In particular Then passes its consumer into its producer. Joining
   the producer's output shapes first would break distribution. *)
Require Import Core Erasure Sizes BranchCompatibility Safety FilterCoherence Review7Checks.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

Inductive summary :=
  | Unproved
  | Silent                         (* no answers, no demanded fault *)
  | Stream (t : shape) (b : bounds).
Definition consumer := shape -> summary.
Definition emit : consumer := fun t => Stream t single.

Definition certifies p t b :=
  match p with
  | Unproved => false
  | Silent => subcount zero b
  | Stream u a => fits (u,a) (t,b)
  end.

(* Both arms contribute to an Or. Only one arm of a case runs. *)
Definition together p r :=
  match p,r with
  | Unproved,_ | _,Unproved => Unproved
  | Silent,_ => r
  | _,Silent => p
  | Stream t a, Stream u b => Stream (join t u) (plus a b)
  end.
Definition either p r :=
  match p,r with
  | Unproved,_ | _,Unproved => Unproved
  | Silent,Silent => Silent
  | Silent,Stream u b => Stream u (hull zero b)
  | Stream t a,Silent => Stream t (hull a zero)
  | Stream t a,Stream u b => Stream (join t u) (hull a b)
  end.
Definition scale b r :=
  match r with
  | Stream t c => Stream t (times b c)
  | _ => r
  end.
Definition feed p (k : consumer) :=
  match p with
  | Stream t b => scale b (k t)
  | _ => p
  end.
Definition once p :=
  match p with Stream t b => Stream t (take1 b) | _ => p end.
Definition ensureOne p :=
  match p with
  | Stream t b => if subcount b single then emit t else Unproved
  | _ => Unproved
  end.
Definition gather p :=
  match p with Silent | Stream Number _ => emit Tuple | _ => Unproved end.

Section Transfer.
Variable q : spec.
Fixpoint transfer e (ctx : list shape) (x : shape) (k : consumer) : summary :=
  match e with
  | Input => k x
  | Lit v => k (match v with Num _ => Number | Tup _ => Tuple end)
  | Fail _ => Silent
  | FilterNum =>
      match x with
      | Number => k Number | Tuple => Silent | Any => scale optional (k Number)
      end
  | Inc => match x with Number => k Number | _ => Unproved end
  | Each => match x with Tuple => scale many (k Number) | _ => Unproved end
  | Or a b => together (transfer a ctx x k) (transfer b ctx x k)
  | Then a b => transfer a ctx x (fun y => transfer b ctx y k)
  | LetIn a b => transfer a ctx x (fun y => transfer b (y::ctx) x k)
  | One a => feed (once (transfer a ctx x emit)) k
  | AssertOne a => feed (ensureOne (transfer a ctx x emit)) k
  | All a => feed (gather (transfer a ctx x emit)) k
  | Cases _ z p =>
      match x with
      | Number => either (transfer z ctx Number k) (transfer p ctx Number k)
      | _ => Unproved
      end
  | Self =>
      match x with Number => scale (snd q) (k (fst q)) | _ => Unproved end
  | Var i => match nth_error ctx i with Some y => k y | None => Unproved end
  | AddVar i =>
      match x,nth_error ctx i with Number,Some Number => k Number | _,_ => Unproved end
  | TupleCases _ z p =>
      match x with
      | Tuple => either (transfer z ctx Tuple k) (transfer p (Number::ctx) Tuple k)
      | _ => Unproved
      end
  | ConsVar i =>
      match x,nth_error ctx i with Tuple,Some Number => k Tuple | _,_ => Unproved end
  end.
Definition streamProof e := certifies (transfer e [] Number emit) (fst q) (snd q).
End Transfer.

(* Unproved makes no claim, including about faults. Silent permits a
   real cutoff, so it does not license skipping to the next alternative. *)
Definition describesStream p s :=
  match p with
  | Unproved => True
  | Silent => s = Done \/ s = Cut
  | Stream t b => good t b s
  end.
Lemma quiet t s : describesStream Silent s -> good t zero s.
Proof.
  intros [-> | ->]; [unfold good, counted, zero; simpl; auto|apply cut_good].
Qed.
Lemma certified p s t b : describesStream p s -> certifies p t b = true -> good t b s.
Proof.
  destruct p; simpl; try discriminate.
  - intros S C. apply (widen t t zero b); [unfold fits; simpl; rewrite C; destruct t; auto|].
    now apply quiet.
  - intros S C. eapply widen; eauto.
Qed.
Lemma plus_left b : plus zero b = b.
Proof. destruct b as [n [m|]]; reflexivity. Qed.
Lemma plus_right b : plus b zero = b.
Proof. destruct b as [n [m|]]; unfold plus, zero; simpl; now rewrite !Nat.add_0_r. Qed.
Lemma times_zero b : times b zero = zero.
Proof.
  destruct b as [n [[|m]|]]; unfold times, zero; simpl; now rewrite !Nat.mul_0_r.
Qed.
Lemma together_ok p r s t :
  describesStream p s -> describesStream r t -> describesStream (together p r) (append s t).
Proof.
  destruct p as [| |u a], r as [| |v b]; simpl; auto.
  - intros [-> | ->] T; simpl; auto.
  - intros [-> | ->] T; simpl; auto using cut_good.
  - intros H T. rewrite <- (plus_right a). apply plus_good; auto. now apply quiet.
  - intros H T. apply plus_good.
    + apply (widen_shape u); [destruct u,v; reflexivity|assumption].
    + apply (widen_shape v); [destruct u,v; reflexivity|assumption].
Qed.
Lemma hull_ok t u a b s :
  subtype t u = true -> subcount a b = true -> good t a s -> good u b s.
Proof. intros H C. apply widen. unfold fits; simpl. now rewrite H,C. Qed.
Lemma either_ok p r s :
  describesStream p s \/ describesStream r s -> describesStream (either p r) s.
Proof.
  destruct p as [| |u a], r as [| |v b]; simpl; auto; intros [H|H]; auto.
  - apply (hull_ok v _ zero); [destruct v; auto|apply hull_left|now apply quiet].
  - apply (hull_ok v _ b); [destruct v; auto|apply hull_right|assumption].
  - apply (hull_ok u _ a); [destruct u; auto|apply hull_left|assumption].
  - apply (hull_ok u _ zero); [destruct u; auto|apply hull_right|now apply quiet].
  - apply (hull_ok u _ a); [destruct u,v; auto|apply hull_left|assumption].
  - apply (hull_ok v _ b); [destruct u,v; auto|apply hull_right|assumption].
Qed.

Definition consumer_ok (k : consumer) (f : value -> trace) :=
  forall t v, has t v -> describesStream (k t) (f v).
Lemma emit_ok : consumer_ok emit ret.
Proof. intros t v H. now apply ret_good. Qed.
Lemma scale_ok t b s r f : good t b s ->
  (forall v, has t v -> describesStream r (f v)) ->
  describesStream (scale b r) (bind s f).
Proof.
  destruct r; simpl; auto.
  - intros G K. assert (Z : good Any (times b zero) (bind s f)).
    { eapply times_good; [exact G|]. intros v H. apply quiet. exact (K v H). }
    rewrite times_zero in Z. destruct (bind s f); unfold good, counted, zero in Z;
      simpl in *; intuition lia.
  - intros G K. eapply times_good; eauto.
Qed.
Lemma feed_ok p s k f :
  describesStream p s -> consumer_ok k f -> describesStream (feed p k) (bind s f).
Proof.
  destruct p; simpl; auto.
  - intros [-> | ->]; simpl; auto.
  - intros H K. eapply scale_ok; [exact H|apply K].
Qed.
Lemma once_ok p s : describesStream p s -> describesStream (once p) (first s).
Proof. destruct p; simpl; auto using first_good. intros [-> | ->]; simpl; auto. Qed.
Lemma ensure_ok p s : describesStream p s -> describesStream (ensureOne p) (check s).
Proof.
  destruct p; simpl; auto. destruct (subcount b single) eqn:C; simpl; auto.
  intro H. apply check_good. apply (hull_ok t _ b); [destruct t; auto|exact C|exact H].
Qed.
Lemma gather_ok p s : describesStream p s -> describesStream (gather p) (collect s).
Proof.
  destruct p as [| |[| |] b]; simpl; auto.
  - intro H. apply collect_good. exact (proj1 (quiet Number _ H)).
  - intros [S _]. now apply collect_good.
Qed.

Lemma bind_ret v f : bind (ret v) f = f v.
Proof. simpl. induction (f v); simpl; congruence. Qed.

Section Soundness.
Variable q : spec.
Variable call : value -> trace.
Hypothesis L : legalFor q call.
Lemma transfer_sound e : forall ctx env t x k f,
  Forall2 has ctx env -> has t x -> consumer_ok k f ->
  describesStream (transfer q e ctx t k) (bind (evalIn call env e x) f).
Proof.
  induction e; intros ctx env t0 x k f V H K; cbn [transfer evalIn]; try rewrite bind_ret.
  - now apply K.
  - apply K. destruct v; exact I.
  - now left.
  - destruct t0,x; try contradiction; try solve [rewrite bind_ret; apply K; exact I | now left].
    + apply (scale_ok Number); [unfold good, counted, optional; simpl; intuition|apply K].
    + apply (scale_ok Number); [unfold good, counted, optional; simpl; intuition|apply K].
  - destruct t0,x; try contradiction; try exact I. rewrite bind_ret. apply K. exact I.
  - destruct t0,x; try contradiction; try exact I.
    apply (scale_ok Number); [apply items_good|apply K].
  - rewrite bind_choice. apply together_ok; eauto.
  - rewrite bind_group. apply IHe1; auto. intros u y Y. eapply IHe2; eauto.
  - apply feed_ok; auto. apply once_ok.
    specialize (IHe _ _ _ _ _ _ V H emit_ok). now rewrite bind_identity in IHe.
  - apply feed_ok; auto. apply gather_ok.
    specialize (IHe _ _ _ _ _ _ V H emit_ok). now rewrite bind_identity in IHe.
  - apply feed_ok; auto. apply ensure_ok.
    specialize (IHe _ _ _ _ _ _ V H emit_ok). now rewrite bind_identity in IHe.
  - destruct t0,x as [[|n]|xs]; try contradiction; try exact I; apply either_ok.
    + left. apply IHe1; auto.
    + right. apply IHe2; auto.
  - destruct t0; try exact I. apply (scale_ok (fst q)); [apply L; exact H|apply K].
  - destruct (nth_error ctx index) as [u|] eqn:E; [|exact I].
    destruct (lookup_has _ _ V _ _ E) as [y [Y T]]. unfold lookup. rewrite Y, bind_ret. now apply K.
  - destruct t0; try exact I. destruct (nth_error ctx index) as [[| |]|] eqn:E; try exact I.
    destruct (lookup_has _ _ V _ _ E) as [y [Y T]]. unfold addLocal. rewrite Y.
    destruct x,y; try contradiction. rewrite bind_ret. apply K. exact I.
  - rewrite bind_group. apply IHe1; auto. intros u y Y. eapply IHe2; auto.
  - destruct t0,x as [n|[|h xs]]; try contradiction; try exact I; apply either_ok.
    + left. apply IHe1; auto.
    + right. apply IHe2; auto.
  - destruct t0; try exact I. destruct (nth_error ctx index) as [[| |]|] eqn:E; try exact I.
    destruct (lookup_has _ _ V _ _ E) as [y [Y T]]. unfold consLocal. rewrite Y.
    destruct x,y; try contradiction. rewrite bind_ret. apply K. exact I.
Qed.
End Soundness.

Theorem stream_obligation q e : streamProof q e = true -> obligation q e.
Proof.
  intros P call L x H. eapply certified; [|exact P].
  pose proof (transfer_sound _ _ L e [] [] _ _ _ _ (Forall2_nil _) H emit_ok) as D.
  now rewrite bind_identity in D.
Qed.

Print Assumptions transfer_sound.
Print Assumptions stream_obligation.

(* No function extensionality. These comparisons quantify over all
   three possible input shapes and over arbitrary continuations. *)
Definition sameStream q e f := forall env x k,
  transfer q e env x k = transfer q f env x k.
Lemma feed_ext p k h : (forall t, k t = h t) -> feed p k = feed p h.
Proof. intro E. destruct p; simpl; auto. now rewrite E. Qed.
Lemma transfer_ext q e : forall env x k h,
  (forall t, k t = h t) -> transfer q e env x k = transfer q e env x h.
Proof.
  induction e; intros env x k h E; cbn [transfer]; try reflexivity;
    try apply E; try (apply feed_ext; exact E);
    try solve [apply IHe1; intro y; apply IHe2; auto];
    try solve [now rewrite (IHe1 _ _ _ _ E), (IHe2 _ _ _ _ E)];
    destruct x; try destruct (nth_error env index) as [[| |]|];
      try reflexivity; try apply E; try solve [now rewrite E];
      now rewrite (IHe1 _ _ _ _ E), (IHe2 _ _ _ _ E).
Qed.
Lemma together_assoc p r s :
  together (together p r) s = together p (together r s).
Proof.
  destruct p as [| |u a], r as [| |v b], s as [| |w c]; try reflexivity.
  cbn [together]. assert (H : join (join u v) w = join u (join v w))
    by (destruct u,v,w; reflexivity).
  rewrite H. unfold plus. cbn [lo hi]. rewrite Nat.add_assoc.
  destruct (hi a),(hi b),(hi c); cbn [lift2]; try reflexivity. now rewrite Nat.add_assoc.
Qed.
Lemma feed_emit p : feed p emit = p.
Proof.
  destruct p as [| |t [l [[|h]|]]]; try reflexivity;
    unfold feed, emit, scale, times, single; simpl; now rewrite !Nat.mul_1_r.
Qed.
Lemma once_twice p : once (once p) = once p.
Proof. destruct p as [| |t [[|l] [[|h]|]]]; reflexivity. Qed.
Lemma once_duplicate p : once (together p p) = once p.
Proof. destruct p as [| |[| |] [[|l] [[|h]|]]]; reflexivity. Qed.
Lemma ensure_twice p : ensureOne (ensureOne p) = ensureOne p.
Proof. destruct p; simpl; auto. destruct (subcount b single); reflexivity. Qed.
Lemma once_ensure p : once (ensureOne p) = ensureOne p.
Proof. destruct p; simpl; auto. destruct (subcount b single); reflexivity. Qed.
