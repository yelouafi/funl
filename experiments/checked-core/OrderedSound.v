(* A single denotation for the two observations of a circuit.
   A continuation may filter, fault, produce several answers or cut off. *)
Require Import Safety StreamBounds Review7Checks FilterCoherence OrderedAnswers.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Definition knows h s :=
  match h with
  | Unsafe => True
  | Miss => s = Done \/ s = Cut
  | Hit c sure => match s with
      | Wrong => False
      | Cut => True
      | Done => sure = false
      | Give v _ => hasClass c v
      end
  end.

Lemma know_first h s : knows h s -> describes (frontEffect h) (first s).
Proof.
  destruct h as [| |c []],s; cbn [knows frontEffect first]; try contradiction;
    try discriminate; try exact (fun _ => I); try (intros [E|E]; discriminate);
    try solve [simpl; auto using cut_good].
  all: unfold describes, good, counted, ret, single, optional; simpl; intuition lia.
Qed.
Lemma possible_l a b s : knows a s -> knows (possibilities a b) s.
Proof.
  destruct a as [| |c []], b as [| |d []],s; cbn [knows possibilities andb];
    try solve [intuition discriminate];
    unfold hasClass; intros; now apply merge_left.
Qed.
Lemma possible_r a b s : knows b s -> knows (possibilities a b) s.
Proof.
  destruct a as [| |c []], b as [| |d []],s; cbn [knows possibilities andb];
    try solve [intuition discriminate];
    unfold hasClass; intros; now apply merge_right.
Qed.
Lemma priority_ok a b s t :
  knows a s -> knows b t -> knows (priority a b) (append s t).
Proof.
  destruct a as [| |c []],s; cbn [knows priority append]; try solve [intuition discriminate].
  all: destruct b as [| |d []]; cbn [knows priority]; try solve [intuition discriminate].
  all: try solve [unfold hasClass; intros; now apply merge_left].
  all: destruct t; cbn [knows]; try solve [intuition discriminate];
    unfold hasClass; intros; now apply merge_right.
Qed.

Definition scan_ok (k : demand) (f : value -> trace) :=
  forall v, knows (k (classify v)) (f v).
Definition rangeFront c (k : demand) :=
  match c with
  | Exact x => k x
  | Group Number => possibilities (k Zero) (k Pos)
  | Group Tuple => possibilities (k Empty) (k Cons)
  | Group Any => possibilities (possibilities (k Zero) (k Pos))
                               (possibilities (k Empty) (k Cons))
  end.
Lemma range_ok c k f : scan_ok k f ->
  forall v, hasClass c v -> knows (rangeFront c k) (f v).
Proof.
  intros K v V. specialize (K v). unfold hasClass in V.
  destruct c as [a|[| |]]; cbn [rangeFront].
  { unfold belongs in V. now rewrite V in K. }
  all: destruct (classify v); try discriminate; eauto using possible_l, possible_r.
Qed.

(* Even with arbitrarily many inputs, the first answer must come
   from some individual invocation. If none can finish empty, a
   nonempty input cannot finish empty either. *)
Lemma repeat_ok h b s f (P : value -> Prop) :
  good Any b s -> answers P s ->
  (forall v, P v -> knows h (f v)) ->
  knows (repeatFront b h) (bind s f).
Proof.
  intros [S [L _]] A K. destruct h as [| |c sure]; [exact I| |].
  - clear L. induction s; cbn in *; try tauto.
    destruct A as [V R]. destruct S. destruct (K _ V) as [->| ->]; cbn; auto.
  - assert (H : knows (Hit c false) (bind s f)).
    { clear L. induction s; cbn in *; try tauto.
      destruct A as [V R]. destruct S. specialize (K _ V).
      destruct (f v); cbn in *; tauto. }
    cbn [repeatFront]. destruct ((1 <=? lo b) && sure) eqn:E; [|exact H].
    apply andb_true_iff in E as [B ->]. apply Nat.leb_le in B.
    destruct s; cbn in *; try tauto; [specialize (L I); lia|].
    specialize (K _ (proj1 A)). destruct (f v); cbn in *; intuition discriminate.
Qed.
Lemma scan_feed p s k f : describes p s -> scan_ok k f ->
  knows (scan (feedCircuit p) k) (bind s f).
Proof.
  destruct p as [| |c b]; [exact (fun _ _ => I)|intros [->| ->] _; simpl;auto|].
  intros [S A] K.
  replace (scan (feedCircuit (Stream c b)) k) with (repeatFront b (rangeFront c k))
    by (destruct c as [x|[| |]]; reflexivity).
  eapply repeat_ok; eauto using range_ok.
Qed.

Definition models c s :=
  (forall k f, consumer_ok k f -> describes (evalCircuit c k) (bind s f)) /\
  (forall k f, scan_ok k f -> knows (scan c k) (bind s f)).
Lemma models_full c s : models c s -> describes (evalCircuit c emit) s.
Proof. intros [A _]. specialize (A emit ret emit_ok). now rewrite bind_identity in A. Qed.
Lemma models_first c s : models c s -> describes (frontEffect (scan c firstRow)) (first s).
Proof.
  intros [_ A]. apply know_first. specialize (A firstRow ret (fun _ => eq_refl)).
  now rewrite bind_identity in A.
Qed.
Lemma models_feed p s : describes p s -> models (feedCircuit p) s.
Proof.
  intro H. split; intros k f K.
  - rewrite feed_correct. eapply feed_ok; eauto.
  - eapply scan_feed; eauto.
Qed.
Lemma models_read v : models (Read (classify v)) (ret v).
Proof. split; intros k f K; rewrite bind_ret; apply K. Qed.
Lemma models_stop : models Stop Done.
Proof. split; intros; now left. Qed.
Lemma models_reject s : models Reject s.
Proof. split; intros; exact I. Qed.
Lemma models_both a b s t : models a s -> models b t -> models (Both a b) (append s t).
Proof.
  intros [A B] [C D]. split; intros k f K; rewrite bind_choice; cbn [evalCircuit scan].
  - apply choice_ok; auto.
  - apply priority_ok; auto.
Qed.
Lemma models_branch a b s : models a s \/ models b s -> models (Branch a b) s.
Proof.
  intros [[A B]|[A B]]; split; intros k f K; cbn [evalCircuit scan].
  - eapply subsumption; [apply (proj1 (either_bounds _ _))|auto].
  - apply possible_l; auto.
  - eapply subsumption; [apply (proj2 (either_bounds _ _))|auto].
  - apply possible_r; auto.
Qed.
Lemma models_wire a b s f : models a s -> (forall v, models (b (classify v)) (f v)) ->
  models (wire a b) (bind s f).
Proof.
  intros [A B] C. split; intros k g K; rewrite bind_group.
  - rewrite wire_correct. apply A. intro v. rewrite read_row. now apply (proj1 (C v)).
  - rewrite scan_wire. apply B. intro v. now apply (proj2 (C v)).
Qed.

Theorem ordered_sound q e call (L : legalFor q call) : forall env v,
  models (ordered q e (map classify env) (classify v)) (evalIn call env e v).
Proof.
  induction e; intros env v0; cbn [ordered compile evalIn]; try apply models_read;
    try apply models_stop.
  - destruct v0 as [[|n]|[|a xs]]; try apply models_stop.
    + exact (models_read (Num 0)).
    + exact (models_read (Num (S n))).
  - destruct v0 as [[|n]|[|a xs]]; try apply models_reject.
    + exact (models_read (Num 1)).
    + exact (models_read (Num (S (S n)))).
  - destruct v0 as [n|[|a r]]; [destruct n; apply models_reject|apply models_stop|].
    apply (models_feed (Stream (Group Number) nonempty)), each_ok.
  - apply models_both; auto.
  - apply models_wire; auto.
  - unfold firstCircuit. apply models_feed, models_first; auto.
  - unfold collectRows. rewrite read_row. apply models_feed, gather_ok, models_full; auto.
  - unfold collectRows. rewrite read_row. apply models_feed, ensure_ok, models_full; auto.
  - destruct v0 as [[|n]|xs]; [exact (IHe1 env (Num 0))| |destruct xs; apply models_reject].
    apply models_branch. pose proof (IHe2 env (Num n)) as S. destruct n; [left|right]; exact S.
  - destruct v0 as [[|n]|xs]; [| |destruct xs; apply models_reject]; apply models_feed, reply_ok, L; exact I.
  - unfold lookup. rewrite nth_error_map.
    destruct (nth_error env index); simpl; auto using models_read, models_reject.
  - unfold addLocal. rewrite nth_error_map.
    destruct v0 as [n|xs], (nth_error env index) as [[m|ms]|];
      try destruct n; try destruct m; try destruct xs; try destruct ms; try apply models_reject;
      match goal with |- models _ (ret ?w) => exact (models_read w) end.
  - unfold bindRows. apply models_wire; auto. intro w. apply (IHe2 (w::env)).
  - destruct v0 as [n|[|a r]]; [destruct n; apply models_reject|exact (IHe1 env (Tup []))|].
    pose proof (IHe2 (Num a::env) (Tup r)) as S.
    apply models_branch. destruct a; [left|right]; apply models_branch;
      destruct r; [left|right|left|right]; exact S.
  - unfold consLocal. rewrite nth_error_map.
    destruct v0 as [n|xs], (nth_error env index) as [[m|ms]|];
      try destruct n; try destruct m; try destruct xs; try destruct ms; try apply models_reject;
      match goal with |- models _ (ret ?w) => exact (models_read w) end.
Qed.

Theorem ordered_typing_sound q G x e r : OrderedTyped q G x e r ->
  forall call, legalFor q call -> forall env v, Forall2 has G env -> has x v ->
    meets r (evalIn call env e v).
Proof.
  intros D call L env v V W.
  assert (A : assigns G (map classify env)).
  { clear D. induction V; simpl; constructor; auto. now apply classify_spec. }
  apply claim_iff. eapply subsumption; [exact (D _ _ A (proj2 (classify_spec x v) W))|].
  apply models_full. exact (ordered_sound q e call L env v).
Qed.
Theorem ordered_recursion q G fixed e : Forall2 has G fixed ->
  OrderedTyped q G Number e q -> forall depth, legalFor q (runIn fixed depth e).
Proof.
  intros V D. induction depth; intros v W.
  - apply cut_good.
  - exact (ordered_typing_sound _ _ _ _ _ D _ IHdepth fixed v V W).
Qed.
Print Assumptions ordered_sound.
Print Assumptions ordered_typing_sound.
Print Assumptions ordered_recursion.
