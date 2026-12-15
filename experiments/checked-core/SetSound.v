(* Recover membership, not just the rounded public shape, from the
   universal consumer semantics. The test for a class relabels every
   answer. It never filters an answer or changes the demand. *)
Require Import Safety StreamBounds Review7Checks FilterCoherence.
Require Export SetAnswers.
From Coq Require Import List Arith Bool.
Import ListNotations.

Definition tagValue x v := Num (if atom_eq x (classify v) then 0 else 1).
Definition tagResult x v := ret (tagValue x v).
Lemma tag_class x v : mark x (classify v) = Exact (classify (tagValue x v)).
Proof. unfold mark,tagValue. destruct (atom_eq x (classify v)); reflexivity. Qed.
Lemma tags_ok x : consumer_ok (tabulate (fun y => Stream (mark x y) single)) (tagResult x).
Proof.
  intro v. rewrite entry,tag_class. pose proof (just (tagValue x v)) as H.
  unfold emit in H. now rewrite entry in H.
Qed.
Lemma tags_first x : scan_ok (fun y => Hit (mark x y) true) (tagResult x).
Proof. intro v. rewrite tag_class. reflexivity. Qed.
Definition supports p t :=
  describes (totalAs Exact p) t /\
  forall x, describes (totalAs (mark x) p) (bind t (tagResult x)).
Lemma marked_answers s t :
  (forall x, answers (hasClass (project (mark x) s)) (bind t (tagResult x))) ->
  answers (fun v => contains s (classify v) = true) t.
Proof.
  induction t; try exact (fun _ => I). intro H.
  assert (F : forall x, hasClass (project (mark x) s) (tagValue x v) /\
                answers (hasClass (project (mark x) s)) (bind t (tagResult x))) by exact H.
  split; [|apply IHt; intro x; apply F].
  apply detects. pose proof (proj1 (F (classify v))) as A.
  unfold hasClass, tagValue in A. destruct (atom_eq (classify v) (classify v)); [exact A|contradiction].
Qed.

Lemma member_model s v : contains s (classify v) = true ->
    models (pickSet Branch s Read) (ret v).
Proof.
  pose proof (models_read v) as V. destruct (classify v); parts s;
    intro T; try discriminate; cbn [pickSet pickPart];
    eauto 6 using models_branch.
Qed.
Lemma scaled_answers (P : value -> Prop) n t f d b :
    good Any n t -> answers P t ->
    (forall v, P v -> describes (Stream d b) (f v)) ->
    describes (Stream d (times n b)) (bind t f).
Proof.
  intros G A K. split.
  - eapply (times_good_on P); [exact G|exact A|intros v _ V; exact (proj1 (K v V))].
  - clear G. induction t; simpl in *; auto. destruct A as [V R].
    apply app_answers; [exact (proj2 (K v V))|auto].
Qed.
Lemma models_scale (P : value -> Prop) c n t :
    good Any n t -> answers P t -> (forall v, P v -> models c (ret v)) ->
    models (Scale n c) t.
Proof.
  intros G A M. split; intros k f K.
  - assert (D : forall v, P v -> describes (evalCircuit c k) (f v)).
    { intros v V. rewrite <- bind_ret. exact (proj1 (M _ V) k f K). }
    cbn [evalCircuit]. destruct (evalCircuit c k); [exact I| |eapply scaled_answers; eauto].
    apply (no_answers (Group Any) (times n zero)).
    + eapply scaled_answers; [exact G|exact A|intros; apply silent_stream; auto].
    + now rewrite times_zero.
  - eapply repeat_ok; [exact G|exact A|]. intros v V. rewrite <- bind_ret.
    exact (proj2 (M _ V) k f K).
Qed.
Lemma supports_deliver p t : supports p t -> models (deliver p) t.
Proof.
  intros [D H]. destruct p as [| |s n].
  - apply models_reject.
  - destruct D as [->| ->]; split; intros; [left|left|right|right]; reflexivity.
  - eapply models_scale; [exact (proj1 D)|apply marked_answers; intro x; exact (proj2 (H x))|].
    apply member_model.
Qed.
Lemma take_sound c t : models c t -> models (takeSet c) (first t).
Proof.
  intro M. apply supports_deliver. split.
  - rewrite first_project,head_as. now apply models_first.
  - intro x. rewrite first_project,head_as.
    pose proof (know_first _ _ (proj2 M _ _ (tags_first x))) as H.
    destruct t; exact H.
Qed.
Lemma assert_sound c t : models c t -> models (assertSet c) (check t).
Proof.
  intro M. apply supports_deliver. split.
  - rewrite assert_project,full_as. apply ensure_ok, models_full, M.
  - intro x. rewrite assert_project,full_as.
    pose proof (ensure_ok _ _ (proj1 M _ _ (tags_ok x))) as H.
    destruct t as [| | |v [| | |w r]]; exact H.
Qed.
Theorem set_sound q e call (L : legalFor q call) : forall env v,
  models (setCircuit q e (map classify env) (classify v)) (evalIn call env e v).
Proof.
  induction e; intros env v0; cbn [setCircuit compile evalIn]; try apply models_read;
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
  - apply take_sound; auto.
  - unfold collectRows. rewrite read_row. apply models_feed, gather_ok, models_full; auto.
  - apply assert_sound; auto.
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

Theorem set_typing_sound q G x e r : SetTyped q G x e r ->
  forall call, legalFor q call -> forall env v, Forall2 has G env -> has x v ->
    meets r (evalIn call env e v).
Proof.
  intros D call L env v V W. rewrite set_rules in D.
  assert (A : assigns G (map classify env)).
  { clear D. induction V; simpl; constructor; auto. now apply classify_spec. }
  apply claim_iff. eapply subsumption; [exact (D _ _ A (proj2 (classify_spec x v) W))|].
  apply models_full. exact (set_sound q e call L env v).
Qed.
Theorem set_recursion q G fixed e : Forall2 has G fixed ->
  SetTyped q G Number e q -> forall depth, legalFor q (runIn fixed depth e).
Proof.
  intros V D. induction depth; intros v W.
  - apply cut_good.
  - exact (set_typing_sound _ _ _ _ _ D _ IHdepth fixed v V W).
Qed.
Print Assumptions set_sound.
Print Assumptions set_typing_sound.
Print Assumptions set_recursion.
