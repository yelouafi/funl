(* A sufficient, decidable test for exhaustion. We track the origin of
   variables independently of their shapes so the check can compose with
   the existing safety theorem. *)
Require Import Core Erasure.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

(* Wrong is terminal. Only the conjunction with sound rules out faults.
   Keeping this lemma independent of typing simplifies the call rule. *)
Fixpoint finished s : Prop :=
  match s with Cut => False | Give _ r => finished r | _ => True end.

Lemma safe_finished t s : safe t s -> finished s -> complete s.
Proof. induction s; simpl; intuition. Qed.
Lemma items_finished xs : finished (items xs).
Proof. induction xs; simpl; auto. Qed.
Lemma first_finished s : finished s -> finished (first s).
Proof. destruct s; simpl; auto. Qed.
Lemma check_finished s : finished s -> finished (check s).
Proof. destruct s; simpl; auto. destruct s; simpl; auto. Qed.
Lemma collect_finished s : finished s -> finished (collect s).
Proof.
  induction s; simpl; auto. intro H. specialize (IHs H).
  destruct v; simpl; auto. destruct (collect s); simpl in *; auto.
  destruct v; simpl; auto.
Qed.
Lemma append_finished s t :
  finished s -> finished t -> finished (append s t).
Proof. induction s; simpl; auto. Qed.

Definition rank v := match v with Num n => n | Tup xs => length xs end.
Inductive origin := Smaller | NoLarger | Unknown.
Definition related root o v :=
  match o with
  | Smaller => rank v < root
  | NoLarger => rank v <= root
  | Unknown => True
  end.

Definition predecessor o :=
  match o with Unknown => Unknown | _ => Smaller end.
Lemma pred_related n r o : related r o (Num (S n)) ->
  related r (predecessor o) (Num n).
Proof. destruct o; simpl; intuition lia. Qed.

Lemma tail_related h tail r o : related r o (Tup (h :: tail)) ->
  related r (predecessor o) (Tup tail).
Proof. destruct o; simpl; intuition lia. Qed.

(* Only direct references preserve a size fact across a bind. In
   particular Inc must forget it, even inside a predecessor arm. *)
Definition source (ctx : list origin) current e :=
  match e with
  | Input => current
  | Var i => nth i ctx Unknown
  | _ => Unknown
  end.

Fixpoint decreasing ctx current e :=
  match e with
  | Self => match current with Smaller => true | _ => false end
  | Cases _ z p =>
      decreasing ctx current z && decreasing ctx (predecessor current) p
  | TupleCases _ z p =>
      (* Only the tail is smaller. A head can be any natural number. *)
      decreasing ctx current z && decreasing (Unknown :: ctx) (predecessor current) p
  | Or a b => decreasing ctx current a && decreasing ctx current b
  | Then a b => decreasing ctx current a && decreasing ctx (source ctx current a) b
  | LetIn a b =>
      decreasing ctx current a && decreasing (source ctx current a :: ctx) current b
  | One a | All a | AssertOne a => decreasing ctx current a
  | _ => true
  end.

Fixpoint answers (P : value -> Prop) s : Prop :=
  match s with Give v r => P v /\ answers P r | _ => True end.

Lemma source_sound root ctx env o e x call :
  Forall2 (related root) ctx env -> related root o x ->
  answers (related root (source ctx o e)) (evalIn call env e x).
Proof.
  intros V R.
  assert (U : forall s, answers (related root Unknown) s).
  { induction s; simpl; auto. }
  destruct e; try apply U.
  - simpl; auto.
  - simpl. unfold lookup. clear R. revert index.
    induction V; intros [|i]; simpl; auto.
Qed.

Lemma bind_finished P s k :
  finished s -> answers P s ->
  (forall v, P v -> finished (k v)) -> finished (bind s k).
Proof.
  induction s; simpl; auto. intros F [V R] K. apply append_finished; auto.
Qed.

Lemma decreasing_sound root call
  (calls : forall y, rank y < root -> finished (call y)) :
  forall e ctx env o x, decreasing ctx o e = true ->
  Forall2 (related root) ctx env -> related root o x ->
  finished (evalIn call env e x).
Proof.
  induction e; intros ctx env o x D V R; simpl in *;
    try apply andb_true_iff in D as [A B]; try exact I.
  - destruct x; exact I.
  - destruct x; exact I.
  - destruct x; simpl; auto using items_finished.
  - apply append_finished; [eapply IHe1|eapply IHe2]; eauto.
  - eapply bind_finished.
    + eapply IHe1; eauto.
    + exact (source_sound root ctx env o e1 x call V R).
    + intros y Y. eapply IHe2; eauto.
  - apply first_finished. eapply IHe; eauto.
  - apply collect_finished. eapply IHe; eauto.
  - apply check_finished. eapply IHe; eauto.
  - destruct x as [[|n]|]; [eapply IHe1|eapply IHe2|exact I]; eauto using pred_related.
  - destruct o; try discriminate. apply calls; exact R.
  - unfold lookup. destruct (nth_error env index); exact I.
  - unfold addLocal. destruct x, (nth_error env index) as [[|]|]; exact I.
  - eapply bind_finished.
    + eapply IHe1; eauto.
    + exact (source_sound root ctx env o e1 x call V R).
    + intros y Y. eapply IHe2; [exact B|constructor; eauto|exact R].
  - destruct x as [|[|h tail]]; [exact I|eapply IHe1; eauto|].
    eapply IHe2; [exact B|constructor; [exact I|exact V]|].
    apply (tail_related h); exact R.
  - unfold consLocal. destruct x, (nth_error env index) as [[|]|]; exact I.
Qed.

(* Fixed arguments have no size relation to the changing input. *)
Definition initial (ctx : list shape) := repeat Unknown (length ctx).
Definition totalIn d q ctx body :=
  acceptsIn d q ctx body && decreasing (initial ctx) NoLarger body.
Definition total d q body := totalIn d q [] body.

Lemma decreases_finishIn ctx fixed body : Forall2 has ctx fixed ->
  decreasing (initial ctx) NoLarger body = true ->
  forall n x, rank x < n -> finished (runIn fixed n body x).
Proof.
  intros V D n. induction n; intros x X; [lia|].
  simpl. eapply (decreasing_sound (rank x)).
  - intros y Y. apply IHn. lia.
  - exact D.
  - clear IHn D. induction V; simpl; constructor; [exact I|assumption].
  - simpl; lia.
Qed.

Theorem terminationIn d q ctx fixed body : Forall2 has ctx fixed ->
  totalIn d q ctx body = true ->
  forall x n, has d x -> rank x < n -> complete (runIn fixed n body x).
Proof.
  unfold totalIn. rewrite andb_true_iff. intros V [A D] x n H N.
  apply (safe_finished (fst q)).
  - exact (proj1 (soundIn d q ctx fixed body V A n x H)).
  - exact (decreases_finishIn ctx fixed body V D n x N).
Qed.

Theorem termination d q body : total d q body = true ->
  forall x n, has d x -> rank x < n -> complete (run n body x).
Proof. apply (terminationIn d q [] [] body). constructor. Qed.

Theorem total_erasure d q body : total d q body = true ->
  forall x n, has d x -> rank x < n ->
  run n body x = run n (erase body) x.
Proof.
  intros T x n H N. apply (completed_erasure d q); auto.
  - apply andb_true_iff in T. tauto.
  - exact (termination d q body T x n H N).
Qed.
Print Assumptions termination.
Print Assumptions total_erasure.

(* A total declaration supplies the lower bound without a completion premise. *)
Corollary total_count d t b body : total d (t,b) body = true ->
  forall x n, has d x -> rank x < n ->
    lo b <= size (run n body x) /\ capped (hi b) (size (run n body x)).
Proof.
  intros T x n H N. pose proof (termination _ _ _ T x n H N) as C.
  apply andb_true_iff in T as [A _].
  destruct (sound _ _ _ A n x H) as [_ [L U]]. split; [exact (L C)|exact U].
Qed.
