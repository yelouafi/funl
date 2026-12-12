Require Import Core Termination.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

(* k answers suffice even if a later part of the search is still Cut.
   Safety is checked separately, as in the termination proof. *)
Definition reaches k s := finished s \/ k <= size s.

Lemma append_reaches k s t :
  reaches k s -> reaches k t -> reaches k (append s t).
Proof.
  revert k. induction s; intros k S T; unfold reaches in *; simpl in *; try tauto.
  destruct k; [right; lia|].
  destruct (IHs k) as [F|L]; [intuition lia|intuition lia|left; exact F|right; lia].
Qed.

(* A guard is an answer that reaches the surrounding consumer. Answers
   consumed by a filter, collection or assertion cannot guard recursion. *)
Inductive phase := Exhaust | Before | After.
Definition advance p := match p with Before => After | _ => p end.
Definition emits e :=
  match e with Input | Lit _ | Inc | Var _ | AddVar _ | ConsVar _ => true | _ => false end.

Fixpoint guarded p e :=
  match e with
  | Self => match p with After => true | _ => false end
  | Or a b =>
      guarded p a && guarded (if emits a then advance p else p) b
  | Cases _ z r | TupleCases _ z r => guarded p z && guarded p r
  | Then a b | LetIn a b => guarded Exhaust a && guarded p b
  | One a => guarded p a
  | All a | AssertOne a => guarded Exhaust a
  | _ => true
  end.

(* Before needs one answer more than the recursive assumption supplies.
   After needs only the remainder. Exhaust allows no recursive calls. *)
Definition demand k p s :=
  match p with
  | Exhaust => finished s
  | Before => reaches (S k) s
  | After => reaches k s
  end.

Lemma terminal k p s : finished s -> demand k p s.
Proof. destruct p; simpl; unfold reaches; auto. Qed.
Lemma demand_append k p s t :
  demand k p s -> demand k p t -> demand k p (append s t).
Proof. destruct p; simpl; auto using append_finished, append_reaches. Qed.
Lemma demand_bind k p s f :
  finished s -> (forall v, demand k p (f v)) -> demand k p (bind s f).
Proof.
  induction s; simpl; intros F K; try contradiction; try (apply terminal; exact I).
  apply demand_append; auto.
Qed.

Lemma head_emits e : emits e = true -> forall call env x,
  evalIn call env e x = Wrong \/ exists y, evalIn call env e x = ret y.
Proof.
  destruct e; simpl; try discriminate; intros H call env x; eauto.
  - destruct x; eauto.
  - unfold lookup. destruct (nth_error env index); eauto.
  - unfold addLocal. destruct x, (nth_error env index) as [[|]|]; eauto.
  - unfold consLocal. destruct x, (nth_error env index) as [[|]|]; eauto.
Qed.

Lemma advance_sound k p s t :
  (s = Wrong \/ exists y, s = ret y) ->
  demand k (advance p) t -> demand k p (append s t).
Proof.
  intros [E | [y E]]; subst.
  - intro. apply terminal. exact I.
  - destruct p; simpl; unfold reaches; simpl; intuition lia.
Qed.

Lemma guarded_sound k call
  (calls : forall y, reaches k (call y)) :
  forall e p env x, guarded p e = true -> demand k p (evalIn call env e x).
Proof.
  induction e; intros p0 env x G; simpl in *;
    try apply andb_true_iff in G as [A B];
    try (apply terminal; exact I).
  - apply terminal. destruct x; exact I.
  - apply terminal. destruct x; exact I.
  - apply terminal. destruct x; simpl; auto using items_finished.
  - destruct (emits e1) eqn:E.
    + apply advance_sound; [apply head_emits; exact E|]. apply IHe2; exact B.
    + apply demand_append; auto.
  - apply demand_bind; [exact (IHe1 Exhaust env x A)|auto].
  - specialize (IHe p0 env x G). destruct p0; simpl in *.
    + apply first_finished; exact IHe.
    + unfold reaches in *. destruct (evalIn call env e x); simpl in *; intuition lia.
    + unfold reaches in *. destruct (evalIn call env e x); simpl in *; intuition lia.
  - apply terminal, collect_finished. exact (IHe Exhaust env x G).
  - apply terminal, check_finished. exact (IHe Exhaust env x G).
  - destruct x as [[|n]|]; [auto|auto|apply terminal; exact I].
  - destruct p0; try discriminate. apply calls.
  - apply terminal. unfold lookup. destruct (nth_error env index); exact I.
  - apply terminal. unfold addLocal. destruct x, (nth_error env index) as [[|]|]; exact I.
  - apply demand_bind; [exact (IHe1 Exhaust env x A)|auto].
  - destruct x as [|[|h tail]]; [apply terminal; exact I|auto|auto].
  - apply terminal. unfold consLocal. destruct x, (nth_error env index) as [[|]|]; exact I.
Qed.

Lemma prefix_depthIn fixed body : guarded Before body = true ->
  forall k x, reaches k (runIn fixed k body x).
Proof.
  intros G k. induction k; intro x.
  - right; simpl; auto.
  - exact (guarded_sound k (runIn fixed k body) IHk body Before fixed x G).
Qed.

Definition productiveIn d q ctx body :=
  acceptsIn d q ctx body && (descends (compileSizes ctx body) || guarded Before body).
Definition productive d q body := productiveIn d q [] body.

Theorem productivityIn d q ctx fixed body : Forall2 has ctx fixed ->
  productiveIn d q ctx body = true ->
  forall x, has d x -> forall k, exists n,
    complete (runIn fixed n body x) \/ k <= size (runIn fixed n body x).
Proof.
  unfold productiveIn. rewrite andb_true_iff, orb_true_iff. intros V [A [D|G]] x H k.
  - exists (S (rank x)). left. apply (terminationIn d q ctx fixed); auto.
    unfold totalIn; rewrite A, D; reflexivity.
  - exists k. destruct (prefix_depthIn fixed body G k x) as [F|P]; [left|right; exact P].
    apply (safe_finished (fst q)); [exact (proj1 (soundIn d q ctx fixed body V A k x H))|exact F].
Qed.

Theorem productivity d q body : productive d q body = true ->
  forall x, has d x -> forall k, exists n,
    complete (run n body x) \/ k <= size (run n body x).
Proof. apply (productivityIn d q [] [] body). constructor. Qed.

(* Requesting one more answer than the cap forces exhaustion. *)
Theorem bounded_productive_endsIn d t l h ctx fixed body : Forall2 has ctx fixed ->
  productiveIn d (t, B l (Some h)) ctx body = true ->
  forall x, has d x -> exists n, complete (runIn fixed n body x).
Proof.
  intros V P x H.
  destruct (productivityIn _ _ _ _ _ V P x H (S h)) as [n [C|N]]; [eauto|].
  apply andb_true_iff in P as [A _].
  destruct (soundIn _ _ _ _ _ V A n x H) as [_ [_ U]]. simpl in U. lia.
Qed.

Theorem bounded_productive_ends d t l h body :
  productive d (t, B l (Some h)) body = true ->
  forall x, has d x -> exists n, complete (run n body x).
Proof. apply (bounded_productive_endsIn d t l h [] [] body). constructor. Qed.
Print Assumptions productivity.
Print Assumptions bounded_productive_ends.

Corollary total_productive d q body :
  total d q body = true -> productive d q body = true.
Proof.
  unfold total, totalIn, productive, productiveIn. rewrite !andb_true_iff, orb_true_iff. tauto.
Qed.

(* Productivity realises the lower bound even without exhaustion. *)
Theorem productive_lowerIn d t b ctx fixed body : Forall2 has ctx fixed ->
  productiveIn d (t,b) ctx body = true ->
  forall x, has d x -> exists n, lo b <= size (runIn fixed n body x).
Proof.
  intros V P x H. destruct (productivityIn _ _ _ _ _ V P x H (lo b)) as [n [C|K]]; exists n; auto.
  apply andb_true_iff in P as [A _]. destruct (soundIn _ _ _ _ _ V A n x H) as [_ [L _]]. exact (L C).
Qed.

Theorem productive_lower d t b body : productive d (t,b) body = true ->
  forall x, has d x -> exists n, lo b <= size (run n body x).
Proof. apply (productive_lowerIn d t b [] [] body). constructor. Qed.
Print Assumptions productive_lower.

(* On the guarded route, depth only depends on the requested count. *)
Theorem guarded_cap d t l h ctx fixed body : Forall2 has ctx fixed ->
  acceptsIn d (t,B l (Some h)) ctx body = true -> guarded Before body = true ->
  forall x, has d x -> forall n, h < n -> complete (runIn fixed n body x).
Proof.
  intros V A G x H n N.
  destruct (soundIn _ _ _ _ _ V A n x H) as [S0 [_ U]]. simpl in U.
  destruct (prefix_depthIn fixed body G n x) as [F|K]; [eapply safe_finished; eauto|lia].
Qed.

(* A depth bound for either route to productivity, with fixed arguments. *)
Theorem bounded_depth d t l h ctx fixed body : Forall2 has ctx fixed ->
  productiveIn d (t, B l (Some h)) ctx body = true ->
  forall x, has d x -> forall n, rank x < n -> h < n ->
    complete (runIn fixed n body x).
Proof.
  intros V P x H n R N.
  unfold productiveIn in P. rewrite andb_true_iff, orb_true_iff in P.
  destruct P as [A [D|G]].
  - apply (terminationIn d (t,B l (Some h)) ctx); auto.
    unfold totalIn. rewrite A,D. reflexivity.
  - eapply guarded_cap; eauto.
Qed.
Print Assumptions guarded_cap.
Print Assumptions bounded_depth.
