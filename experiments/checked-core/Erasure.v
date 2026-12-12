(* Adapted from the proof appendix of REVIEW.md at a095ef1.
   Assertion erasure refines a search. It need not preserve termination. *)
Require Import Core.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
#[local] Hint Constructors extendsTrace : core.

Fixpoint erase e :=
  match e with
  | Or a b => Or (erase a) (erase b)
  | Then a b => Then (erase a) (erase b)
  | One a => One (erase a)
  | All a => All (erase a)
  | AssertOne a => erase a
  | Cases q z p => Cases q (erase z) (erase p)
  | LetIn a b => LetIn (erase a) (erase b)
  | TupleCases q z p => TupleCases q (erase z) (erase p)
  | other => other
  end.

Lemma erase_wf e : wellFormed (erase e) = wellFormed e.
Proof. induction e; simpl; congruence. Qed.

(* Separate the semantic argument from the particular checker. Erasing
   an assertion can change a fault. Compare only answers and exhaustion
   here, then recover the full observation order using safety below.
   This auxiliary relation does not change evaluation or extendsTrace. *)
Inductive preserves : trace -> trace -> Prop :=
  | keep_done : preserves Done Done
  | keep_cut t : preserves Cut t
  | allow_fault t : preserves Wrong t
  | keep_answer v s t : preserves s t -> preserves (Give v s) (Give v t).
#[local] Hint Constructors preserves : core.

Lemma preserves_refl s : preserves s s.
Proof. induction s; auto. Qed.
Lemma preserves_append s t r q :
  preserves s t -> preserves r q -> preserves (append s r) (append t q).
Proof. intros H K. induction H; simpl; auto. Qed.
Lemma preserves_bind s t k h :
  preserves s t -> (forall v, preserves (k v) (h v)) ->
  preserves (bind s k) (bind t h).
Proof. intros H K. induction H; simpl; auto using preserves_append. Qed.
Lemma preserves_collect s t :
  preserves s t -> preserves (collect s) (collect t).
Proof.
  intro H. induction H; simpl; auto using preserves_refl.
  destruct v; [|auto]. destruct IHpreserves; simpl; auto.
  destruct v; auto using preserves_refl.
Qed.
Lemma preserves_first s t : preserves s t -> preserves (first s) (first t).
Proof. intro H. destruct H; simpl; auto using preserves_refl. Qed.
Lemma preserves_check s t : preserves s t -> preserves (check s) t.
Proof. intro H. destruct H; simpl; auto. destruct H; simpl; unfold ret; auto. Qed.

Lemma erase_sem f g (calls : forall v, preserves (f v) (g v)) :
  forall e env x, preserves (evalIn f env e x) (evalIn g env (erase e) x).
Proof.
  induction e; intros env x; simpl; auto using preserves_refl,
    preserves_append, preserves_bind, preserves_first, preserves_collect, preserves_check.
  - destruct x as [[|n]|]; auto.
  - destruct x as [|[|h tail]]; auto.
Qed.
Lemma safe_preserves u s t : safe u s -> preserves s t -> extendsTrace s t.
Proof. intros S H. induction H; simpl in *; intuition. Qed.

Theorem safe_erasure u fixed body n x :
  safe u (runIn fixed n body x) ->
  extendsTrace (runIn fixed n body x) (runIn fixed n (erase body) x).
Proof.
  intro S. eapply safe_preserves; [exact S|].
  clear S. revert x. induction n; intro x; simpl; auto using erase_sem.
Qed.

Theorem erasureIn domain declared ctx fixed body :
  Forall2 has ctx fixed -> acceptsIn domain declared ctx body = true ->
  forall n x, has domain x -> extendsTrace (runIn fixed n body x) (runIn fixed n (erase body) x).
Proof.
  intros V A n x H. eapply safe_erasure. exact (proj1 (soundIn _ _ _ _ _ V A n x H)).
Qed.

Theorem erasure domain declared body : accepts domain declared body = true ->
  forall n x, has domain x -> extendsTrace (run n body x) (run n (erase body) x).
Proof. apply (erasureIn domain declared [] [] body). constructor. Qed.
Print Assumptions erasure.

(* The extension is strict, and erasure fails for rejected bodies. *)
Example strict x : run 3 (erase (AssertOne (Or Input (Then Self (Fail Number))))) x = Give x Cut.
Proof. reflexivity. Qed.
Example rejected_not_erasable :
  run 1 (AssertOne FilterNum) (Tup []) = Wrong /\ run 1 (erase (AssertOne FilterNum)) (Tup []) = Done.
Proof. split; reflexivity. Qed.

(* Is the erased body still accepted at the same signature? subcount is monotone under the rules. *)
Lemma subcount_refl a : subcount a a = true.
Proof. unfold subcount. rewrite Nat.leb_refl. destruct (hi a); auto. apply Nat.leb_refl. Qed.
Lemma subcount_trans a b c : subcount a b = true -> subcount b c = true -> subcount a c = true.
Proof.
  unfold subcount. rewrite !andb_true_iff, !Nat.leb_le. intros [L U] [L' U']. split; [lia|].
  destruct (hi a), (hi b), (hi c); try discriminate; auto.
  apply Nat.leb_le in U, U'. apply Nat.leb_le. lia.
Qed.
Lemma plus_sub a a' b b' : subcount a' a = true -> subcount b' b = true -> subcount (plus a' b') (plus a b) = true.
Proof.
  unfold subcount, plus; simpl. rewrite !andb_true_iff, !Nat.leb_le. intros [L U] [L' U']. split; [lia|].
  destruct (hi a), (hi a'), (hi b), (hi b'); simpl; try discriminate; auto.
  apply Nat.leb_le in U, U'. apply Nat.leb_le. lia.
Qed.
Lemma times_sub a a' b b' : subcount a' a = true -> subcount b' b = true -> subcount (times a' b') (times a b) = true.
Proof.
  unfold subcount, times; simpl. rewrite !andb_true_iff, !Nat.leb_le. intros [L U] [L' U']. split; [apply Nat.mul_le_mono; assumption|].
  destruct (hi a) as [[|n]|], (hi a') as [[|n']|],
           (hi b) as [[|m]|], (hi b') as [[|m']|];
    try discriminate; try reflexivity;
    try apply Nat.leb_le in U; try apply Nat.leb_le in U';
    simpl; try reflexivity; try (apply Nat.leb_le); nia.
Qed.
Lemma take1_sub a a' : subcount a' a = true -> subcount (take1 a') (take1 a) = true.
Proof.
  unfold subcount, take1; cbn [lo hi]. rewrite !andb_true_iff, !Nat.leb_le. intros [L U]. split; [lia|].
  destruct (hi a) as [[|n]|], (hi a') as [[|m]|]; try discriminate; reflexivity.
Qed.
Lemma fits_sub u a a' q : subcount a' a = true -> fits (u,a) q = true -> fits (u,a') q = true.
Proof.
  unfold fits; simpl. rewrite !andb_true_iff. intros S [T C]. split; auto. eapply subcount_trans; eauto.
Qed.

Lemma erase_infer domain declared : forall e ctx t0 u c, inferIn domain declared ctx e t0 = Some (u,c) ->
  exists c', inferIn domain declared ctx (erase e) t0 = Some (u,c') /\ subcount c' c = true.
Proof.
  induction e; intros ctx t0 u c I; simpl in *; try solve [eexists; split; [eassumption|apply subcount_refl]].
  - destruct (inferIn domain declared ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn domain declared ctx e2 t0) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 _ _ _ _ A) as [a' [E1 S1]]. destruct (IHe2 _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply plus_sub; auto].
  - destruct (inferIn domain declared ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn domain declared ctx e2 v) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 _ _ _ _ A) as [a' [E1 S1]]. destruct (IHe2 _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply times_sub; auto].
  - destruct (inferIn domain declared ctx e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (IHe _ _ _ _ A) as [a' [E1 S1]]. rewrite E1. inversion I; subst.
    eexists; split; [reflexivity|apply take1_sub; auto].
  - destruct (inferIn domain declared ctx e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (IHe _ _ _ _ A) as [a' [E1 S1]]. rewrite E1.
    destruct v; inversion I; subst. eexists; split; [reflexivity|apply subcount_refl].
  - destruct (inferIn domain declared ctx e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single) eqn:S; inversion I; subst.
    destruct (IHe _ _ _ _ A) as [a' [E1 S1]]. exists a'. split; auto. eapply subcount_trans; eauto.
  - destruct (inferIn domain declared ctx e1 Number) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn domain declared ctx e2 Number) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 _ _ _ _ A) as [a' [E1 S1]]. destruct (IHe2 _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2.
    destruct (subtype t0 Number && fits (v,a) q && fits (w,b) q) eqn:B0; inversion I; subst.
    rewrite !andb_true_iff in B0. destruct B0 as [[T F] G].
    rewrite T, (fits_sub _ _ _ _ S1 F), (fits_sub _ _ _ _ S2 G). simpl.
    eexists; split; [reflexivity|apply subcount_refl].
  - destruct (inferIn domain declared ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn domain declared (v :: ctx) e2 t0) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 _ _ _ _ A) as [a' [E1 S1]]. destruct (IHe2 _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply times_sub; auto].
  - destruct (inferIn domain declared ctx e1 Tuple) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn domain declared (Number :: ctx) e2 Tuple) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 _ _ _ _ A) as [a' [E1 S1]]. destruct (IHe2 _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2.
    destruct (subtype t0 Tuple && fits (v,a) q && fits (w,b) q) eqn:B0; inversion I; subst.
    rewrite !andb_true_iff in B0. destruct B0 as [[T F] G].
    rewrite T, (fits_sub _ _ _ _ S1 F), (fits_sub _ _ _ _ S2 G). simpl.
    eexists; split; [reflexivity|apply subcount_refl].
Qed.

Theorem erase_acceptsIn domain declared ctx body :
  acceptsIn domain declared ctx body = true -> acceptsIn domain declared ctx (erase body) = true.
Proof.
  unfold acceptsIn. rewrite erase_wf.
  rewrite !andb_true_iff. intros [W A]. split; [exact W|].
  destruct (inferIn domain declared ctx body domain) as [[u c]|] eqn:E; try discriminate.
  destruct (erase_infer _ _ _ _ _ _ _ E) as [c' [E' S]]. rewrite E'.
  destruct declared. eapply fits_sub; eauto.
Qed.

Theorem erase_accepts domain declared body :
  accepts domain declared body = true -> accepts domain declared (erase body) = true.
Proof. apply erase_acceptsIn. Qed.
Print Assumptions erase_accepts.

(* Self here repeats the assertion itself. A check outside sees two answers. *)
Example outside x : check (run 2 (Or Input Self) x) = Wrong.
Proof. reflexivity. Qed.
Example limit_never_wrong n x : run n (AssertOne (Or Input Self)) x = Cut.
Proof. revert x. induction n; intro x; [reflexivity|].
  change (check (Give x (run n (AssertOne (Or Input Self)) x)) = Cut).
  rewrite IHn. reflexivity. Qed.

(* An inconsistent declaration is now rejected even for Self. *)
Lemma empty_rejected dom rng l h body :
  h < l -> accepts dom (rng, B l (Some h)) body = false.
Proof. intro H. unfold accepts, acceptsIn, valid. simpl. apply Nat.leb_gt in H. rewrite H. reflexivity. Qed.

(* Finding 5 *)
Lemma ext_trans a b c : extendsTrace a b -> extendsTrace b c -> extendsTrace a c.
Proof. intro H. revert c. induction H; intros c K; inversion K; subst; constructor; auto. Qed.
Theorem more_fuel_leIn fixed body n m x :
  n <= m -> extendsTrace (runIn fixed n body x) (runIn fixed m body x).
Proof. induction 1; [apply stable|]. eapply ext_trans; [eassumption|apply more_fuelIn]. Qed.
Theorem more_fuel_le body n m x : n <= m -> extendsTrace (run n body x) (run m body x).
Proof. apply more_fuel_leIn. Qed.
(* complete traces are final *)
Lemma complete_final s t : complete s -> extendsTrace s t -> s = t.
Proof. intros C H. induction H; simpl in *; try contradiction; auto. f_equal; auto. Qed.
Import Examples.
Lemma count_all n m : S n <= m -> run m countUp (Num n) = ret (Num n).
Proof. intro H. pose proof (more_fuel_le countUp (S n) m (Num n) H) as E.
  rewrite count_exact in E. symmetry. apply complete_final; [simpl; auto|exact E]. Qed.

Lemma map_all xs m : 1 <= m ->
  run m incrementAll (Tup xs) = ret (Tup (map S xs)).
Proof. intro H. pose proof (more_fuel_le incrementAll 1 m (Tup xs) H) as E.
  rewrite map_exact in E. symmetry. apply complete_final; [simpl; auto|exact E]. Qed.

Theorem completed_erasure d q b n x :
  accepts d q b = true -> has d x -> complete (run n b x) ->
  run n b x = run n (erase b) x.
Proof. intros A X C. apply complete_final; [exact C|exact (erasure d q b A n x X)]. Qed.
