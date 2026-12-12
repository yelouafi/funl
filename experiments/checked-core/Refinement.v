(* Count refinements for structurally terminating definitions.
   Check each node first, then narrow its result. In particular the
   obligation for AssertOne is on its operand, never on its own output. *)
Require Import Core Erasure Termination.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Definition meet a b :=
  B (Nat.max (lo a) (lo b))
    (match hi a, hi b with
     | Some i, Some j => Some (Nat.min i j)
     | Some i, None => Some i
     | None, u => u
     end).
Lemma meet_count a b s : counted a s -> counted b s -> counted (meet a b) s.
Proof.
  intros [L U] [M W]. unfold counted, meet. simpl. split.
  - intro C. specialize (L C). specialize (M C). lia.
  - destruct (hi a), (hi b); simpl in *; intuition lia.
Qed.

Definition narrow (p : option spec) b :=
  match p with Some (t,a) => Some (t, meet a b) | None => None end.
Lemma narrow_sound p b t c s :
  narrow p b = Some (t,c) -> counted b s ->
  (forall a, p = Some (t,a) -> good t a s) -> good t c s.
Proof.
  destruct p as [[u a]|]; [|discriminate].
  intros E C G. inversion E; subst. destruct (G _ eq_refl) as [V A].
  split; [exact V|now apply meet_count].
Qed.

Section Local.
Variable domain : shape.
Variable declared : spec.
Variable root : nat.
Variable f : curve.

(* The contexts for shapes and gaps are aligned with the same stack.
   The left child determines the size fact available on the right of a
   bind. A tuple arm gains an untracked head and a smaller input. *)
Fixpoint refine (gs : list gap) g e (ctx : list shape) t : option spec :=
  let node := inferNode domain declared ctx e t in
  let here := refine gs g in
  let raw :=
    match e with
    | Or a b => node (here a) (here b)
    | Then a b => node (here a) (refine gs (output (analyze gs g a)) b)
    | LetIn a b => node (here a) (refine (output (analyze gs g a) :: gs) g b)
    | Cases _ z p => node (here z) (refine gs (down g) p)
    | TupleCases _ z p => node (here z) (refine (Untracked :: gs) (down g) p)
    | One a | All a | AssertOne a => node (here a) noChild
    | _ => node noChild noChild
    end in
  narrow raw (step (analyze gs g e) f root).

Variable call : value -> trace.
Hypothesis counts : forall v, rank v < root ->
  finished (call v) /\ counted (f (rank v)) (call v).
Hypothesis calls : forall v, rank v < root -> has domain v -> meets declared (call v).

Lemma refine_sound e : forall gs g ctx env t u c x,
  descends (analyze gs g e) = true ->
  Forall2 (tracks root) gs env -> tracks root g x ->
  Forall2 has ctx env -> has t x ->
  refine gs g e ctx t = Some (u,c) -> good u c (evalIn call env e x).
Proof.
  induction e; intros gs g ctx env t0 u c x D V R W H I;
    cbn [refine] in I.
  all:
    eapply narrow_sound; [exact I|exact (proj2 (proj2 (analyze_sound _ _ _ counts _ _ _ _ _ D V R)))|];
    clear I; intros b0 I;
    (* Atoms other than Self ignore the recursive interpretation. *)
    try (match goal with
         | |- good _ _ (evalIn _ _ ?term _) =>
           exact (infer_sound domain declared (fun _ => Cut) (fun _ _ => cut_good _ _)
             term ctx env t0 u b0 x W I H)
         end);
    simpl in D, I; cbn [evalIn]; try apply andb_true_iff in D as [D1 D2].
  - destruct (refine gs g e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (refine gs g e2 ctx t0) as [[w b]|] eqn:B; inversion I; subst.
    apply plus_good.
    + apply (widen_shape v); [destruct v,w; reflexivity|eapply IHe1; eauto].
    + apply (widen_shape w); [destruct v,w; reflexivity|eapply IHe2; eauto].
  - destruct (refine gs g e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (refine gs (output (analyze gs g e1)) e2 ctx v) as [[w b]|] eqn:B;
      inversion I; subst.
    eapply times_good_on.
    + exact (IHe1 _ _ _ _ _ _ _ _ D1 V R W H A).
    + exact (proj1 (proj2 (analyze_sound _ _ _ counts _ _ _ _ _ D1 V R))).
    + intros y Y Z. eapply IHe2; eauto.
  - destruct (refine gs g e ctx t0) as [[v a]|] eqn:A; inversion I; subst.
    apply first_good. eapply IHe; eauto.
  - destruct (refine gs g e ctx t0) as [[[| |] a]|] eqn:A; inversion I; subst.
    apply collect_good. exact (proj1 (IHe _ _ _ _ _ _ _ _ D V R W H A)).
  - destruct (refine gs g e ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single) eqn:S; inversion I; subst.
    apply check_good. apply (widen u u a single); [|eapply IHe; eauto].
    unfold fits; simpl. rewrite S. destruct u; reflexivity.
  - destruct (refine gs g e1 ctx Number) as [[v a]|] eqn:A; try discriminate.
    destruct (refine gs (down g) e2 ctx Number) as [[w b]|] eqn:B; try discriminate.
    destruct (subtype t0 Number && fits (v,a) q && fits (w,b) q) eqn:F; inversion I; subst.
    rewrite !andb_true_iff in F. destruct F as [[T L] M].
    pose proof (sub_has _ _ _ T H) as N.
    destruct x as [[|n]|]; try contradiction.
    + eapply widen; [exact L|eapply IHe1; eauto].
    + eapply widen; [exact M|]. eapply IHe2 with (t:=Number); [exact D2|exact V| |exact W|exact Logic.I|exact B].
      apply down_ok. exact R.
  - destruct (subtype t0 domain) eqn:T; try discriminate. injection I as E.
    pose proof (calls x (strict_lt _ _ _ D R) (sub_has _ _ _ T H)) as C.
    rewrite E in C. exact C.
  - destruct (refine gs g e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (refine (output (analyze gs g e1) :: gs) g e2 (v :: ctx) t0)
      as [[w b]|] eqn:B; inversion I; subst.
    eapply times_good_on.
    + exact (IHe1 _ _ _ _ _ _ _ _ D1 V R W H A).
    + exact (proj1 (proj2 (analyze_sound _ _ _ counts _ _ _ _ _ D1 V R))).
    + intros y Y Z. eapply IHe2; [exact D2|constructor; eauto|exact R|constructor; eauto|exact H|exact B].
  - destruct (refine gs g e1 ctx Tuple) as [[v a]|] eqn:A; try discriminate.
    destruct (refine (Untracked :: gs) (down g) e2 (Number :: ctx) Tuple)
      as [[w b]|] eqn:B; try discriminate.
    destruct (subtype t0 Tuple && fits (v,a) q && fits (w,b) q) eqn:F; inversion I; subst.
    rewrite !andb_true_iff in F. destruct F as [[T L] M].
    pose proof (sub_has _ _ _ T H) as N.
    destruct x as [|[|h xs]]; try contradiction.
    + eapply widen; [exact L|eapply IHe1; eauto].
    + eapply widen; [exact M|]. eapply IHe2 with (t:=Tuple); [exact D2| | | |exact Logic.I|exact B].
      * constructor; [exact Logic.I|exact V].
      * apply down_ok. exact R.
      * constructor; [exact Logic.I|exact W].
Qed.
End Local.

(* A row is a local proof obligation. It may assume the declaration
   at every strictly smaller rank, so a single row cannot certify a run. *)
Definition row d q ctx body r :=
  let a := compileSizes ctx body in
  descends a && valid q && wellFormed body &&
  match refine d q r (tabulate a r) (repeat Untracked (length ctx))
               (Exact 0) body ctx d with
  | Some p => fits p q
  | None => false
  end.

(* Reuse any ordinary totality proof. Otherwise the executable check
   must cover the whole initial segment, including the base case. *)
Definition verifyThrough d q ctx body r :=
  if totalIn d q ctx body then true
  else forallb (row d q ctx body) (seq 0 (S r)).
Definition Certified d q ctx body :=
  totalIn d q ctx body = true \/ forall r, row d q ctx body r = true.

Definition combinedCounts (q : spec) ctx body : curve :=
  fun r => meet (snd q) (indexCounts (compileSizes ctx body) r).
Definition checkedCount d q ctx body r :=
  if verifyThrough d q ctx body r then Some (combinedCounts q ctx body r) else None.

Lemma rows_through d q ctx body r :
  verifyThrough d q ctx body r = true <->
  totalIn d q ctx body = true \/
  (forall i, i <= r -> row d q ctx body i = true).
Proof.
  unfold verifyThrough. destruct (totalIn d q ctx body); [tauto|].
  rewrite forallb_forall. split.
  - intro F. right. intros i H. apply F. apply in_seq. lia.
  - intros [T|F]; [discriminate|]. intros i H. apply F. apply in_seq in H. lia.
Qed.

Lemma certified_through d q ctx body :
  Certified d q ctx body <-> forall r, verifyThrough d q ctx body r = true.
Proof.
  split.
  - intros [T|F] r; apply rows_through; auto.
  - intros H. unfold Certified. destruct (totalIn d q ctx body) eqn:T; auto.
    right. intro r. destruct (proj1 (rows_through _ _ _ _ _) (H r)) as [G|G].
    + congruence.
    + apply G. lia.
Qed.

(* At sufficient depth the recursive hypothesis gives safety and
   declared bounds. The table gives counts independently, even for
   ill-shaped calls. Only their conjunction can justify an assertion. *)
Lemma rows_sound d q ctx fixed body (V : Forall2 has ctx fixed) :
  forall n x, rank x < n -> has d x ->
  (forall i, i <= rank x -> row d q ctx body i = true) ->
  meets q (runIn fixed n body x).
Proof.
  induction n as [|n IH]; intros x N X Rows; [lia|].
  pose proof (Rows (rank x) (Nat.le_refl _)) as A.
  unfold row in A. rewrite !andb_true_iff in A. destruct A as [[[D _] _] F].
  set (a := compileSizes ctx body) in *.
  assert (C : forall v, rank v < rank x -> finished (runIn fixed n body v) /\
    counted (tabulate a (rank x) (rank v)) (runIn fixed n body v)).
  { intros v L. unfold a. rewrite (tabulate_correct ctx body D _ _ L).
    destruct (iteration_sound _ _ _ V D n v ltac:(lia)) as [K B].
    rewrite (index_stable ctx body D (rank v) n ltac:(lia)), (index_correct ctx body D) in B.
    auto. }
  assert (T : forall v, rank v < rank x -> has d v -> meets q (runIn fixed n body v)).
  { intros v L Y. apply IH; [lia|exact Y|]. intros i I. apply Rows. lia. }
  assert (E : Forall2 (tracks (rank x)) (repeat Untracked (length ctx)) fixed).
  { clear -V. induction V; simpl; constructor; [exact I|assumption]. }
  destruct (refine d q (rank x) (tabulate a (rank x)) (repeat Untracked (length ctx))
              (Exact 0) body ctx d) as [[u b]|] eqn:B; try discriminate.
  unfold meets. apply (widen u (fst q) b (snd q)); [destruct q; exact F|].
  exact (refine_sound _ _ _ _ _ C T body _ _ _ _ _ _ _ _ D E (Nat.add_0_r _) V X B).
Qed.

Lemma good_prefix t b s r : extendsTrace s r -> good t b r -> good t b s.
Proof.
  intros E [H C]. split.
  - clear C. induction E; simpl in *; intuition.
  - eapply counted_prefix; eauto.
Qed.

Theorem verified_sound d q ctx fixed body r :
  Forall2 has ctx fixed -> verifyThrough d q ctx body r = true ->
  forall x n, has d x -> rank x <= r ->
    good (fst q) (combinedCounts q ctx body (rank x)) (runIn fixed n body x) /\
    (rank x < n -> complete (runIn fixed n body x)).
Proof.
  intros V H x n X R. apply rows_through in H.
  assert (D : descends (compileSizes ctx body) = true).
  { destruct H as [T|F].
    - apply andb_true_iff in T. tauto.
    - specialize (F _ R). unfold row in F. rewrite !andb_true_iff in F. tauto. }
  set (k := S (rank x)).
  assert (G : meets q (runIn fixed k body x)).
  { destruct H as [T|F].
    - apply andb_true_iff in T as [A _]. exact (soundIn _ _ _ _ _ V A k x X).
    - eapply rows_sound; [exact V|unfold k; lia|exact X|]. intros i I. apply F. lia. }
  destruct G as [S0 M].
  destruct (iteration_sound _ _ _ V D k x (Nat.lt_succ_diag_r _)) as [F B].
  rewrite (index_stable ctx body D _ k (Nat.lt_succ_diag_r _)) in B.
  pose proof (safe_finished _ _ S0 F) as C.
  assert (P : good (fst q) (combinedCounts q ctx body (rank x)) (runIn fixed k body x)).
  { split; [exact S0|now apply meet_count]. }
  destruct (le_dec k n) as [L|L].
  - rewrite <- (complete_final _ _ C (more_fuel_leIn fixed body k n x L)). auto.
  - split; [eapply good_prefix; [|exact P]; apply more_fuel_leIn; lia|unfold k in L; lia].
Qed.

Corollary certified_sound d q ctx fixed body :
  Forall2 has ctx fixed -> Certified d q ctx body ->
  forall x n, has d x ->
    good (fst q) (combinedCounts q ctx body (rank x)) (runIn fixed n body x) /\
    (rank x < n -> complete (runIn fixed n body x)).
Proof.
  intros V C x n X. pose proof (proj1 (certified_through _ _ _ _) C) as H.
  exact (verified_sound _ _ _ _ _ _ V (H (rank x)) x n X (Nat.le_refl _)).
Qed.
Print Assumptions verified_sound.
Print Assumptions certified_sound.

Lemma meet_spec a b s :
  counted (meet a b) s <-> counted a s /\ counted b s.
Proof.
  split; [|intros [A B]; now apply meet_count].
  unfold counted, meet. simpl. destruct (hi a), (hi b); simpl; intuition lia.
Qed.

Corollary verified_declaration d q ctx fixed body r :
  Forall2 has ctx fixed -> verifyThrough d q ctx body r = true ->
  forall x n, has d x -> rank x <= r -> meets q (runIn fixed n body x).
Proof.
  intros V E x n X L.
  destruct (verified_sound _ _ _ _ _ _ V E x n X L) as [[S0 C] _].
  apply meet_spec in C. split; tauto.
Qed.

Theorem checked_count_sound d q ctx fixed body r b :
  Forall2 has ctx fixed -> checkedCount d q ctx body r = Some b ->
  forall x n, has d x -> rank x = r ->
  good (fst q) b (runIn fixed n body x) /\
  (r < n -> complete (runIn fixed n body x)).
Proof.
  intros V. unfold checkedCount. destruct (verifyThrough d q ctx body r) eqn:E;
    intros H x n X R; inversion H; subst.
  exact (verified_sound _ _ _ _ _ _ V E x n X (Nat.le_refl _)).
Qed.

(* This assertion observes a call from outside. AssertOne inside a
   recursive definition is covered separately by refine_sound. *)
Corollary external_assertion d q ctx fixed body r :
  Forall2 has ctx fixed -> checkedCount d q ctx body r = Some single ->
  forall x n, has d x -> rank x = r ->
    good (fst q) single (check (runIn fixed n body x)).
Proof.
  intros V E x n X R. apply check_good.
  exact (proj1 (checked_count_sound _ _ _ _ _ _ _ V E x n X R)).
Qed.
Print Assumptions verified_declaration.
Print Assumptions checked_count_sound.
Print Assumptions external_assertion.

(* The refined certificate justifies the same observational guarantees
   as an ordinary totality proof, including erasure on completed runs. *)
Theorem verified_erasure d q ctx fixed body r :
  Forall2 has ctx fixed -> verifyThrough d q ctx body r = true ->
  forall x n, has d x -> rank x <= r ->
    extendsTrace (runIn fixed n body x) (runIn fixed n (erase body) x) /\
    (rank x < n -> runIn fixed n body x = runIn fixed n (erase body) x).
Proof.
  intros V E x n X L.
  destruct (verified_sound _ _ _ _ _ _ V E x n X L) as [[S0 _] C].
  pose proof (safe_erasure _ _ _ _ _ S0) as U. split; [exact U|].
  intro N. exact (complete_final _ _ (C N) U).
Qed.
Print Assumptions verified_erasure.

(* Every domain contains a value of every rank. Hence even without a
   supplied input we can rule out an empty intersection in a successful
   count query. This says nothing about unreachable internal branches. *)
Lemma inhabit_rank d r : exists x, has d x /\ rank x = r.
Proof.
  destruct d.
  - exists (Num r). split; [exact I|reflexivity].
  - exists (Tup (repeat 0 r)). simpl. now rewrite repeat_length.
  - exists (Num r). split; [exact I|reflexivity].
Qed.
Lemma inhabit_fixed ctx : exists env, Forall2 has ctx env.
Proof.
  induction ctx as [|d ctx [env H]].
  - exists []. constructor.
  - destruct (inhabit_rank d 0) as [x [V _]]. exists (x :: env). now constructor.
Qed.
Theorem checked_count_consistent d q ctx body r b :
  checkedCount d q ctx body r = Some b -> capped (hi b) (lo b).
Proof.
  intro E. destruct (inhabit_fixed ctx) as [env V].
  destruct (inhabit_rank d r) as [x [X R]].
  destruct (checked_count_sound _ _ _ _ _ _ _ V E x (S r) X R) as [[_ [L U]] C].
  specialize (L (C (Nat.lt_succ_diag_r _))). destruct (hi b); simpl in *; auto; lia.
Qed.
Print Assumptions checked_count_consistent.
