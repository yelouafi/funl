(* Comparison with both earlier entry points. All results here are
   syntactic and hold even when an internal interval is empty. *)
Require Import Core Erasure Termination Refinement Branching.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Lemma meet_left a b : subcount (meet a b) a = true.
Proof.
  unfold meet, subcount. cbn [lo hi]. rewrite andb_true_iff, Nat.leb_le.
  split; [lia|]. destruct (hi a), (hi b); auto; apply Nat.leb_le; lia.
Qed.

Lemma narrow_preserves p b u c :
  (exists z, p = Some (u,z) /\ subcount z c = true) ->
  exists z, narrow p b = Some (u,z) /\ subcount z c = true.
Proof.
  intros [z [-> H]]. eexists; split; [reflexivity|].
  eapply subcount_trans; [apply meet_left|exact H].
Qed.

(* Adapted from erase_infer in Erasure.v. This purely syntactic
   monotonicity result does not need any assumptions about the table. *)
Lemma refinement_preserves domain declared r f :
  forall e gs g ctx t0 u c, inferIn domain declared ctx e t0 = Some (u,c) ->
  exists c', refine domain declared r f gs g e ctx t0 = Some (u,c') /\ subcount c' c = true.
Proof.
  induction e; intros gs g ctx t0 u c I; cbn [refine]; apply narrow_preserves;
    simpl in *; try solve [eexists; split; [eassumption|apply subcount_refl]].
  - destruct (inferIn domain declared ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn domain declared ctx e2 t0) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 gs g _ _ _ _ A) as [a' [E1 S1]].
    destruct (IHe2 gs g _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply plus_sub; auto].
  - destruct (inferIn domain declared ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn domain declared ctx e2 v) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 gs g _ _ _ _ A) as [a' [E1 S1]].
    destruct (IHe2 gs (output (analyze gs g e1)) _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply times_sub; auto].
  - destruct (inferIn domain declared ctx e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (IHe gs g _ _ _ _ A) as [a' [E1 S1]]. rewrite E1. inversion I; subst.
    eexists; split; [reflexivity|apply take1_sub; auto].
  - destruct (inferIn domain declared ctx e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (IHe gs g _ _ _ _ A) as [a' [E1 S1]]. rewrite E1.
    destruct v; inversion I; subst. eexists; split; [reflexivity|apply subcount_refl].
  - destruct (inferIn domain declared ctx e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single) eqn:S; inversion I; subst.
    destruct (IHe gs g _ _ _ _ A) as [a' [E1 S1]].
    rewrite E1, (subcount_trans _ _ _ S1 S). eexists; split; [reflexivity|apply subcount_refl].
  - destruct (inferIn domain declared ctx e1 Number) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn domain declared ctx e2 Number) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 gs g _ _ _ _ A) as [a' [E1 S1]].
    destruct (IHe2 gs (down g) _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2.
    destruct (subtype t0 Number && fits (v,a) q && fits (w,b) q) eqn:B0; inversion I; subst.
    rewrite !andb_true_iff in B0. destruct B0 as [[T F] G].
    rewrite T, (fits_sub _ _ _ _ S1 F), (fits_sub _ _ _ _ S2 G). simpl.
    eexists; split; [reflexivity|apply subcount_refl].
  - destruct (inferIn domain declared ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn domain declared (v :: ctx) e2 t0) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 gs g _ _ _ _ A) as [a' [E1 S1]].
    destruct (IHe2 (output (analyze gs g e1) :: gs) g _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply times_sub; auto].
  - destruct (inferIn domain declared ctx e1 Tuple) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn domain declared (Number :: ctx) e2 Tuple) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 gs g _ _ _ _ A) as [a' [E1 S1]].
    destruct (IHe2 (Untracked :: gs) (down g) _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2.
    destruct (subtype t0 Tuple && fits (v,a) q && fits (w,b) q) eqn:B0; inversion I; subst.
    rewrite !andb_true_iff in B0. destruct B0 as [[T F] G].
    rewrite T, (fits_sub _ _ _ _ S1 F), (fits_sub _ _ _ _ S2 G). simpl.
    eexists; split; [reflexivity|apply subcount_refl].
Qed.

Theorem total_every_row d q ctx body :
  totalIn d q ctx body = true -> forall r, row d q ctx body r = true.
Proof.
  unfold totalIn, acceptsIn. rewrite !andb_true_iff. intros [[[V W] A] D] r.
  unfold row. rewrite D,V,W. cbn [andb].
  destruct (inferIn d q ctx body d) as [[u c]|] eqn:H; try discriminate.
  destruct (refinement_preserves d q r (tabulate (compileSizes ctx body) r)
    body (repeat Untracked (length ctx)) (Exact 0) _ _ _ _ H) as [b [R S]].
  rewrite R. exact (fits_sub _ _ _ _ S A).
Qed.

Corollary exactly_rows d q ctx body :
  Certified d q ctx body <-> forall r, row d q ctx body r = true.
Proof. split; [intros [T|H]; [apply total_every_row; exact T|exact H]|intros H; right; exact H]. Qed.

Lemma meet_right a b : subcount (meet a b) b = true.
Proof.
  unfold meet, subcount. cbn [lo hi]. rewrite andb_true_iff, Nat.leb_le.
  split; [lia|]. destruct (hi a), (hi b); auto; apply Nat.leb_le; lia.
Qed.
Lemma sub_meet a b c : subcount a b = true -> subcount a c = true ->
  subcount a (meet b c) = true.
Proof.
  unfold meet, subcount. cbn [lo hi]. rewrite !andb_true_iff, !Nat.leb_le.
  destruct (hi a), (hi b), (hi c); intuition; try discriminate;
    repeat rewrite Nat.leb_le in *; lia.
Qed.
Lemma hull_left a b : subcount a (hull a b) = true.
Proof.
  unfold hull, subcount. simpl. rewrite andb_true_iff, Nat.leb_le.
  split; [lia|]. destruct (hi a), (hi b); auto; apply Nat.leb_le; lia.
Qed.
Lemma hull_right a b : subcount b (hull a b) = true.
Proof.
  unfold hull, subcount. simpl. rewrite andb_true_iff, Nat.leb_le.
  split; [lia|]. destruct (hi a), (hi b); auto; apply Nat.leb_le; lia.
Qed.
Lemma hull_sub a b c : subcount a c = true -> subcount b c = true ->
  subcount (hull a b) c = true.
Proof.
  unfold hull, subcount. simpl. rewrite !andb_true_iff, !Nat.leb_le.
  destruct (hi a), (hi b), (hi c); cbn [lift2]; intuition; try discriminate;
    repeat rewrite Nat.leb_le in *; lia.
Qed.
Lemma hull_mono a b c d : subcount a c = true -> subcount b d = true ->
  subcount (hull a b) (hull c d) = true.
Proof.
  intros A B. apply hull_sub.
  - eapply subcount_trans; [exact A|apply hull_left].
  - eapply subcount_trans; [exact B|apply hull_right].
Qed.
Definition tighter (f h : curve) := forall i, subcount (f i) (h i) = true.
Lemma gap_sub g f h r : tighter f h ->
  subcount (atGap g f r) (atGap g h r) = true.
Proof.
  intro H. destruct g; simpl; try apply subcount_refl;
    destruct (d <=? r); try apply subcount_refl; try apply H.
  induction (r - d); simpl; [apply H|apply hull_mono; auto].
Qed.

Lemma arm_sub q z a u c :
  (forall v b, z = Some (v,b) -> subcount b a = true) ->
  arm q z = Some (u,c) -> subcount c a = true.
Proof.
  destruct z as [[v b]|]; try discriminate. unfold arm.
  destruct (fits (v,b) q); try discriminate. intros H E. inversion E; subst; eauto.
Qed.
Lemma choose_sub q root g empty z p a b u c :
  (forall v i, z = Some (v,i) -> subcount i a = true) ->
  (forall v i, p = Some (v,i) -> subcount i b = true) ->
  choose (live root (localGap empty root g)) q z p = Some (u,c) -> subcount c (branch g root a b) = true.
Proof.
  intros A B. pose proof (arm_sub q z a) as Z. pose proof (arm_sub q p b) as P.
  destruct g; simpl.
  { destruct (root =? d); eauto. }
  all: destruct empty; simpl; try rewrite Nat.eqb_refl;
    try destruct (root <=? d); cbn [choose];
    try solve [intro E; eapply subcount_trans; [exact (Z _ _ A E)|apply hull_left]].
  all: destruct (arm q z) as [[v i]|], (arm q p) as [[w j]|]; try discriminate;
    intro E; inversion E; subst; apply hull_mono; eauto.
Qed.

Lemma elements_sub empty r g :
  subcount (elements (localGap empty r g) r) (elements g r) = true.
Proof.
  destruct g, empty; try apply subcount_refl; simpl; rewrite Nat.sub_diag; reflexivity.
Qed.
Lemma call_sub empty r g f h : tighter f h ->
  subcount (callBound empty r g f) (atGap g h r) = true.
Proof.
  intro H. unfold callBound. destruct (empty && (0 <? r)); [eapply subcount_trans; [apply meet_left|]|]; now apply gap_sub.
Qed.

(* In the new pass the child results already imply the old raw bound.
   There is no need to recompute the raw curve at every parent. *)
Lemma inspect_bound d q r f h (H : tighter f h) e : forall gs g empty ctx t u c,
  inspect d q r f gs g empty e ctx t = Some (u,c) ->
  subcount c (step (analyze gs g e) h r) = true.
Proof.
  induction e; intros gs g empty ctx t0 u c E; simpl in E |- *;
    try solve [inversion E; subst; apply subcount_refl].
  - destruct t0; inversion E; reflexivity.
  - destruct (subtype t0 Number); inversion E; reflexivity.
  - destruct (subtype t0 Tuple); inversion E; subst; apply elements_sub.
  - destruct (inspect d q r f gs g empty e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inspect d q r f gs g empty e2 ctx t0) as [[w b]|] eqn:B; inversion E; subst.
    apply plus_sub; eauto.
  - destruct (inspect d q r f gs g empty e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inspect d q r f gs (output (analyze gs g e1)) false e2 ctx v)
      as [[w b]|] eqn:B; inversion E; subst. apply times_sub; eauto.
  - destruct (inspect d q r f gs g empty e ctx t0) as [[v a]|] eqn:A; inversion E; subst.
    apply take1_sub; eauto.
  - destruct (inspect d q r f gs g empty e ctx t0) as [[[| |] a]|]; inversion E; reflexivity.
  - destruct (inspect d q r f gs g empty e ctx t0) as [[v a]|]; try discriminate.
    destruct (subcount a single) eqn:S; inversion E; subst. exact S.
  - destruct (subtype t0 Number); try discriminate. eapply choose_sub; eauto.
  - destruct (subtype t0 d); try discriminate. destruct q. inversion E; subst.
    eapply subcount_trans; [apply meet_right|now apply call_sub].
  - destruct (nth_error ctx index); inversion E; reflexivity.
  - destruct t0, (nth_error ctx index) as [[| |]|]; inversion E; reflexivity.
  - destruct (inspect d q r f gs g empty e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inspect d q r f (output (analyze gs g e1)::gs) g empty e2 (v::ctx) t0)
      as [[w b]|] eqn:B; inversion E; subst. apply times_sub; eauto.
  - destruct (subtype t0 Tuple); try discriminate. eapply choose_sub; eauto.
  - destruct t0, (nth_error ctx index) as [[| |]|]; inversion E; reflexivity.
Qed.

Definition improves (old new : option spec) := forall u c,
  old = Some (u,c) -> exists b, new = Some (u,b) /\ subcount b c = true.

Lemma improves_self p : improves p p.
Proof. intros u c E. exists c. auto using subcount_refl. Qed.

Lemma include_raw d q r f h e gs g empty ctx t p : tighter f h ->
  improves p (inspect d q r f gs g empty e ctx t) ->
  improves (narrow p (step (analyze gs g e) h r)) (inspect d q r f gs g empty e ctx t).
Proof.
  intros H J u c E. destruct p as [[v a]|]; try discriminate.
  inversion E; subst. destruct (J _ _ eq_refl) as [b [B S]].
  exists b. split; [assumption|]. apply sub_meet; [exact S|].
  eapply inspect_bound; eauto.
Qed.

Lemma choose_fits w q v a u b :
  fits (v,a) q = true -> fits (u,b) q = true ->
  improves (Some q) (choose w q (Some (v,a)) (Some (u,b))).
Proof.
  intros F G t c E. inversion E; subst.
  pose proof F as A. pose proof G as B.
  apply andb_true_iff in A. apply andb_true_iff in B.
  destruct w; unfold choose, arm; rewrite ?F, ?G; simpl;
    eexists; split; [reflexivity|exact (proj2 A)|reflexivity|exact (proj2 B)|
                     reflexivity|apply hull_sub; tauto].
Qed.

Theorem inspect_preserves d decl r f h (H : tighter f h) e : forall gs g empty ctx t,
  improves (refine d decl r h gs g e ctx t) (inspect d decl r f gs g empty e ctx t).
Proof.
  induction e; intros gs g empty ctx t0; cbn [refine]; apply include_raw; try exact H.
  all: cbn [inspect inferNode]; try apply improves_self; intros u c I.
  - destruct (subtype t0 Tuple); inversion I; subst.
    eexists; split; [reflexivity|]. unfold subcount, many; simpl.
    destruct (hi (elements (localGap empty r g) r)); reflexivity.
  - destruct (refine d decl r h gs g e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (refine d decl r h gs g e2 ctx t0) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 gs g empty _ _ _ _ A) as [a' [E1 S1]].
    destruct (IHe2 gs g empty _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply plus_sub; auto].
  - destruct (refine d decl r h gs g e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (refine d decl r h gs (output (analyze gs g e1)) e2 ctx v) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 gs g empty _ _ _ _ A) as [a' [E1 S1]].
    destruct (IHe2 gs (output (analyze gs g e1)) false _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply times_sub; auto].
  - destruct (refine d decl r h gs g e ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (IHe gs g empty _ _ _ _ A) as [a' [E1 S1]]. rewrite E1. inversion I; subst.
    eexists; split; [reflexivity|apply take1_sub; auto].
  - destruct (refine d decl r h gs g e ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (IHe gs g empty _ _ _ _ A) as [a' [E1 S1]]. rewrite E1.
    destruct v; inversion I; subst. eexists; split; [reflexivity|apply subcount_refl].
  - destruct (refine d decl r h gs g e ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single) eqn:S; inversion I; subst.
    destruct (IHe gs g empty _ _ _ _ A) as [a' [E1 S1]].
    rewrite E1, (subcount_trans _ _ _ S1 S). exists a'. split; [reflexivity|eapply subcount_trans; eauto].
  - destruct (refine d decl r h gs g e1 ctx Number) as [[v a]|] eqn:A; try discriminate.
    destruct (refine d decl r h gs (down g) e2 ctx Number) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 gs g true _ _ _ _ A) as [a' [E1 S1]].
    destruct (IHe2 gs (down g) false _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2.
    destruct (subtype t0 Number && fits (v,a) q && fits (w,b) q) eqn:B0; inversion I; subst.
    rewrite !andb_true_iff in B0. destruct B0 as [[T F] G].
    rewrite T. exact (choose_fits _ _ _ _ _ _ (fits_sub _ _ _ _ S1 F) (fits_sub _ _ _ _ S2 G) _ _ eq_refl).
  - destruct (subtype t0 d); try discriminate. inversion I; subst.
    eexists; split; [reflexivity|apply meet_left].
  - destruct (refine d decl r h gs g e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (refine d decl r h (output (analyze gs g e1) :: gs) g e2 (v :: ctx) t0) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 gs g empty _ _ _ _ A) as [a' [E1 S1]].
    destruct (IHe2 (output (analyze gs g e1) :: gs) g empty _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply times_sub; auto].
  - destruct (refine d decl r h gs g e1 ctx Tuple) as [[v a]|] eqn:A; try discriminate.
    destruct (refine d decl r h (Untracked :: gs) (down g) e2 (Number :: ctx) Tuple) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 gs g true _ _ _ _ A) as [a' [E1 S1]].
    destruct (IHe2 (Untracked :: gs) (down g) false _ _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2.
    destruct (subtype t0 Tuple && fits (v,a) q && fits (w,b) q) eqn:B0; inversion I; subst.
    rewrite !andb_true_iff in B0. destruct B0 as [[T F] G].
    rewrite T. exact (choose_fits _ _ _ _ _ _ (fits_sub _ _ _ _ S1 F) (fits_sub _ _ _ _ S2 G) _ _ eq_refl).
Qed.
Lemma row_preserved d q ctx body r f :
  tighter f (tabulate (compileSizes ctx body) r) ->
  row d q ctx body r = true ->
  exists b, checkRank d q ctx body r f = Some b /\
    subcount b (combinedCounts q ctx body r) = true.
Proof.
  intros H. unfold row, checkRank.
  rewrite !andb_true_iff. intros [[[D V] W] F].
  rewrite (every_path true r body _ _ false D (or_intror W)), V. cbn [andb].
  destruct (refine d q r (tabulate (compileSizes ctx body) r)
    (repeat Untracked (length ctx)) (Exact 0) body ctx d) as [[u a]|] eqn:E; try discriminate.
  destruct (inspect_preserves _ _ _ _ _ H _ _ _ false _ _ _ _ E) as [b [B U]].
  pose proof (fits_sub _ _ _ _ U F) as G. rewrite B, G. exists b. split; [reflexivity|].
  apply sub_meet.
  - apply andb_true_iff in G. exact (proj2 G).
  - eapply inspect_bound; eauto.
Qed.

Lemma build_preserved d q ctx body r :
  (forall i, i < r -> row d q ctx body i = true) ->
  exists f, build d q ctx body r = Some f /\ tighter f (tabulate (compileSizes ctx body) r).
Proof.
  induction r as [|r IH]; intro A.
  - eexists. split; [reflexivity|intro; apply subcount_refl].
  - destruct (IH ltac:(intros; apply A; lia)) as [f [F H]].
    destruct (row_preserved _ _ _ _ _ _ H (A r (Nat.lt_succ_diag_r _))) as [b [B U]].
    cbn [build]. rewrite F, B. eexists. split; [reflexivity|].
    intro i. unfold extend. cbn [tabulate]. destruct (i =? r).
    + eapply subcount_trans; [exact U|apply meet_right].
    + apply H.
Qed.

Theorem verifyThrough_preserved d q ctx body r :
  verifyThrough d q ctx body r = true ->
  exists b, countAt d q ctx body r = Some b /\ subcount b (combinedCounts q ctx body r) = true.
Proof.
  intro V. apply rows_through in V.
  assert (A : forall i, i <= r -> row d q ctx body i = true).
  { destruct V as [T|H]; [intros; now apply total_every_row|assumption]. }
  destruct (build_preserved d q ctx body r ltac:(intros; apply A; lia)) as [f [F H]].
  unfold countAt. rewrite F. apply row_preserved; auto.
Qed.

Corollary checkedCount_preserved d q ctx body r c :
  checkedCount d q ctx body r = Some c ->
  exists b, countAt d q ctx body r = Some b /\ subcount b c = true.
Proof.
  unfold checkedCount. destruct (verifyThrough d q ctx body r) eqn:H; try discriminate.
  intro E. inversion E; subst. now apply verifyThrough_preserved.
Qed.

Corollary certified_preserved d q ctx body : Certified d q ctx body -> AllRanks d q ctx body.
Proof.
  intros C r. destruct (verifyThrough_preserved _ _ _ _ _
    (proj1 (certified_through _ _ _ _) C r)) as [b [E _]]. eauto.
Qed.

Corollary total_allRanks d q ctx body : totalIn d q ctx body = true -> AllRanks d q ctx body.
Proof. intro T. apply certified_preserved. now left. Qed.

Print Assumptions total_every_row.
Print Assumptions checkedCount_preserved.
Print Assumptions verifyThrough_preserved.
Print Assumptions certified_preserved.
Print Assumptions total_allRanks.
