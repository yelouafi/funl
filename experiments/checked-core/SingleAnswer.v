(* Adapted from the proof in Review 19. A static count of one
   makes both collectors transparent to every static consumer on
   that row. This says nothing about completion at finite depth. *)
Require Import Sizes Safety OrderedInclusion SetRuleSound.
Require Export SetCollectors.
From Coq Require Import List Bool Arith Lia.

(* A circuit that is quiet at the identity consumer is quiet everywhere. *)
Lemma quiet_everywhere c : full c = Quiet -> alike c Stop.
Proof.
  unfold full. induction c; cbn [see addViews joinViews scaleViews fst]; intro H.
  - destruct x; discriminate.
  - apply alike_refl.
  - discriminate.
  - destruct (fst (see c1 identityView)) eqn:A, (fst (see c2 identityView)) eqn:B; try discriminate.
    destruct (IHc1 eq_refl) as [P Q], (IHc2 eq_refl) as [R S].
    split; intro k; cbn [evalCircuit scan]; rewrite ?P,?Q,?R,?S; reflexivity.
  - destruct (fst (see c1 identityView)) eqn:A, (fst (see c2 identityView)) eqn:B; try discriminate.
    destruct (IHc1 eq_refl) as [P Q], (IHc2 eq_refl) as [R S].
    split; intro k; cbn [evalCircuit scan]; rewrite ?P,?Q,?R,?S; reflexivity.
  - destruct (fst (see c identityView)) eqn:A; try discriminate.
    destruct (IHc eq_refl) as [P Q]. split; intro k; cbn [evalCircuit scan]; rewrite ?P,?Q; reflexivity.
Qed.


(* Every fixed multiplier in the circuit is a consistent, nonzero interval. *)
Definition sane b := match hi b with Some h => lo b <= h /\ 0 < h | None => True end.
Fixpoint tidy c : Prop :=
  match c with
  | Scale n a => sane n /\ tidy a
  | Both a b | Branch a b => tidy a /\ tidy b
  | _ => True
  end.
Lemma sane_full c : tidy c -> forall s b, full c = Out s b -> sane b.
Proof.
  unfold full. induction c; cbn [tidy see addViews joinViews scaleViews fst]; intros N s b H.
  - destruct x; injection H as _ <-; cbn; lia.
  - discriminate.
  - discriminate.
  - destruct N as [N1 N2].
    destruct (fst (see c1 identityView)) as [| |s1 b1] eqn:A, (fst (see c2 identityView)) as [| |s2 b2] eqn:B;
      try discriminate; cbn [addOut] in H; try (injection H as _ <-); eauto.
    specialize (IHc1 N1 _ _ eq_refl). specialize (IHc2 N2 _ _ eq_refl).
    unfold sane, plus in *. cbn [lo hi]. destruct (hi b1), (hi b2); cbn; auto; lia.
  - destruct N as [N1 N2].
    destruct (fst (see c1 identityView)) as [| |s1 b1] eqn:A, (fst (see c2 identityView)) as [| |s2 b2] eqn:B;
      try discriminate; cbn [joinOut] in H; injection H as _ <-.
    + specialize (IHc2 N2 _ _ eq_refl). unfold sane, hull, zero in *. cbn [lo hi lift2]. destruct (hi b2); cbn; auto; lia.
    + specialize (IHc1 N1 _ _ eq_refl). unfold sane, hull, zero in *. cbn [lo hi lift2]. destruct (hi b1); cbn; auto; lia.
    + specialize (IHc1 N1 _ _ eq_refl). specialize (IHc2 N2 _ _ eq_refl).
      unfold sane, hull in *. cbn [lo hi]. destruct (hi b1), (hi b2); cbn; auto; lia.
  - destruct N as [N1 N2]. destruct (fst (see c identityView)) as [| |s1 b1] eqn:A; try discriminate.
    injection H as _ <-. specialize (IHc N2 _ _ eq_refl).
    unfold sane, times, upperProduct in *. cbn [lo hi].
    destruct (hi n) as [[|h]|], (hi b1) as [[|m]|]; cbn; auto; try lia; try nia.
Qed.

Lemma both_stop a : alike (Both a Stop) a.
Proof. split; intro k; cbn [evalCircuit scan]; [destruct (evalCircuit a k); reflexivity|apply priority_right]. Qed.
Lemma stop_both a : alike (Both Stop a) a.
Proof. split; intro k; cbn [evalCircuit scan]; [destruct (evalCircuit a k); reflexivity|reflexivity]. Qed.

(* At the level of one row, if the whole
   result proves exactly one answer, taking the first changes nothing,
   at either observation and for every consumer. *)
Theorem single_take c : tidy c -> forall s, full c = Out s single -> alike (takeSet c) c.
Proof.
  induction c; cbn [tidy]; intros N s H.
  - unfold takeSet. destruct x; apply alike_single.
  - discriminate.
  - discriminate.
  - destruct N as [N1 N2]. unfold full in H. cbn [see addViews fst] in H.
    destruct (fst (see c1 identityView)) as [| |s1 b1] eqn:A, (fst (see c2 identityView)) as [| |s2 b2] eqn:B;
      try discriminate; cbn [addOut] in H.
    + pose proof (quiet_everywhere c1 A) as Q.
      assert (E : alike (Both c1 c2) c2) by (eapply alike_trans; [apply alike_both; [exact Q|apply alike_refl]|apply stop_both]).
      rewrite (alike_take _ _ E). eapply alike_trans; [apply (IHc2 N2 s (eq_trans B H))|apply alike_sym, E].
    + pose proof (quiet_everywhere c2 B) as Q.
      assert (E : alike (Both c1 c2) c1) by (eapply alike_trans; [apply alike_both; [apply alike_refl|exact Q]|apply both_stop]).
      rewrite (alike_take _ _ E). eapply alike_trans; [apply (IHc1 N1 s (eq_trans A H))|apply alike_sym, E].
    + exfalso. pose proof (sane_full c1 N1 _ _ A) as S1. pose proof (sane_full c2 N2 _ _ B) as S2.
      injection H as _ H. unfold sane, plus, single in *. destruct b1 as [l1 [h1|]], b2 as [l2 [h2|]]; cbn in *;
        try discriminate; inversion H. match goal with X : Some _ = Some _ |- _ => injection X as X end. lia.
  - destruct N as [N1 N2]. unfold full in H. cbn [see joinViews fst] in H.
    destruct (fst (see c1 identityView)) as [| |s1 b1] eqn:A, (fst (see c2 identityView)) as [| |s2 b2] eqn:B;
      try discriminate; cbn [joinOut] in H; try (exfalso; inversion H as [[X Y]]; revert Y; unfold hull, zero, single; cbn; intro Y; inversion Y; lia).
    pose proof (sane_full c1 N1 _ _ A) as S1. pose proof (sane_full c2 N2 _ _ B) as S2.
    injection H as _ H.
    assert (b1 = single /\ b2 = single) as [-> ->].
    { unfold sane, hull, single in *. destruct b1 as [l1 [h1|]], b2 as [l2 [h2|]]; cbn in *; try discriminate.
      inversion H. repeat match goal with X : Some _ = Some _ |- _ => injection X as X end. split; f_equal; try f_equal; lia. }
    eapply alike_trans; [apply take_branch|]. apply alike_branch; [apply (IHc1 N1 s1 A)|apply (IHc2 N2 s2 B)].
  - destruct N as [N1 N2]. unfold full in H. cbn [see scaleViews fst] in H.
    destruct (fst (see c identityView)) as [| |s1 b1] eqn:A; try discriminate.
    pose proof (sane_full c N2 _ _ A) as S1. injection H as _ H.
    assert (n = single /\ b1 = single) as [-> ->].
    { unfold sane, times, upperProduct, single in *. destruct n as [l0 [h0|]], b1 as [l1 [h1|]]; cbn in *;
        try destruct h0; try destruct h1; try discriminate; inversion H; repeat match goal with X : Some _ = Some _ |- _ => injection X as X end; split; f_equal; try f_equal; nia. }
    rewrite (alike_take _ _ (alike_single c)).
    eapply alike_trans; [apply (IHc N2 s1 A)|apply alike_sym, alike_single].
Qed.

Definition saneEffect p := match p with Stream _ b => sane b | _ => True end.
Lemma feed_tidy p : saneEffect p -> tidy (feedCircuit p).
Proof. destruct p as [| |[x|[| |]] b]; cbn; tauto. Qed.
Lemma wire_tidy c f : tidy c -> (forall x, tidy (f x)) -> tidy (wire c f).
Proof. induction c; cbn [wire tidy]; intuition. Qed.
Lemma deliver_tidy p : match p with Out _ n => sane n | _ => True end -> tidy (deliver p).
Proof. destruct p as [| |s n]; try exact (fun H => H). parts s; cbn; tauto. Qed.
Lemma take_tidy c : tidy (takeSet c).
Proof. apply deliver_tidy. destruct (headView c) as [| |s []]; cbn; auto; lia. Qed.
Lemma assert_tidy c : tidy (assertSet c).
Proof.
  apply deliver_tidy. destruct (full c) as [| |s b]; cbn [assertOut]; auto.
  destruct (subcount b single); cbn; auto; lia.
Qed.
Lemma gather_sane p : saneEffect (gather p).
Proof.
  destruct p as [| |c b]; cbn [gather saneEffect]; auto; [cbn; lia|].
  destruct (subtype (coarse c) Number); cbn; auto; lia.
Qed.
Lemma reply_sane q : valid q = true -> saneEffect (reply q).
Proof.
  unfold valid, reply, claimOf. destruct q as [t [l [[|h]|]]]; cbn; auto.
  intro H. apply Nat.leb_le in H. lia.
Qed.
Lemma set_tidy q (V : valid q = true) e : forall G x, tidy (setCircuit q e G x).
Proof.
  pose proof (reply_sane q V) as R.
  induction e; intros G x; cbn [setCircuit compile].
  all: try solve [exact I | destruct x; exact I | apply take_tidy | apply assert_tidy
    | destruct (nth_error G index) as [[| | |]|]; destruct x; exact I].
  - destruct x; cbn; auto.
  - cbn [tidy]. auto.
  - apply wire_tidy; auto.
  - apply feed_tidy, gather_sane.
  - destruct x; cbn [tidy]; auto.
  - destruct x; try exact I; apply feed_tidy, R.
  - apply wire_tidy; auto.
  - destruct x; unfold tupleBranch; cbn [tidy]; auto.
Qed.

Lemma deliver_single_or_optional s n : n = single \/ n = optional -> full (deliver (Out s n)) = Out s n.
Proof. intros [->| ->]; parts s; reflexivity. Qed.
Lemma single_head c s : alike (takeSet c) c -> full c = Out s single -> headView c = Found s true.
Proof.
  intros A H. pose proof (alike_sees _ _ A identityView) as E.
  apply (f_equal fst) in E. change (full (takeSet c) = full c) in E. rewrite H in E.
  unfold takeSet in E. destruct (headView c) as [| |t []]; cbn [firstOut] in E; try discriminate.
  - rewrite deliver_single_or_optional in E by auto. now injection E as ->.
  - rewrite deliver_single_or_optional in E by auto. discriminate.
Qed.

(* For expressions: on every row where the argument's whole result
   proves exactly one answer, One a, AssertOne a and a have the same
   interface (both observations, every consumer). *)
Theorem one_answer_collectors q a G x s : valid q = true ->
    full (setCircuit q a G x) = Out s single ->
    alike (setCircuit q (One a) G x) (setCircuit q a G x) /\
    alike (setCircuit q (AssertOne a) G x) (setCircuit q a G x).
Proof.
  intros V H. pose proof (single_take _ (set_tidy q V a G x) s H) as T. split; [exact T|].
  cbn [setCircuit]. unfold assertSet. rewrite H. cbn [assertOut subcount single lo hi Nat.leb andb].
  pose proof (single_head _ s T H) as F. unfold takeSet in T. rewrite F in T. exact T.
Qed.

Print Assumptions quiet_everywhere.
Print Assumptions sane_full.
Print Assumptions single_take.
Print Assumptions set_tidy.
Print Assumptions one_answer_collectors.

(* From a public exact-one typing to the row law, restricted to the
   assignments and inputs actually covered by that typing. *)
Lemma single_result c t : tidy c ->
    precise (evalCircuit c emit) (claimOf (t,single)) ->
    exists s, full c = Out s single.
Proof.
  intro T. unfold emit. rewrite <- (full_as c Exact).
  destruct (full c) as [| |s b] eqn:E; [contradiction|discriminate|].
  intros [_ B]. pose proof (sane_full _ T _ _ E) as S.
  exists s. f_equal. destruct b as [l [h|]]; unfold subcount in B;
    apply andb_true_iff in B as [L H]; try discriminate.
  apply Nat.leb_le in L,H. cbn in S,L,H. unfold single. f_equal; [lia|f_equal; lia].
Qed.

Theorem typed_single_collectors q G x e t : valid q = true ->
  SetTyped q G x e (t,single) ->
  forall D a, assigns G D -> matches x a -> forall k p,
    (Judge setReading q D a (One e) k p <-> Judge setReading q D a e k p) /\
    (Judge setReading q D a (AssertOne e) k p <-> Judge setReading q D a e k p).
Proof.
  intros V H D a A X k p. rewrite set_rules in H.
  destruct (single_result _ t (set_tidy q V e D a) (H D a A X)) as [s E].
  destruct (one_answer_collectors q e D a s V E) as [T B].
  rewrite !judge_exact. fold analyzeSets. rewrite !set_analysis.
  rewrite (alike_sees _ _ T), (alike_sees _ _ B). tauto.
Qed.
Print Assumptions typed_single_collectors.

(* Dynamic boundary. With a fixed legal call implementation, cutting off
   immediately is harmless to both collectors. Cutting off just after
   the answer is the only possible disagreement. *)
Lemma single_trace t u : meets (t,single) u <->
    u = Cut \/ exists v, has t v /\ (u = ret v \/ u = Give v Cut).
Proof.
  split.
  - destruct u as [| | |v [| | |w r]]; intros [S [L H]]; cbn in S,L,H.
    + specialize (L I). lia.
    + now left.
    + contradiction.
    + right. exists v. split; [apply S|now left].
    + right. exists v. split; [apply S|now right].
    + tauto.
    + lia.
  - intros [->|[v [V [->| ->]]]].
    + apply cut_good.
    + apply ret_good,V.
    + unfold meets,good,counted. simpl. intuition.
Qed.

Theorem typed_single_runs q G x e t :
  SetTyped q G x e (t,single) ->
  forall call env v, legalFor q call -> Forall2 has G env -> has x v ->
    let u := evalIn call env e v in
    (evalIn call env (One e) v = u /\ evalIn call env (AssertOne e) v = u
     <-> forall w, u <> Give w Cut).
Proof.
  intros T call env v L A X u. cbn [evalIn]. fold u.
  pose proof (set_typing_direct _ _ _ _ _ T call L env v A X) as M.
  change (meets (t,single) u) in M.
  destruct (proj1 (single_trace t u) M) as [->|[w [_ [->| ->]]]].
  - split; [intros _ y; discriminate|auto].
  - split; [intros _ y; discriminate|auto].
  - split; [intros [E _]; discriminate|intro H; contradiction (H w eq_refl)].
Qed.
Print Assumptions single_trace.
Print Assumptions typed_single_runs.
