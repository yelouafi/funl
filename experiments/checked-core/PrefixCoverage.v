(* Locate the precise gap in the checker reviewed in REVIEW-13.
   prefixWith retains that decision procedure for comparison. *)
Require Import Core Relational Symbolic Safety CallPaths SharedWorlds
  ContractPaths ContractCheck.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

(* Use a cutoff ONLY for a proof about what is visible before a hole.
   This is not an implementation of the checker. *)
Definition valOf x :=
  match x with Scalar k => Num (denote 0 stop k) | OpaqueTuple => Tup [] end.
Fixpoint visible p :=
  match p with
  | End => Done | Fault => Wrong | Pause | Hole => Cut
  | Emit x r => Give (valOf x) (visible r)
  end.
Lemma visible_desc p : describes 0 stop p (visible p).
Proof. induction p; simpl; constructor; auto. destruct v; constructor. Qed.
Lemma vconcat a b : visible (concatPath a b) = append (visible a) (visible b).
Proof. induction a; simpl; congruence. Qed.
Lemma vfirst a : visible (firstPath a) = first (visible a).
Proof. destruct a; reflexivity. Qed.
Lemma vcheck a : visible (checkPath a) = check (visible a).
Proof. destruct a as [| | | |x [| | | |y r]]; reflexivity. Qed.
Lemma vcollect a : safe Number (visible a) -> good Tuple single (visible (collectPath a)).
Proof.
  induction a; simpl; intro H; try contradiction; try apply cut_good.
  - apply ret_good. exact I.
  - destruct v; simpl in *; intuition.
Qed.
Definition typed t x := has t (valOf x).
Lemma vbind t u a b p k :
  good t a (visible p) ->
  (forall x, typed t x -> good u b (visible (k x))) ->
  good u (times a b) (visible (bindPath p k)).
Proof.
  intros [A [L H]] K.
  assert (D : safe u (visible (bindPath p k)) /\
    (complete (visible (bindPath p k)) ->
      complete (visible p) /\ size (visible p) * lo b <= size (visible (bindPath p k))) /\
    (forall m, hi b = Some m ->
      size (visible (bindPath p k)) <= size (visible p) * m)).
  { clear L H. induction p; simpl in *; try solve [intuition lia].
    rewrite vconcat. destruct A as [F R]. destruct (K v F) as [S [G J]].
    destruct (IHp R) as [T [D E]].
    destruct (append_size (visible (k v)) (visible (bindPath p k))) as [Y Z].
    split; [now apply append_safe|]. split.
    - intro C. destruct (Y C) as [C1 [C2 EQ]]. destruct (D C2).
      specialize (G C1). split; [assumption|lia].
    - intros m M. specialize (E m M). rewrite M in J. simpl in J. lia. }
  destruct D as [S [G J]]. split; [exact S|]. unfold counted, times; simpl. split.
  - intro C. destruct (G C). specialize (L H0). nia.
  - destruct (hi a) as [n|], (hi b) as [m|]; simpl in *; auto.
    + specialize (J m eq_refl); destruct n; simpl in *; nia.
    + destruct n; [|exact I]. destruct p; simpl in *; intuition lia.
    + destruct m; [|exact I]. specialize (J 0 eq_refl); simpl in *; nia.
Qed.

Lemma vslots w t b k paused d i :
  (match hi b with Some h => i+d=h | None => True end) ->
  atCount (t,b) i (visible (view w (slots (t,b) k paused i d))).
Proof.
  revert i. induction d; intros i D; cbn [slots snd fst].
  - destruct (hi b) eqn:E; [|destruct (w (AnswersAt i,k)) eqn:W];
      cbn [view]; rewrite ?W; unfold finishAt, atCount; cbn [snd fst]; rewrite E;
      destruct (lo b <=? i) eqn:L; destruct paused; simpl in *;
      try apply Nat.leb_le in L; intuition lia.
  - cbn [view]. destruct (w (AnswersAt i,k)).
    + specialize (IHd (S i) ltac:(destruct (hi b); auto; lia)).
      unfold atCount in *. cbn [fst snd] in *.
      destruct t; cbn [emitSlot view] in *;
        try destruct (w (TupleAt i,k)); rewrite view_lift; cbn [visible safe complete size];
        rewrite Nat.add_succ_r; intuition.
      all: exact I.
    + unfold finishAt, atCount; cbn [fst snd view].
      destruct (lo b <=? i) eqn:L; destruct paused; destruct (hi b); simpl in *;
        try apply Nat.leb_le in L; intuition lia.
Qed.
Lemma vread w t b k :
  good t b (visible (view w (readFor (t,b) k))).
Proof.
  unfold readFor; cbn [view snd].
  apply (vslots w t b k (w (Pauses,k)) (window b) 0).
  unfold window. destruct (hi b); auto.
Qed.
Lemma vsplit w k z p (P : trace -> Prop) :
  P (visible (view w z)) ->
  (forall j, P (visible (view w (p j)))) ->
  P (visible (view w (splitKey k z p))).
Proof.
  intros Z S. destruct k as [|[|n]| | | | ]; cbn [splitKey view]; auto;
    destruct (w _); auto.
Qed.

Lemma typed_slot ctx env : Forall2 typed ctx env ->
  forall i t, nth_error ctx i = Some t ->
  exists y, nth_error env i = Some y /\ typed t y.
Proof.
  induction 1; intros [|i] u E; simpl in E; try discriminate.
  - inversion E; subst. simpl. eauto.
  - now apply IHForall2.
Qed.

Section Model.
Variable spec0 : spec.
Variable w : world.
Local Notation read := (lookupFor spec0).
Local Notation inf := (inferIn Number spec0).
Lemma infer_visible :
  forall e ctx env t u c x, Forall2 typed ctx env ->
    inf ctx e t = Some (u,c) -> typed t x ->
    good u c (visible (view w (compileWith read e env x))).
Proof.
  induction e; intros ctx env t0 u c x Valid I H;
    cbn [inferIn inferNode] in I; cbn [compileWith];
    rewrite ?view_lift, ?view_pipe, ?view_alt; unfold typed in H.
  - inversion I; subst. apply ret_good; exact H.
  - inversion I; subst. destruct v; apply ret_good; exact Logic.I.
  - inversion I; subst. unfold good, counted, zero; simpl; intuition.
  - inversion I; subst. destruct t0,x; unfold good, counted, optional, single, zero; simpl in *; intuition.
  - destruct t0,x; inversion I; subst; simpl in *; try contradiction.
    apply ret_good. exact Logic.I.
  - destruct t0,x; inversion I; subst; simpl in *; try contradiction; apply cut_good.
  - destruct (inf ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inf ctx e2 t0) as [[z b]|] eqn:D; try discriminate.
    inversion I; subst. rewrite vconcat. apply plus_good.
    + apply (widen_shape v); [destruct v,z; reflexivity|eapply IHe1; eauto].
    + apply (widen_shape z); [destruct v,z; reflexivity|eapply IHe2; eauto].
  - destruct (inf ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inf ctx e2 v) as [[z b]|] eqn:D; inversion I; subst.
    eapply vbind; [eapply IHe1; eauto|]. intros y Y. eapply IHe2; eauto.
  - destruct (inf ctx e t0) as [[v a]|] eqn:A; inversion I; subst.
    rewrite vfirst. apply first_good. eapply IHe; eauto.
  - destruct (inf ctx e t0) as [[[| |] a]|] eqn:A; inversion I; subst.
    apply vcollect. exact (proj1 (IHe _ _ _ _ _ _ Valid A H)).
  - destruct (inf ctx e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single) eqn:S; inversion I; subst.
    rewrite vcheck. apply check_good. apply (widen u u a single); [|eapply IHe; eauto].
    unfold fits; simpl. rewrite S. destruct u; reflexivity.
  - destruct (inf ctx e1 Number) as [[v a]|] eqn:A; try discriminate.
    destruct (inf ctx e2 Number) as [[z b]|] eqn:D; try discriminate.
    destruct (subtype t0 Number && fits (v,a) q && fits (z,b) q)%bool eqn:B0;
      inversion I; subst.
    rewrite !Bool.andb_true_iff in B0. destruct B0 as [[T F] G].
    pose proof (sub_has _ _ _ T H) as N.
    destruct x; try contradiction. apply vsplit.
    + eapply widen; [exact F|]. eapply IHe1; eauto.
    + intro j. eapply widen; [exact G|]. eapply IHe2; [exact Valid|exact D|exact Logic.I].
  - destruct (subtype t0 Number) eqn:T; try discriminate.
    injection I as E. rewrite E. pose proof (sub_has _ _ _ T H) as N.
    destruct x; try contradiction. unfold lookupFor. apply vsplit; intros; apply vread.
  - destruct (nth_error ctx index) as [z|] eqn:E; inversion I; subst.
    destruct (typed_slot _ _ Valid index _ E) as [y [Y T]].
    rewrite Y. apply ret_good. exact T.
  - destruct t0; try discriminate.
    destruct (nth_error ctx index) as [[| |]|] eqn:E; inversion I; subst.
    destruct (typed_slot _ _ Valid index _ E) as [y [Y T]].
    rewrite Y. destruct x,y; unfold typed in T; try contradiction.
    apply ret_good. exact Logic.I.
  - destruct (inf ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inf (v :: ctx) e2 t0) as [[z b]|] eqn:D; inversion I; subst.
    eapply vbind; [eapply IHe1; eauto|]. intros y Y.
    eapply IHe2; [|exact D|exact H]. constructor; assumption.
  - destruct (inf ctx e1 Tuple) as [[v a]|] eqn:A; try discriminate.
    destruct (inf (Number :: ctx) e2 Tuple) as [[z b]|] eqn:D; try discriminate.
    destruct (subtype t0 Tuple && fits (v,a) q && fits (z,b) q) eqn:B0;
      inversion I; subst.
    rewrite !andb_true_iff in B0. destruct B0 as [[T F] G].
    pose proof (sub_has _ _ _ T H) as N.
    destruct x; try contradiction. apply cut_good.
  - destruct t0; try discriminate.
    destruct (nth_error ctx index) as [[| |]|] eqn:E; inversion I; subst.
    destruct (typed_slot _ _ Valid index _ E) as [y [Y T]].
    rewrite Y. destruct x,y; unfold typed in T; try contradiction.
    apply ret_good. exact Logic.I.
Qed.
End Model.

Theorem accepted_visible r e w :
  accepts Number r e = true -> meets r (visible (view w (planFor r e))).
Proof.
  unfold accepts, acceptsIn, planFor. rewrite andb_true_iff, view_refine.
  intros [_ A]. destruct (inferIn Number r [] e Number) as [[u c]|] eqn:E; try discriminate.
  unfold meets. eapply (widen u _ c _); [destruct r; exact A|].
  eapply infer_visible; [constructor|exact E|exact I].
Qed.
Theorem accepted_no_bad_path r e : accepts Number r e = true -> ~ badPath r e.
Proof.
  intros A [w W]. unfold outcome in W.
  pose proof (proj2 (inspect_ok _ _ _ _ _ (visible_desc _) 0 _ W)
    (accepted_visible _ _ _ A)). discriminate.
Qed.
Theorem accepted_plan_iff_covered r e : accepts Number r e = true ->
  provedByPlan r e = coveredFor r e.
Proof.
  intro A. apply Bool.eq_true_iff_eq.
  unfold provedByPlan, coveredFor. rewrite !allPaths_spec.
  split; intros H w B; specialize (H w B); unfold passes in *;
    destruct (inspect _ _ _) as [[|]|] eqn:E; try congruence.
  exfalso. apply (accepted_no_bad_path _ _ A). now exists w.
Qed.

(* Exactly when did the Review 13 baseline lose an interval approval? *)
Theorem accepted_result r e (tests : list (testCase r)) :
  accepts Number r e = true ->
  prefixWith tests e =
    match sweep r e with
    | Some _ => Some true
    | None => if coveredFor r e then Some true else None
    end.
Proof.
  intro A. assert (F : prefixWith tests e <> Some false).
  { intro H. apply preserves_prefix in H.
    rewrite (includes_accepts _ _ _ A) in H. discriminate. }
  unfold prefixWith, usingProof in *. rewrite (accepted_plan_iff_covered _ _ A) in *.
  destruct (sweep r e) as [[|]|]; try congruence.
  destruct (coveredFor r e); [reflexivity|]. destruct (search tests e); congruence.
Qed.
Corollary covered_inclusion r e :
  accepts Number r e = true -> coveredFor r e = true -> prefixContract r e = Some true.
Proof.
  intros A C. unfold prefixContract. rewrite (accepted_result _ _ _ A), C.
  destruct (sweep r e); reflexivity.
Qed.
Print Assumptions accepted_no_bad_path.
Print Assumptions accepted_result.
Print Assumptions covered_inclusion.

(* A world that always has one more answer defeats every finite window. *)
Definition yes : world := fun _ => true.
Lemma always_more t l d : forall i,
  inspect (t,B l None) i
    (view (restrict yes) (slots (t,B l None) (Literal 0) true i d)) = None.
Proof.
  induction d; intro i; [reflexivity|].
  cbn [slots]. change (inspect (t,B l None) i
    (view (restrict yes) (emitSlot t (Literal 0) i
      (slots (t,B l None) (Literal 0) true (S i) d))) = None).
  destruct t; cbn [emitSlot view]; rewrite view_lift; apply IHd.
Qed.
Lemma self_uncovered t l :
  coveredFor (t,B l None) Self = false.
Proof.
  destruct (coveredFor _ _) eqn:C; [|reflexivity].
  unfold coveredFor in C. rewrite allPaths_spec in C.
  specialize (C yes (fun _ _ E => ltac:(discriminate))).
  unfold planFor in C. rewrite view_refine in C.
  assert (H : inspect (t,B l None) 0
    (view (restrict yes) (compileWith (lookupFor (t,B l None)) Self [] (Scalar Initial))) = None).
  { apply (always_more t l (S l) 0). }
  rewrite H in C. discriminate.
Qed.
Theorem prefix_self_unbounded t l (tests : list (testCase (t,B l None))) :
  prefixWith tests Self = None.
Proof.
  assert (A : accepts Number (t,B l None) Self = true).
  { destruct t; change ((l <=? l) && true = true); now rewrite Nat.leb_refl. }
  rewrite (accepted_result _ _ _ A), self_uncovered. reflexivity.
Qed.
Print Assumptions prefix_self_unbounded.
