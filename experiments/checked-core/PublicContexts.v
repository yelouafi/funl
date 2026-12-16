(* Completeness for public typing contexts. Local assignments and the
   input can be fixed by a context. Relabelling and public claims then
   separate the result sets and the endpoints of their intervals. *)
Require Import Erasure ContractLaws PathLaws SingleAnswer SetCollectors SetDemands FullConsumers.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

(* Observe the presence of a class through a public Number claim.
   Map the selected class to an empty tuple, all others to zero. *)
Definition classFlag x y := if atom_eq x y then Empty else Zero.
Definition marks x y := Exact (classFlag x y).
Definition publicTest p x r := precise (totalAs (marks x) p) (claimOf r).
Lemma membership s b x :
  publicTest (Out s b) x (Number,many) <-> contains s x = false.
Proof.
  unfold publicTest,claimOf. cbn [fst snd totalAs precise].
  rewrite project_below. split.
  - intros [H _]. destruct (contains s x) eqn:E; auto.
    pose proof (H x E Empty) as F. unfold marks,classFlag in F.
    destruct (atom_eq x x); [discriminate (F eq_refl)|contradiction].
  - intro H. split.
    + intros y Y. unfold marks,classFlag. destruct (atom_eq x y); [congruence|apply below_group;reflexivity].
    + destruct b as [l [h|]]; reflexivity.
Qed.
Lemma any_test s b x n :
    publicTest (Out s b) x (Any,n) <-> subcount b n = true.
Proof.
  unfold publicTest,claimOf. cbn [fst snd totalAs precise]. split; [tauto|].
  intro H. split; [apply below_group; destruct (coarse _); reflexivity|exact H].
Qed.
Lemma valid_bounds s b : admissible (Out s b) -> valid (Any,b) = true.
Proof. destruct b as [l [u|]]; [intros [_ H]; apply Nat.leb_le; exact H|reflexivity]. Qed.
Lemma can_count s b : admissible (Out s b) ->
    publicTest (Out s b) Zero (Any,b).
Proof. intro. apply any_test,subcount_refl. Qed.

(* Test each endpoint independently, always using consistent claims. *)
Lemma test_endpoints n m :
  (forall i, valid (Any,i) = true -> subcount m i = true -> subcount n i = true) ->
  subcount n m = true.
Proof.
  intro H.
  assert (L : subcount n (B (lo m) None) = true).
  { apply H; [reflexivity|]. unfold subcount. cbn. rewrite Nat.leb_refl. destruct (hi m); reflexivity. }
  assert (U : subcount n (B 0 (hi m)) = true).
  { apply H; [unfold valid; cbn; destruct (hi m); reflexivity|].
    unfold subcount. cbn. destruct (hi m); simpl; auto using Nat.leb_refl. }
  unfold subcount in *. cbn in L,U.
  destruct (hi n); cbn in L; rewrite andb_true_r in L; now rewrite L.
Qed.
Lemma test_many s n : publicTest (Out s n) Zero (Any,many).
Proof. apply any_test. unfold subcount. cbn. destruct (hi n); reflexivity. Qed.
Lemma separate_canonical a b :
    canonical (totalAs Exact a) -> canonical (totalAs Exact b) ->
    (forall x r, valid r = true -> (publicTest a x r <-> publicTest b x r)) -> a = b.
Proof.
  intros A B H. destruct a as [| |s n], b as [| |t m]; try reflexivity.
  - exfalso. exact (proj2 (H Zero (Any,zero) eq_refl) (subcount_refl _)).
  - exfalso. exact (proj2 (H Zero (Any,many) eq_refl) (test_many t m)).
  - exfalso. exact (proj1 (H Zero (Any,zero) eq_refl) (subcount_refl _)).
  - pose proof (proj1 (H Zero (Any,zero) eq_refl) (subcount_refl zero)) as E.
    apply any_test in E. destruct m as [l [[|u]|]]; cbn in *; congruence.
  - exfalso. exact (proj1 (H Zero (Any,many) eq_refl) (test_many s n)).
  - pose proof (proj2 (H Zero (Any,zero) eq_refl) (subcount_refl zero)) as E.
    apply any_test in E. destruct n as [l [[|u]|]]; cbn in *; congruence.
  - f_equal.
    + apply classes_ext. intro x. specialize (H x (Number,many) eq_refl).
      rewrite !membership in H. destruct (contains s x),(contains t x); intuition discriminate.
    + apply count_equal; apply test_endpoints; intros i I;
        specialize (H Zero (Any,i) I); rewrite !any_test in H; tauto.
Qed.

(* The earlier result for consistent intervals follows immediately. *)
Lemma public_separates a b :
    admissible a -> admissible b ->
    (forall x r, valid r = true -> (publicTest a x r <-> publicTest b x r)) -> a = b.
Proof.
  assert (C : forall p, admissible p -> canonical (totalAs Exact p)).
  { intros [| |s [l [[|u]|]]]; cbn; try exact (fun _ => I); try (intros _ E; discriminate); lia. }
  intros A B. apply separate_canonical; auto.
Qed.

Definition marker x := fullClient (fun y => Out (singleton (classFlag x y)) single).
Lemma mark_result q G a e x :
    evalCircuit (setCircuit q (Then e (marker x)) G a) emit =
    totalAs (marks x) (full (setCircuit q e G a)).
Proof.
  rewrite full_as. cbn [setCircuit]. unfold seqRows. rewrite wire_correct.
  f_equal. apply table_ext. intro y. rewrite read_row,entry.
  change (evalCircuit (setCircuit q (marker x) G y) emit = Stream (marks x y) single).
  unfold emit. rewrite <- (full_as _ Exact).
  unfold marker. rewrite (proj2 (witness_ok (fun z => Out (singleton (classFlag x z)) single)
    (fun z => conj (Nat.lt_0_succ _) (Nat.le_refl _)))).
  cbn [totalAs]. now rewrite project_single.
Qed.
Fixpoint installLocals (G : list atom) e :=
  match G with [] => e | a::G => installLocals G (LetIn (Lit (exampleValue a)) e) end.
Definition focusRow G x e := installLocals G (Then (Lit (exampleValue x)) e).
Lemma install_ok q G e y :
  setCircuit q (installLocals G e) [] y = setCircuit q e G y.
Proof.
  induction G in e |- *; [reflexivity|]. cbn [installLocals]. rewrite IHG. destruct a; reflexivity.
Qed.
Lemma focus_ok q G x e y :
  setCircuit q (focusRow G x e) [] y = setCircuit q e G x.
Proof. unfold focusRow. rewrite install_ok. destruct x; reflexivity. Qed.
Lemma install_context G C : context C -> context (fun z => installLocals G (C z)).
Proof.
  induction G in C |- *; auto. intro H. apply (IHG (fun z => LetIn (Lit (exampleValue a)) (C z))).
  auto using underLet,fixed.
Qed.
Definition publicProbe G x j e := focusRow G x (Then e (marker j)).
Lemma probe_context G x j C : context C -> context (fun z => publicProbe G x j (C z)).
Proof.
  intro H. unfold publicProbe,focusRow. apply install_context. auto using underThen,fixed.
Qed.
Lemma probe_ok q G x j e r : SetTyped q [] Number (publicProbe G x j e) r <->
    publicTest (full (setCircuit q e G x)) j r.
Proof.
  rewrite set_rules. unfold publicProbe,publicTest. split.
  - intro H. specialize (H [] Zero (Forall2_nil _) eq_refl).
    now rewrite focus_ok,mark_result in H.
  - intros H D a V W. inversion V; subst. now rewrite focus_ok,mark_result.
Qed.
Lemma row_admissible q (V : valid q = true) e G x :
   admissible (full (setCircuit q e G x)).
Proof.
  destruct (full _) as [| |s [l [u|]]] eqn:E; try exact I.
  destruct (sane_full _ (set_tidy _ V e G x) _ _ E). now split.
Qed.

Definition same_typings q a b :=
  forall C, context C -> forall r, valid r = true ->
    (SetTyped q [] Number (C a) r <-> SetTyped q [] Number (C b) r).

(* A source never produces a non-silent row with maximum zero, even
   under a raw call contract. This suffices to separate the rows. *)
Lemma row_canonical q e G x : canonical (totalAs Exact (full (setCircuit q e G x))).
Proof. rewrite full_as. apply normalized_canonical,set_normal. Qed.
Lemma raw_full q a b (P : same_typings q a b) G x C (X : context C) :
    full (setCircuit q (C a) G x) = full (setCircuit q (C b) G x).
Proof.
  apply separate_canonical; try apply row_canonical.
  intros j r R. rewrite <- !probe_ok.
  exact (P _ (probe_context G x j C X) r R).
Qed.

Lemma public_full q a b (V : valid q = true) (P : same_typings q a b) G x C (X : context C) :
    full (setCircuit q (C a) G x) = full (setCircuit q (C b) G x).
Proof. exact (raw_full q a b P G x C X). Qed.

Lemma front_faithful a b : full (takeSet a) = full (takeSet b) -> headView a = headView b.
Proof.
  assert (A : forall c, full (takeSet c) = firstOut (headView c)).
  { intro c. unfold takeSet. destruct (headView c) as [| |s []]; try reflexivity;
      apply deliver_single_or_optional; auto. }
  rewrite !A. destruct (headView a) as [| |s []], (headView b) as [| |t []];
    cbn [firstOut]; intro E; inversion E; reflexivity.
Qed.

(* Even for a malformed call contract the declarative relation can
   be probed with valid claims. checkSets has a separate validity gate. *)
Theorem raw_typing_characterization q a b :
  sameSet q a b <-> same_typings q a b.
Proof.
  split.
  - intros H C X r _. apply (set_interchange _ _ _ (set_context _ _ _ C X H) [] Number r).
  - intros P G x. apply abstract_source. intros f _.
    apply injective_projections.
    + exact (raw_full q a b P G x (fun z => Then z f) (underThen _ _ here (fixed f))).
    + apply front_faithful.
      exact (raw_full q a b P G x (fun z => One (Then z f))
         (underOne _ (underThen _ _ here (fixed f)))).
Qed.

(* Retain the original valid-contract statement for callers. *)
Theorem typing_characterization q a b : valid q = true ->
  (sameSet q a b <-> same_typings q a b).
Proof. intro. apply raw_typing_characterization. Qed.

Definition same_public q a b :=
  forall C, context C -> forall r,
    checkSets q [] Number (C a) r = checkSets q [] Number (C b) r.

Theorem public_characterization q a b : valid q = true ->
  (setEqual q a b = true <-> same_public q a b).
Proof.
  intro V. rewrite setEqual_iff, raw_typing_characterization. split.
  - intros H C X r. apply eq_true_iff_eq. rewrite !set_decision.
    destruct (valid r) eqn:R; [specialize (H C X r R); tauto|intuition discriminate].
  - intros H C X r R.
    assert (T : checkSets q [] Number (C a) r = true <-> checkSets q [] Number (C b) r = true)
      by now rewrite (H _ X r).
    rewrite !set_decision in T. tauto.
Qed.
(* Review 20. Rejection of an invalid contract precedes all analysis. *)
Lemma invalid_public q a b : valid q = false -> same_public q a b.
Proof. intros V C _ r. unfold checkSets. now rewrite V. Qed.

Theorem all_public_verdicts q a b :
    same_public q a b <-> valid q = false \/ sameSet q a b.
Proof.
  destruct (valid q) eqn:V.
  - rewrite <- public_characterization by exact V. rewrite setEqual_iff. intuition discriminate.
  - split; [auto|intro; now apply invalid_public].
Qed.
Print Assumptions raw_typing_characterization.
Print Assumptions all_public_verdicts.
Print Assumptions typing_characterization.
Print Assumptions public_characterization.
