(* REVIEW-18 adds three first-demand laws. Close all 26 laws under
   arbitrary source contexts, symmetry and transitivity. *)
Require Import Review7Checks ContractLaws PathLaws ClassEquations Review18Checks.
Require Export SetAnswers.
From Coq Require Import List Bool.
Import ListNotations.

Inductive rewrite26 : expr -> expr -> Prop :=
| previous a b : rewrite23 a b -> rewrite26 a b
| first_then a b : rewrite26 (One (Then a (One b))) (One (Then a b))
| first_left a b : rewrite26 (One (Or (One a) b)) (One (Or a b))
| first_right a b : rewrite26 (One (Or a (One b))) (One (Or a b))
| reverse26 a b : rewrite26 a b -> rewrite26 b a
| chain26 a b c : rewrite26 a b -> rewrite26 b c -> rewrite26 a c
| inside26 a b C : context C -> rewrite26 a b -> rewrite26 (C a) (C b).

Theorem runs26 a b : rewrite26 a b -> runsSame a b.
Proof.
  intro R. induction R.
  - exact (proj1 (observation23 _ _ H)).
  - apply Repros.then_first_runs.
  - apply Repros.or_first_runs.
  - apply Repros.or_first_runs_r.
  - intros call env x. symmetry. apply IHR.
  - intros call env x. rewrite IHR1. apply IHR2.
  - now apply runs_context.
Qed.
Theorem ordered26 q a b : rewrite26 a b -> sameOrdered q a b.
Proof.
  intro R. induction R; eauto using ordered_laws, Repros.first_then_first,
    Repros.first_or_first, Repros.first_or_first_r, sameOrdered_sym,
    sameOrdered_trans, ordered_context.
Qed.

Lemma alike_take a b : alike a b -> takeSet a = takeSet b.
Proof. intro E. unfold takeSet,headView. now rewrite (alike_sees _ _ E). Qed.
Lemma alike_assert a b : alike a b -> assertSet a = assertSet b.
Proof. intro E. unfold assertSet,full. now rewrite (alike_sees _ _ E). Qed.
Lemma head_take c g :
  scan (takeSet c) (fun x => Hit (g x) true) = scan c (fun x => Hit (g x) true).
Proof. now rewrite <- !head_as,take_again. Qed.
Lemma head_same a b : (forall g,
  scan a (fun x => Hit (g x) true) = scan b (fun x => Hit (g x) true)) ->
  takeSet a = takeSet b.
Proof.
  intro E. unfold takeSet. f_equal. f_equal. apply first_ext. intro g. now rewrite !head_as.
Qed.
Lemma assert_twice_set c : assertSet (assertSet c) = assertSet c.
Proof.
  unfold assertSet. destruct (full c) as [| |s b]; try reflexivity.
  cbn [assertOut]. destruct (subcount b single); try reflexivity. parts s; reflexivity.
Qed.
Lemma take_assert c : takeSet (assertSet c) = assertSet c.
Proof.
  unfold assertSet. destruct (full c) as [| |s b]; try reflexivity.
  cbn [assertOut]. destruct (subcount b single); try reflexivity. parts s; reflexivity.
Qed.
Lemma set_slots q e : forall G H s, sameSlots G H s -> forall x,
    setCircuit q (substValues s e) H x = setCircuit q e G x.
Proof.
  induction e; intros G H s E x; cbn [substValues setCircuit compile]; try reflexivity;
    try solve [unfold collectRows; rewrite !read_row, (IHe G H _ E); reflexivity];
    try solve [rewrite (IHe G H _ E); reflexivity].
  - now rewrite (IHe1 G H _ E), (IHe2 G H _ E).
  - unfold seqRows. rewrite (IHe1 G H _ E). apply wire_ext, IHe2, E.
  - destruct x; now rewrite ?(IHe1 G H _ E), ?(IHe2 G H _ E).
  - rewrite <- E. destruct (s index); reflexivity.
  - rewrite <- E. destruct (s index); reflexivity.
  - unfold bindRows. rewrite (IHe1 G H _ E). apply wire_ext.
    intro y. apply IHe2, same_under, E.
  - destruct x; unfold tupleBranch; now rewrite ?(IHe1 G H _ E),
      ?(IHe2 _ _ _ (same_under _ _ _ Zero E)), ?(IHe2 _ _ _ (same_under _ _ _ Pos E)).
  - rewrite <- E. destruct (s index); reflexivity.
Qed.
Definition sameSet q a b :=
  forall G x, alike (setCircuit q a G x) (setCircuit q b G x).
Lemma sameSet_refl q a : sameSet q a a.
Proof. intros G x. apply alike_refl. Qed.
Lemma sameSet_sym q a b : sameSet q a b -> sameSet q b a.
Proof. intros H G x. apply alike_sym, H. Qed.
Lemma sameSet_trans q a b c :
  sameSet q a b -> sameSet q b c -> sameSet q a c.
Proof. intros A B G x. eapply alike_trans; [apply A|apply B]. Qed.

Lemma set_context q a b C : context C -> sameSet q a b ->
  sameSet q (C a) (C b).
Proof.
  intros X H. induction X; intros G x; cbn [setCircuit seqRows bindRows tupleBranch];
    try apply alike_refl; try apply H.
  - apply alike_both; auto.
  - apply alike_wire; auto.
  - apply alike_wire; auto.
  - destruct x; auto using alike_refl, alike_branch.
  - destruct x; unfold tupleBranch; auto using alike_refl, alike_branch.
  - rewrite (alike_take _ _ (IHX G x)). apply alike_refl.
  - unfold collectRows. rewrite !read_row, (proj1 (IHX G x)). apply alike_refl.
  - rewrite (alike_assert _ _ (IHX G x)). apply alike_refl.
Qed.

Lemma eq_alike a b : a = b -> alike a b.
Proof. intros ->. apply alike_refl. Qed.
Lemma set_structural q a b : law a b -> sameSet q a b.
Proof.
  intro E. destruct E; intros G x;
    cbn [setCircuit compile seqRows bindRows wire nth_error]; try apply alike_refl.
  all: unfold seqRows, bindRows.
  - rewrite wire_id. apply alike_refl.
  - split; intro k; cbn [evalCircuit scan]; [destruct (evalCircuit _ _); reflexivity|apply priority_right].
  - split; intro k; cbn [evalCircuit scan]; [destruct (evalCircuit _ _); reflexivity|reflexivity].
  - rewrite wire_id. apply alike_refl.
  - split; intro k; [apply together_assoc|apply priority_assoc].
  - rewrite wire_assoc. apply alike_refl.
  - rewrite (head_same _ _ (head_take _)). apply alike_refl.
  - apply eq_alike, head_same. intro g. apply priority_same.
  - rewrite assert_twice_set. apply alike_refl.
  - rewrite take_assert. apply alike_refl.
Qed.
Lemma set_equation q a b : equation a b -> sameSet q a b.
Proof.
  intro E. destruct E; [now apply set_structural| | |]; intros G x;
    cbn [setCircuit compile bindRows wire]; try apply alike_refl.
  rewrite (set_slots q a (classify v::G) G (replace v)) by (intros [|i]; reflexivity).
  apply alike_refl.
Qed.
Lemma set_extra q a b : extra a b -> sameSet q a b.
Proof.
  intro E. destruct E; intros G x; cbn [setCircuit compile seqRows wire];
    try apply alike_refl; try apply alike_single.
  - destruct x; apply alike_single.
  - destruct (classify v); apply alike_single.
  - destruct (classify v); apply alike_single.
  - destruct x; apply alike_refl.
  - destruct x; apply alike_refl.
  - destruct x; apply alike_refl.
Qed.

Theorem set_laws q a b : rewrite23 a b -> sameSet q a b.
Proof.
  intro E. induction E.
  - induction H; eauto using sameSet_refl, set_equation, sameSet_sym,
      sameSet_trans, set_context.
  - now apply set_extra.
  - now apply sameSet_sym.
  - eapply sameSet_trans; eauto.
  - now apply set_context.
Qed.

Theorem set26 q a b : rewrite26 a b -> sameSet q a b.
Proof.
  intro R. induction R.
  - now apply set_laws.
  - intros G x. apply eq_alike, head_same. intro g.
    cbn [setCircuit seqRows]. unfold seqRows. rewrite !scan_wire.
    apply scan_ext. intro y. apply head_take.
  - intros G x. apply eq_alike, head_same. intro g. cbn [setCircuit scan]. now rewrite head_take.
  - intros G x. apply eq_alike, head_same. intro g. cbn [setCircuit scan]. now rewrite head_take.
  - now apply sameSet_sym.
  - eapply sameSet_trans; eauto.
  - now apply set_context.
Qed.

Lemma set_rows_equal q a b : sameSet q a b -> forall D k,
    analyzeSets q a D k = analyzeSets q b D k.
Proof.
  intros H D k. apply four_equal. intro x. rewrite !set_analysis. apply alike_sees,H.
Qed.
Lemma set_interchange q a b : sameSet q a b -> forall G x r,
    (SetTyped q G x a r <-> SetTyped q G x b r) /\
    checkSets q G x a r = checkSets q G x b r.
Proof.
  intros H G x r. split.
  - rewrite !set_rules. split; intros T D y V W; specialize (T D y V W);
      now rewrite (proj1 (H D y)) in *.
  - unfold checkSets,setSummary. f_equal. f_equal. apply overLocals_ext.
    intro D. now rewrite (set_rows_equal _ _ _ H).
Qed.
Theorem coherence26 a b : rewrite26 a b ->
  runsSame a b /\
  (forall fixed depth v, runIn fixed depth a v = runIn fixed depth b v) /\
  (forall q, sameOrdered q a b /\ sameSet q a b) /\
  (forall q D x k p, Judge setReading q D x a k p <-> Judge setReading q D x b k p) /\
  (forall q G x r, (SetTyped q G x a r <-> SetTyped q G x b r) /\
    checkSets q G x a r = checkSets q G x b r).
Proof.
  intro E. pose proof (runs26 _ _ E) as T. split; [exact T|].
  split; [now apply run_congruence|]. split; [intro q; auto using ordered26,set26|].
  split.
  - intros q D x k p. rewrite !judge_exact.
    pose proof (set_rows_equal _ _ _ (set26 q _ _ E) D k) as H.
    unfold analyzeSets in H. now rewrite H.
  - intro q. apply set_interchange,set26,E.
Qed.
Print Assumptions ordered26.
Print Assumptions set_context.
Print Assumptions set26.
Print Assumptions coherence26.
