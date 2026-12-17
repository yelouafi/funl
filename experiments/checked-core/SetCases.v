(* Review 20, schemas 1 to 6. A case split runs exactly one branch.
   All three collectors commute with that choice. This argument does
   not apply to Or, which can run both alternatives. *)
Require Import Erasure Sizes BranchCompatibility ContractLaws PathLaws Review7Checks.
Require Export SetCollectors.
From Coq Require Import Arith Bool.

Inductive isCollector : (expr -> expr) -> Prop :=
| first_collector : isCollector One
| assert_collector : isCollector AssertOne
| all_collector : isCollector All.

(* A checked assertion or a completed collection returns one value.
   Describe it as a first answer so that deliver_join applies to all
   three collectors. These are proof definitions only. *)
Definition assertedView p :=
  match p with
  | Out s b => if subcount b single then Found s true else Risk
  | _ => Risk
  end.
Definition collectedView p :=
  match p with
  | Quiet => Found (Tups Low) true
  | Out (Nums _) b => Found (Tups (if 1 <=? lo b then High else Pair)) true
  | _ => Risk
  end.

Lemma hull_test a b c :
    subcount (hull a b) c = (subcount a c && subcount b c).
Proof.
  apply eq_true_iff_eq. rewrite andb_true_iff. split.
  - intro H. split; eapply subcount_trans; [apply hull_left|exact H|apply hull_right|exact H].
  - intros [A B]. now apply hull_sub.
Qed.
Lemma asserted_join p r :
  assertedView (joinOut p r) = joinFirst (assertedView p) (assertedView r).
Proof.
  destruct p as [| |s n],r as [| |t m]; cbn [joinOut assertedView];
    rewrite ?hull_test; try destruct (subcount n single);
    try destruct (subcount m single); reflexivity.
Qed.
Lemma collected_join p r :
  collectedView (joinOut p r) = joinFirst (collectedView p) (collectedView r).
Proof.
  destruct p as [| |[] [l h]], r as [| |[] [m j]];
    try destruct l; try destruct m; reflexivity.
Qed.
Lemma assert_as_view p : assertOut p = firstOut (assertedView p).
Proof.
  destruct p as [| |s n]; try reflexivity. cbn [assertOut assertedView].
  destruct (subcount n single); reflexivity.
Qed.
Lemma gather_as_view p :
  feedCircuit (gather (totalAs Exact p)) = deliver (firstOut (collectedView p)).
Proof. destruct p as [| |s [[] h]]; try reflexivity; parts s; reflexivity. Qed.

Lemma collector_view op : isCollector op ->
  exists h : circuit -> firstView,
    h Reject = Risk /\
    (forall a b, h (Branch a b) = joinFirst (h a) (h b)) /\
    forall q e G x,
      setCircuit q (op e) G x = deliver (firstOut (h (setCircuit q e G x))).
Proof.
  intro D. destruct D.
  - exists headView. repeat split; reflexivity.
  - exists (fun a => assertedView (full a)). split; [reflexivity|]. split.
    + intros a b. apply (asserted_join (full a) (full b)).
    + intros. cbn [setCircuit]. unfold assertSet. now rewrite assert_as_view.
  - exists (fun a => collectedView (full a)). split; [reflexivity|]. split.
    + intros a b. apply (collected_join (full a) (full b)).
    + intros. cbn [setCircuit]. unfold collectRows. rewrite read_row,<- gather_as_view,full_as.
      reflexivity.
Qed.

Theorem collector_cases op t a b : isCollector op ->
  runsSame (op (Cases t a b)) (Cases t (op a) (op b)) /\
  forall q, sameSet q (op (Cases t a b)) (Cases t (op a) (op b)).
Proof.
  intro D. split.
  - destruct D; intros call env [[|n]|xs]; reflexivity.
  - destruct (collector_view _ D) as [h [R [J E]]].
    intros q G x. rewrite E. destruct x; cbn [setCircuit]; rewrite ?E, ?J, ?R;
      try apply alike_refl. apply deliver_join.
Qed.
Theorem collector_tuple_cases op t a b : isCollector op ->
  runsSame (op (TupleCases t a b)) (TupleCases t (op a) (op b)) /\
  forall q, sameSet q (op (TupleCases t a b)) (TupleCases t (op a) (op b)).
Proof.
  intro D. split.
  - destruct D; intros call env [n|[|m xs]]; reflexivity.
  - destruct (collector_view _ D) as [h [R [J E]]].
    intros q G x. rewrite E. destruct x; cbn [setCircuit]; unfold tupleBranch;
      rewrite ?E, ?R, ?J; try apply alike_refl.
    eapply alike_trans; [apply deliver_join|]. apply alike_branch; apply deliver_join.
Qed.
Print Assumptions collector_cases.
Print Assumptions collector_tuple_cases.

(* Extend only the reference discipline's rewrite relation. The older
   seven-category interpretation need not preserve the six new laws. *)
Inductive rewrite32 : expr -> expr -> Prop :=
| previous26 a b : rewrite26 a b -> rewrite32 a b
| numeric_collector op t a b : isCollector op ->
    rewrite32 (op (Cases t a b)) (Cases t (op a) (op b))
| tuple_collector op t a b : isCollector op ->
    rewrite32 (op (TupleCases t a b)) (TupleCases t (op a) (op b))
| reverse32 a b : rewrite32 a b -> rewrite32 b a
| chain32 a b c : rewrite32 a b -> rewrite32 b c -> rewrite32 a c
| inside32 a b C : context C -> rewrite32 a b -> rewrite32 (C a) (C b).

Lemma observations32 a b :
  rewrite32 a b -> runsSame a b /\ forall q, sameSet q a b.
Proof.
  intro E. induction E as [a b L|op t a b D|op t a b D|
      a b _ [A B]|a b c _ [A B] _ [F G]|a b C X _ [A B]].
  - split; [apply runs26,L|intro q; apply set26,L].
  - now apply collector_cases.
  - now apply collector_tuple_cases.
  - split; [intros call env x; symmetry; apply A|intro q; apply sameSet_sym,B].
  - split; [intros call env x; rewrite A; apply F|intro q; eapply sameSet_trans; eauto].
  - split; [now apply runs_context|intro q; now apply set_context].
Qed.

(* Review 21, schema 19 of Review 20. A numeric case split passes
   answers to the consumer in the original scope. A tuple split can
   introduce a new local, so the same proof would not apply to it. *)
Lemma then_over_cases_runs t a b c :
  runsSame (Then (Cases t a b) c) (Cases t (Then a c) (Then b c)).
Proof. intros call env [[|n]|xs]; reflexivity. Qed.
Lemma then_over_cases q t a b c :
  sameSet q (Then (Cases t a b) c) (Cases t (Then a c) (Then b c)).
Proof. intros G x. destruct x; cbn [setCircuit seqRows wire]; apply alike_refl. Qed.

Inductive rewrite33 : expr -> expr -> Prop :=
| previous32 a b : rewrite32 a b -> rewrite33 a b
| then_numeric t a b c :
    rewrite33 (Then (Cases t a b) c) (Cases t (Then a c) (Then b c))
| reverse33 a b : rewrite33 a b -> rewrite33 b a
| chain33 a b c : rewrite33 a b -> rewrite33 b c -> rewrite33 a c
| inside33 a b C : context C -> rewrite33 a b -> rewrite33 (C a) (C b).

Lemma observations33 a b :
  rewrite33 a b -> runsSame a b /\ forall q, sameSet q a b.
Proof.
  intro E. induction E as [a b L|t a b c|
      a b _ [A B]|a b c _ [A B] _ [F G]|a b C X _ [A B]].
  - now apply observations32.
  - split; [apply then_over_cases_runs|intro q; apply then_over_cases].
  - split; [intros call env x; symmetry; apply A|intro q; apply sameSet_sym,B].
  - split; [intros call env x; rewrite A; apply F|intro q; eapply sameSet_trans; eauto].
  - split; [now apply runs_context|intro q; now apply set_context].
Qed.

Definition coherent a b : Prop :=
  runsSame a b /\
  (forall fixed depth v, runIn fixed depth a v = runIn fixed depth b v) /\
  (forall q, sameSet q a b) /\
  (forall q D x k p, Judge setReading q D x a k p <-> Judge setReading q D x b k p) /\
  (forall q G x r, (SetTyped q G x a r <-> SetTyped q G x b r) /\
    checkSets q G x a r = checkSets q G x b r).
Lemma observations_coherent a b :
    runsSame a b /\ (forall q, sameSet q a b) -> coherent a b.
Proof.
  intros [R S].
  split; [exact R|]. split; [now apply run_congruence|]. split; [exact S|]. split.
  - intros q D x k p. rewrite !judge_exact. fold analyzeSets.
    now rewrite (set_rows_equal q a b (S q) D k).
  - intro q. apply set_interchange,S.
Qed.
Theorem coherence32 a b : rewrite32 a b -> coherent a b.
Proof. intro E. apply observations_coherent, observations32, E. Qed.
Theorem coherence33 a b : rewrite33 a b -> coherent a b.
Proof. intro E. apply observations_coherent, observations33, E. Qed.

Print Assumptions coherence32.
Print Assumptions then_over_cases_runs.
Print Assumptions then_over_cases.
Print Assumptions coherence33.
