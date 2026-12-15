(* Instantiate the rules with the seven original categories. Connect
   them to the existing ordered checker, unchanged. *)
Require Export OrderedRules.
From Coq Require Import List Bool.
Import ListNotations.

Definition scaleCell n (p : cell) : cell := (scale n (fst p), repeatFront n (snd p)).
Definition giveCell p k : cell :=
  (feed p (whole k),
   match p with
   | Unproved => Unsafe | Silent => Miss
   | Stream c b => repeatFront b (rangeFront c (prefix k)) end).
Definition orderedReading := Reading (Silent,Miss) (Unproved,Unsafe) initial
  plusCell joinCell scaleCell
  (fun p => giveCell (frontEffect (snd p)))
  (fun p => giveCell (gather (fst p)))
  (fun p => giveCell (ensure (fst p))) fst.
Lemma giveCell_ok p k : giveCell p k = observe (feedCircuit p) k.
Proof.
  destruct p as [| |[x|[| |]] b]; try reflexivity.
Qed.
Lemma offer_cell p k : offer orderedReading p k = observe (feedCircuit p) k.
Proof.
  destruct p as [| |[x|[| |]] b]; try reflexivity.
  destruct x; reflexivity.
Qed.
Lemma observe_read k x : observe (Read x) k = atRow k x.
Proof. unfold observe, whole, prefix. cbn [evalCircuit scan]. rewrite entry. now destruct (atRow k x). Qed.
Lemma old_search q e : forall G k, solveRows orderedReading q e G k = analyze q e G k.
Proof.
  induction e; intros G k; cbn [solveRows analyze].
  all: try solve [now rewrite IHe1,IHe2 | now rewrite IHe2,IHe1].
  all: try solve [apply four_equal; intro x; rewrite ?pack_row;
    unfold addRow, consRow; cbn [compile]; try destruct (nth_error G index) as [[| | |]|];
    destruct x; cbn [numOnly]; rewrite ?observe_read; reflexivity].
  all: try solve [apply four_equal; intro x; unfold collectCells; rewrite !pack_row,IHe; apply giveCell_ok].
  - apply four_equal. intro x. rewrite !pack_row. destruct x; try reflexivity; apply offer_cell.
  - apply four_equal. intro x. rewrite !pack_row,IHe1. f_equal. f_equal.
    apply four_equal. intro y. rewrite !pack_row,IHe2. reflexivity.
  - now rewrite IHe1,!IHe2.
Qed.
Definition OrderedDerivable := Derivable orderedReading.
Theorem ordered_rules q G x e r :
  OrderedDerivable q G x e r <-> OrderedTyped q G x e r.
Proof.
  unfold OrderedDerivable. rewrite derivable_iff. split; intros H D a V W;
    specialize (H D a V W); rewrite old_search, analyze_exact in *; exact H.
Qed.
Theorem ordered_decision q G x e r : checkOrdered q G x e r = true <->
  valid q = true /\ valid r = true /\ OrderedDerivable q G x e r.
Proof. rewrite ordered_rules. apply checkOrdered_exact. Qed.
Print Assumptions ordered_rules.
Print Assumptions ordered_decision.
