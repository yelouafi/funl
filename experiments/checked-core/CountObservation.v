(* Eight unbounded naturals, one lower and one upper endpoint per atom.
   Store their binary digits in parallel, least significant column first.
   A comparison of two sums is regular: sufficiently large differences
   stay decisive however many low digits have yet to be read. *)
Require Import CheckedCore ClassCircuit FiniteObservation.
From Coq Require Import List Arith ZArith Lia.
Import ListNotations.

Definition allFour {A} (l : list A) :=
  map (fun p => Four (fst (fst p)) (snd (fst p)) (fst (snd p)) (snd (snd p)))
    (list_prod (list_prod l l) (list_prod l l)).
Lemma fullFour {A} (l : list A) : (forall a, In a l) -> forall t, In t (allFour l).
Proof.
  intros F [a b c d]. apply in_map_iff. exists ((a,b),(c,d)).
  split; [reflexivity|repeat apply in_prod; auto].
Qed.
Definition slot := (atom * bool)%type.
Definition column := four (bool * bool).
Definition columns8 := allFour (list_prod [true;false] [true;false]).
Lemma columns_full : forall c : column, In c columns8.
Proof. apply fullFour. intros [[] []]; apply in_prod; simpl; auto. Qed.
Definition word := list column.
Definition bit (i : slot) (d : column) :=
  let p := atRow d (fst i) in Nat.b2n (if snd i then fst p else snd p).
Fixpoint readNat i (w : word) :=
  match w with [] => 0 | d::v => bit i d + 2 * readNat i v end.

Lemma encode_bounded n (f : slot -> nat) :
  (forall i, f i <= n) -> exists w, forall i, readNat i w = f i.
Proof.
  induction n in f |- *; intro B.
  - exists []. intro i. specialize (B i). cbn. lia.
  - destruct (IHn (fun i => Nat.div2 (f i))) as [w H].
    { intro i. apply Nat.div2_decr. auto. }
    exists (pack (fun x => (Nat.odd (f (x,true)),Nat.odd (f (x,false)))) :: w).
    intro i. cbn [readNat]. rewrite H, Nat.add_comm. symmetry.
    replace (bit i _) with (Nat.b2n (Nat.odd (f i))) by (destruct i as [[] []]; reflexivity).
    apply Nat.div2_odd.
Qed.
Lemma encode (f : slot -> nat) : exists w, forall i, readNat i w = f i.
Proof.
  apply (encode_bounded (f (Zero,true) + f (Zero,false) + f (Pos,true) + f (Pos,false)
    + f (Empty,true) + f (Empty,false) + f (Cons,true) + f (Cons,false)) f).
  intros [[] []]; lia.
Qed.

(* Repeated slots are coefficients. No multiplication of variables. *)
Definition linear := list slot.
Fixpoint total (l : linear) w :=
  match l with [] => 0 | i::r => readNat i w + total r w end.
Lemma total_nil l : total l [] = 0.
Proof. induction l; simpl; auto. Qed.
Lemma total_app l r w : total (l ++ r) w = total l w + total r w.
Proof. induction l; simpl; lia. Qed.
Lemma total_step l d w : total l (d::w) = total l [d] + 2 * total l w.
Proof. induction l; simpl; lia. Qed.
Lemma digit_bound l d : total l [d] <= length l.
Proof.
  induction l; [reflexivity|]. cbn [total readNat length]. unfold bit.
  destruct (if snd a then _ else _); cbn [Nat.b2n]; lia.
Qed.

Local Open Scope Z_scope.
Definition clip m x := Z.max (-m) (Z.min m x).
Lemma clip_bound m x : 0 < m -> -m <= clip m x <= m.
Proof. unfold clip. lia. Qed.
Lemma clip_step m x d : -m < d < m ->
  clip m (d + 2 * clip m x) = clip m (d + 2 * x).
Proof. unfold clip. lia. Qed.
Definition interval m := map (fun n => Z.of_nat n - m) (seq 0 (Z.to_nat (2*m+1))).
Lemma interval_in m x : -m <= x <= m -> In x (interval m).
Proof.
  intro B. apply in_map_iff. exists (Z.to_nat (x+m)). rewrite in_seq. split; lia.
Qed.

Section Comparison.
Variable l r : linear.
Definition margin := 1 + Z.of_nat (length l) + Z.of_nat (length r).
Definition delta w := Z.of_nat (total l w) - Z.of_nat (total r w).
Definition advance d s := clip margin (delta [d] + 2 * s).
Lemma read_delta w :
  fold_right advance 0 w = clip margin (delta w).
Proof.
  induction w as [|d w IH].
  - unfold delta, margin, clip. rewrite !total_nil. cbn [fold_right]. lia.
  - cbn [fold_right]. unfold advance at 1. rewrite IH.
    rewrite clip_step.
    + f_equal. unfold delta. rewrite (total_step l d w), (total_step r d w). lia.
    + unfold margin, delta. pose proof (digit_bound l d). pose proof (digit_bound r d). lia.
Qed.
Definition compare_sums : regular (fun w => (total l w <= total r w)%nat).
Proof.
  refine (@Machine column _ Z Z.eq_dec (delay (length (interval margin))) 0 advance
    (fun z => Z.leb z 0) _ _).
  - exists (interval margin). rewrite size_delay. split; [reflexivity|].
    intro w. rewrite read_delta. apply interval_in, clip_bound. unfold margin. lia.
  - intro w. rewrite Z.leb_le, read_delta. unfold margin, delta, clip. lia.
Defined.
End Comparison.
Local Close Scope Z_scope.
Print Assumptions compare_sums.
