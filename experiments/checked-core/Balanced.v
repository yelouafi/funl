(* A limit of regular descriptions of answer sequences. Each successor
   surrounds the recursive answers with a number and a tuple. These
   theorems characterize the runs. The non-regularity argument is in
   VERSE-CONSTRAINTS.md. *)
Require Import Core.
From Coq Require Import List Arith.
Import ListNotations.

Definition nLetter := Num 0.
Definition tLetter := Tup [].
Definition balanced :=
  Cases (Any, many) (Fail Any) (Or (Lit nLetter) (Or Self (Lit tLetter))).

Definition word (xs : list value) := fold_right Give Done xs.
Lemma word_append xs ys :
  append (word xs) (word ys) = word (xs ++ ys).
Proof. induction xs; simpl; congruence. Qed.
Theorem balanced_runs n k : run (S n + k) balanced (Num n) =
  word (repeat nLetter n ++ repeat tLetter n).
Proof.
  induction n as [|n IH]; [reflexivity|].
  change ((Give nLetter (append (run (S n + k) balanced (Num n)) (word [tLetter]))) =
    (word (nLetter :: (repeat nLetter n ++ repeat tLetter (S n))))).
  rewrite IH, word_append, <- app_assoc.
  replace (repeat tLetter (S n)) with (repeat tLetter n ++ [tLetter]).
  - reflexivity.
  - rewrite <- Nat.add_1_r. apply repeat_app || (symmetry; apply repeat_app).
Qed.
Theorem balanced_cut d n : d <= n -> run d balanced (Num n) =
  fold_right Give Cut (repeat nLetter d).
Proof.
  revert n. induction d; intros [|n] L; try reflexivity; [inversion L|].
  change (Give nLetter (append (run d balanced (Num n)) (ret tLetter)) =
    Give nLetter (fold_right Give Cut (repeat nLetter d))).
  rewrite IHd by now apply le_S_n. f_equal.
  clear L IHd. induction d; simpl; congruence.
Qed.
Print Assumptions balanced_runs.
Print Assumptions balanced_cut.
