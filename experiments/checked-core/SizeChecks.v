(* Consequences of the size pass and regression tests from REVIEW-3. *)
Require Import Core Termination Productivity Tuples.
From Coq Require Import List Arith Lia.
Import ListNotations.

(* Dropping two elements then restoring one is a strict decrease.
   Restoring the only element removed is not. *)
Definition twoDown :=
  TupleCases oneTuple Input (TupleCases oneTuple Input (Then (ConsVar 0) Self)).
Example twoDown_total : total Tuple oneTuple twoDown = true.
Proof. reflexivity. Qed.
Example twoDown_productive : productive Tuple oneTuple twoDown = true.
Proof. reflexivity. Qed.
Example rebuilt_rejected : inferCounts Tuple oneTuple [] rebuild = None.
Proof. reflexivity. Qed.
Example numeric_two_down :
  total Number (Number,single)
    (Cases (Number,single) Input (Cases (Number,single) Input (Then Inc Self))) = true.
Proof. reflexivity. Qed.
Example one_tail : total Tuple oneTuple (TupleCases oneTuple Input (Then (One Input) Self)) = true.
Proof. reflexivity. Qed.
Example through_choice :
  total Tuple (Tuple,many)
    (TupleCases (Tuple,many) Input (LetIn (Or Input Input) (Then (Var 0) Self))) = true.
Proof. reflexivity. Qed.
Example fixed_not_smaller :
  inferCounts Tuple oneTuple [Tuple] (TupleCases oneTuple Input (Then (Var 1) Self)) = None.
Proof. reflexivity. Qed.
Example append_fixed :
  inferCounts Tuple oneTuple [Tuple] forwardAppend =
    Some (indexCounts (compileSizes [Tuple] forwardAppend)).
Proof. reflexivity. Qed.
Example unsafe_rejected : inferCounts Any oneTuple [] twoDown = None.
Proof. reflexivity. Qed.
Example exactly_two : total Tuple (Tuple,B 2 (Some 2)) (Or Input Input) = true.
Proof. reflexivity. Qed.

(* Re-enumerating the original tuple for each item gives n squared.
   No recursion or element values are needed to infer this count. *)
Definition grid := LetIn Each Each.
Example grid_inferred :
  inferCounts Tuple (Number,many) [] grid = Some (indexCounts (compileSizes [] grid)).
Proof. reflexivity. Qed.
Theorem grid_formula r : indexCounts (compileSizes [] grid) r = exactly (r * r).
Proof.
  change (times (exactly (r - 0)) (exactly (r - 0)) = exactly (r * r)).
  rewrite Nat.sub_0_r. now destruct r.
Qed.

(* Nonmonotone counts. A call two tails down must use the curve at
   length n-2. Using the bound at n-1 would predict zero on [1;2]. *)
Definition evenLength :=
  TupleCases (Tuple,optional) Input (TupleCases (Tuple,optional) (Fail Tuple) Self).
Definition evenIndex := indexCounts (compileSizes [] evenLength).
Example even_checked : inferCounts Tuple (Tuple,optional) [] evenLength = Some evenIndex.
Proof. reflexivity. Qed.
Theorem even_formula r : evenIndex r = if Nat.even r then single else zero.
Proof.
  apply (index_unique [] evenLength eq_refl (fun n => if Nat.even n then single else zero)).
  intros [|[|n]]; try reflexivity. simpl. now rewrite Nat.sub_0_r.
Qed.

(* The two alternatives feed ranks n-2 and n-1 into the same call.
   We lose their exact offsets, but retain a lower bound on descent. *)
Definition oneOrTwo :=
  TupleCases (Tuple,many) Input
    (TupleCases (Tuple,many) (Fail Tuple) (Then (Or Input (ConsVar 0)) Self)).
Definition eitherIndex := indexCounts (compileSizes [] oneOrTwo).
Example either_checked : inferCounts Tuple (Tuple,many) [] oneOrTwo = Some eitherIndex.
Proof. reflexivity. Qed.
Example unequal_gaps : merge (Exact 2) (Exact 1) = AtLeast 1.
Proof. reflexivity. Qed.
Example conservative_count :
  eitherIndex 2 = B 0 (Some 2) /\ run 3 oneOrTwo (Tup [1;2]) = ret (Tup []).
Proof. split; reflexivity. Qed.

(* The static signature permits any nonzero number of answers.
   The indexed analysis gives both endpoints as n+1. *)
Definition prefixes :=
  TupleCases (Tuple,B 1 None) (Lit (Tup []))
    (Or (Lit (Tup [])) (Then Self (ConsVar 0))).
Definition prefixIndex := indexCounts (compileSizes [] prefixes).
Example prefixes_inferred : inferCounts Tuple (Tuple,B 1 None) [] prefixes = Some prefixIndex.
Proof. reflexivity. Qed.
Theorem prefix_formula r : prefixIndex r = exactly (S r).
Proof.
  apply (index_unique [] prefixes eq_refl (fun n => exactly (S n))).
  intros [|n]; [reflexivity|]. simpl. rewrite Nat.sub_0_r.
  unfold times, upperProduct, plus, exactly, single, lift2. simpl. now rewrite !Nat.mul_1_r.
Qed.
Theorem prefixes_count xs n : length xs < n ->
  size (run n prefixes (Tup xs)) = S (length xs).
Proof.
  intro N. exact (indexed_exact _ _ _ [] _ _ (Tup xs) n _ (Forall2_nil _)
    prefixes_inferred I N (prefix_formula (length xs))).
Qed.

Definition suffixes := Or Input (TupleCases (Tuple,many) (Fail Tuple) Self).
Definition suffixIndex := indexCounts (compileSizes [] suffixes).
Example suffixes_inferred : inferCounts Tuple (Tuple,many) [] suffixes = Some suffixIndex.
Proof. reflexivity. Qed.
Theorem suffix_formula r : suffixIndex r = exactly (S r).
Proof.
  apply (index_unique [] suffixes eq_refl (fun n => exactly (S n))).
  intros [|n]; [reflexivity|]. simpl. now rewrite Nat.sub_0_r.
Qed.

Print Assumptions even_formula.
Print Assumptions prefixes_count.
Print Assumptions suffix_formula.
