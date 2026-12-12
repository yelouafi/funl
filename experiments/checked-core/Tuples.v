(* Structural recursion over arbitrary finite tuples. *)
Require Import Core Termination Productivity.
From Coq Require Import List Arith Lia.
Import ListNotations.

Definition oneTuple := (Tuple, single).

(* For h :: xs, the input becomes xs and local 0 holds h.
   Save the incremented head while the recursive call processes xs. *)
Definition mapSucc :=
  TupleCases oneTuple Input
    (LetIn (Then (Var 0) Inc) (Then Self (ConsVar 0))).
Example mapSucc_total : total Tuple oneTuple mapSucc = true.
Proof. reflexivity. Qed.
Theorem mapSucc_exact xs : forall n, length xs < n ->
  run n mapSucc (Tup xs) = ret (Tup (map S xs)).
Proof.
  unfold run. induction xs as [|h xs IH]; intros [|n] N; simpl in N; try lia.
  - reflexivity.
  - simpl. rewrite (IH n ltac:(lia)). reflexivity.
Qed.

(* Save the tail at 0 before inspecting the head at 1. Both arms
   recover the tail from the same local for the recursive call. *)
Definition dropZeros :=
  TupleCases oneTuple Input
    (LetIn Input (Then (Var 1)
      (Cases oneTuple (Then (Var 0) Self)
                      (Then (Var 0) (Then Self (ConsVar 1)))))).
Example dropZeros_total : total Tuple oneTuple dropZeros = true.
Proof. reflexivity. Qed.
Theorem dropZeros_exact xs : forall n, length xs < n ->
  run n dropZeros (Tup xs) = ret (Tup (filter (fun h => negb (Nat.eqb h 0)) xs)).
Proof.
  unfold run. induction xs as [|h xs IH]; intros [|n] N; simpl in N; try lia.
  - reflexivity.
  - destruct h; simpl; rewrite (IH n ltac:(lia)); reflexivity.
Qed.

Definition sumTuple :=
  TupleCases (Number, single) (Lit (Num 0)) (Then Self (AddVar 0)).
Example sumTuple_total : total Tuple (Number, single) sumTuple = true.
Proof. reflexivity. Qed.
Theorem sumTuple_exact xs : forall n, length xs < n ->
  run n sumTuple (Tup xs) = ret (Num (fold_right Nat.add 0 xs)).
Proof.
  unfold run. induction xs as [|h xs IH]; intros [|n] N; simpl in N; try lia.
  - reflexivity.
  - simpl. rewrite (IH n ltac:(lia)), Nat.add_comm. reflexivity.
Qed.

(* The suffix is a fixed argument, passed unchanged at every depth.
   In the empty arm it is local 0. The nonempty arm shadows it with h. *)
Definition forwardAppend :=
  TupleCases oneTuple (Var 0) (Then Self (ConsVar 0)).
Example forwardAppend_total : totalIn Tuple oneTuple [Tuple] forwardAppend = true.
Proof. reflexivity. Qed.
Theorem forwardAppend_exact xs ys : forall n, length xs < n ->
  runIn [Tup ys] n forwardAppend (Tup xs) = ret (Tup (xs ++ ys)).
Proof.
  induction xs as [|h xs IH]; intros [|n] N; simpl in N; try lia.
  - reflexivity.
  - simpl. rewrite (IH n ltac:(lia)). reflexivity.
Qed.

(* The depth bound is tight and independent of the suffix. *)
Theorem forwardAppend_cut xs ys : forall n, n <= length xs ->
  runIn [Tup ys] n forwardAppend (Tup xs) = Cut.
Proof.
  induction xs as [|h xs IH]; intros [|n] N; simpl in N; try lia; try reflexivity.
  simpl. rewrite (IH n ltac:(lia)). reflexivity.
Qed.

(* Search retains the order of the tuple, including duplicates. *)
Definition enumerateTuple := TupleCases (Number, many) (Fail Number) (Or (Var 0) Self).
Example enumerate_total : total Tuple (Number, many) enumerateTuple = true.
Proof. reflexivity. Qed.
Theorem enumerate_exact xs : forall n, length xs < n ->
  run n enumerateTuple (Tup xs) = items xs.
Proof.
  unfold run. induction xs as [|h xs IH]; intros [|n] N; simpl in N; try lia.
  - reflexivity.
  - simpl. now rewrite (IH n ltac:(lia)).
Qed.

(* A head need not be smaller. Restoring the original tuple can loop. *)
Example head_not_smaller : ~ tracks (rank (Tup [9])) (AtLeast 1) (Num 9).
Proof. simpl. lia. Qed.
Example head_unknown :
  descends (compileSizes [] (TupleCases oneTuple Input (Then (Var 0) Self))) = false.
Proof. reflexivity. Qed.
Definition rebuild := TupleCases oneTuple Input (Then (ConsVar 0) Self).
Example rebuild_safe : accepts Tuple oneTuple rebuild = true.
Proof. reflexivity. Qed.
Example rebuild_rejected : productive Tuple oneTuple rebuild = false.
Proof. reflexivity. Qed.
Lemma rebuild_cut n : run n rebuild (Tup [9]) = Cut.
Proof.
  induction n; [reflexivity|].
  change (append (run n rebuild (Tup [9])) Done = Cut). now rewrite IHn.
Qed.
(* Emitting the reconstructed tuple before recurring makes it productive. *)
Definition repeatNonempty :=
  TupleCases (Tuple, many) (Fail Tuple) (Or (ConsVar 0) (Then (ConsVar 0) Self)).
Example repeatNonempty_productive : productive Tuple (Tuple, many) repeatNonempty = true.
Proof. reflexivity. Qed.
Example repeatNonempty_prefix :
  run 2 repeatNonempty (Tup [9]) = Give (Tup [9]) (Give (Tup [9]) Cut).
Proof. reflexivity. Qed.
Example repeatNonempty_empty : run 1 repeatNonempty (Tup []) = Done.
Proof. reflexivity. Qed.

Example suffix_unknown :
  totalIn Tuple oneTuple [Tuple] (TupleCases oneTuple Input (Then (Var 1) Self)) = false.
Proof. reflexivity. Qed.
Example head_out_of_scope :
  accepts Tuple (Number, single) (TupleCases (Number, single) (Var 0) (Var 0)) = false.
Proof. reflexivity. Qed.
Example tuple_as_head :
  accepts Tuple oneTuple (LetIn Input (ConsVar 0)) = false.
Proof. reflexivity. Qed.
Example wrong_match_rejected : accepts Any oneTuple mapSucc = false.
Proof. reflexivity. Qed.
Example wrong_match_fault : run 1 mapSucc (Num 2) = Wrong.
Proof. reflexivity. Qed.
Example invalid_tuple_annotation :
  accepts Tuple oneTuple (TupleCases (Tuple, B 2 (Some 1)) Self Self) = false.
Proof. reflexivity. Qed.

Print Assumptions mapSucc_exact.
Print Assumptions dropZeros_exact.
Print Assumptions sumTuple_exact.
Print Assumptions forwardAppend_exact.
Print Assumptions forwardAppend_cut.
Print Assumptions enumerate_exact.

(* REVIEW-3. These two operations already work at depth one without
   tuple matching. Reversal uses position and a recursive traversal. *)
(* The suffix is a runtime input, fixed for the duration of the run. *)
Example missing_suffix : accepts Tuple oneTuple forwardAppend = false.
Proof. reflexivity. Qed.
Example missing_suffix_fault : run 1 forwardAppend (Tup []) = Wrong.
Proof. reflexivity. Qed.

Lemma collect_append xs ys :
  collect (append (items xs) (items ys)) = ret (Tup (xs ++ ys)).
Proof.
  induction xs as [|x xs IH]; simpl.
  - induction ys; simpl; [reflexivity|now rewrite IHys].
  - now rewrite IH.
Qed.

Definition flatAppend := All (Or Each (Then (Var 0) Each)).
Example flat_total : totalIn Tuple oneTuple [Tuple] flatAppend = true.
Proof. reflexivity. Qed.
Lemma append_done xs : append (items xs) Done = items xs.
Proof. induction xs; simpl; congruence. Qed.
Lemma flat_exact xs ys n : runIn [Tup ys] (S n) flatAppend (Tup xs) = ret (Tup (xs ++ ys)).
Proof. simpl. rewrite append_done. apply collect_append. Qed.

(* Zero filtering also needs no tuple destructor. *)
Definition flatFilter :=
  All (Then Each (LetIn Input (Cases (Number, optional) (Fail Number) (Var 0)))).
Example filter_total : total Tuple oneTuple flatFilter = true.
Proof. reflexivity. Qed.
Lemma flat_filter_exact xs :
  run 1 flatFilter (Tup xs) = ret (Tup (filter (fun h => negb (Nat.eqb h 0)) xs)).
Proof.
  unfold run, flatFilter. induction xs as [|[|h] xs IH]; simpl in *;
    [reflexivity|assumption|now rewrite IH].
Qed.

Definition reverseBody := TupleCases oneTuple Input (All (Or (Then Self Each) (Var 0))).
Example reverse_total : total Tuple oneTuple reverseBody = true.
Proof. reflexivity. Qed.
Theorem reverse_exact xs : forall n, length xs < n ->
  run n reverseBody (Tup xs) = ret (Tup (rev xs)).
Proof.
  unfold run. induction xs as [|h xs IH]; intros [|n] H; simpl in H; try lia.
  - reflexivity.
  - simpl. rewrite (IH n ltac:(lia)). simpl. rewrite append_done.
    exact (collect_append (rev xs) [h]).
Qed.

(* swap first two elements: needs two heads in scope *)
Definition swap2 :=
  TupleCases oneTuple Input
    (TupleCases oneTuple (ConsVar 0) (Then (ConsVar 1) (ConsVar 0))).
Example swap2_ok : total Tuple oneTuple swap2 = true /\ run 1 swap2 (Tup [1;2;3]) = ret (Tup [2;1;3]).
Proof. split; reflexivity. Qed.

Print Assumptions flat_filter_exact.
Print Assumptions reverse_exact.
