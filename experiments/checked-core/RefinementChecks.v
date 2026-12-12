(* REVIEW-4 at 185773f. The old interval pass remains a sufficient
   condition. These examples exercise the additional proof obligations. *)
Require Import Core Erasure Termination Productivity Checks Tuples SizeChecks Splits Refinement.
From Coq Require Import List Arith Lia.
Import ListNotations.

(* Each on the empty tuple produces no answers. The enclosing annotation
   permits many, so only the size pass can prove the exact upper bound. *)
Definition loose := (Number, B 1 None).
Definition zeroEach := TupleCases loose (Or (Lit (Num 7)) Each) (Var 0).
Example original_gate :
  accepts Tuple oneNumber zeroEach = false /\
  accepts Tuple loose zeroEach = true /\
  accepts Tuple loose (AssertOne zeroEach) = false.
Proof. split; [reflexivity|split; reflexivity]. Qed.

Theorem stronger_fit : Certified Tuple oneNumber [] zeroEach.
Proof. right. intros [|n]; reflexivity. Qed.
Theorem stronger_assert : Certified Tuple oneNumber [] (AssertOne zeroEach).
Proof. right. intros [|n]; reflexivity. Qed.
Example nested_assert : Certified Tuple oneNumber [] (Then (AssertOne zeroEach) Inc).
Proof. right. intros [|n]; reflexivity. Qed.
Example check_empty : run 1 (AssertOne zeroEach) (Tup []) = ret (Num 7).
Proof. reflexivity. Qed.
Example check_nonempty : run 1 (AssertOne zeroEach) (Tup [4;5]) = ret (Num 4).
Proof. reflexivity. Qed.

(* An inner assertion checks the recursive result at the smaller rank. *)
Definition recursiveSeven :=
  AssertOne (TupleCases loose (Or (Lit (Num 7)) Each) Self).
Example recursive_certificate : Certified Tuple oneNumber [] recursiveSeven.
Proof. right. intros [|n]; [reflexivity|]. cbn. now rewrite Nat.sub_0_r, Nat.eqb_refl. Qed.
Example recursive_run : run 3 recursiveSeven (Tup [4;5]) = ret (Num 7).
Proof. reflexivity. Qed.

(* One rank alone does not establish safety. Rank 1 assumes that the
   recursive call at rank 0 meets the declaration, but the base faults. *)
Definition badBase := AssertOne (TupleCases (Number,many) (Fail Number) Self).
Example circular_evidence :
  row Tuple oneNumber [] badBase 1 = true /\
  row Tuple oneNumber [] badBase 0 = false /\
  checkedCount Tuple oneNumber [] badBase 1 = None /\
  run 2 badBase (Tup [9]) = Wrong.
Proof. repeat split; reflexivity. Qed.

Definition broken := AssertOne (Fail Number).
Example raw_is_single r : indexCounts (compileSizes [] broken) r = single.
Proof. reflexivity. Qed.
Example broken_rejected r : row Number oneNumber [] broken r = false.
Proof. reflexivity. Qed.
Example failed_assertion : checkedCount Number oneNumber [] broken 0 = None.
Proof. reflexivity. Qed.
Example buried_rejected :
  checkedCount Tuple (Number,zero) [] (Then (AssertOne FilterNum) (Fail Number)) 1 = None.
Proof. reflexivity. Qed.
Example wrong_shape : checkedCount Tuple oneNumber [] (AssertOne Inc) 0 = None.
Proof. reflexivity. Qed.
Example too_many : checkedCount Number oneNumber [] (AssertOne (Or Input Input)) 2 = None.
Proof. reflexivity. Qed.
Example inconsistent_declaration :
  checkedCount Tuple (Number,B 2 (Some 1)) [] zeroEach 2 = None.
Proof. reflexivity. Qed.
Example unguarded : checkedCount Number oneNumber [] Self 2 = None.
Proof. reflexivity. Qed.
Example stream_still_productive :
  productive Number (Number,many) fromHere = true /\
  checkedCount Number (Number,many) [] fromHere 2 = None.
Proof. split; reflexivity. Qed.

(* Both sides contribute. The ordinary pass knows the number input
   passes FilterNum. The size pass alone would give [0,1]. *)
Example numeric_filter r :
  checkedCount Number oneNumber [] FilterNum r = Some single.
Proof. reflexivity. Qed.
Example first_at_zero : checkedCount Tuple loose [] zeroEach 0 = Some single.
Proof. reflexivity. Qed.
Example suffix_in_scope :
  checkedCount Tuple oneTuple [Tuple] (AssertOne forwardAppend) 3 = Some single.
Proof. reflexivity. Qed.
Example split_at_two : checkedCount Tuple atLeastOne [] splitBody 2 = Some (exactly 3).
Proof. reflexivity. Qed.

(* The finite certificate is intentionally scoped. The singleton case
   fails here, even though the empty case checks and returns one value. *)
Definition emptyOnly := TupleCases (Number,many) (Lit (Num 1)) (Fail Number).
Example rank_scope :
  checkedCount Tuple oneNumber [] emptyOnly 0 = Some single /\
  checkedCount Tuple oneNumber [] emptyOnly 1 = None /\
  ~ Certified Tuple oneNumber [] emptyOnly.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  intro C. pose proof (proj1 (certified_through _ _ _ _) C 1) as H. discriminate.
Qed.

(* A genuine recursive certificate can be used at any depth and on
   every tuple of naturals. No test of finitely many ranks is used. *)
Theorem recursive_safe xs n :
  good Number single (run n recursiveSeven (Tup xs)) /\
  (length xs < n -> complete (run n recursiveSeven (Tup xs))).
Proof.
  pose proof (certified_sound _ _ _ [] _ (Forall2_nil _) recursive_certificate (Tup xs) n I)
    as [[S0 C] F].
  apply meet_spec in C. split; [split; [exact S0|exact (proj1 C)]|exact F].
Qed.
Example recursive_erasure xs n : length xs < n ->
  run n recursiveSeven (Tup xs) = run n (erase recursiveSeven) (Tup xs).
Proof.
  pose proof (proj1 (certified_through _ _ _ _) recursive_certificate (length xs)) as E.
  exact (proj2 (verified_erasure _ _ _ [] _ _ (Forall2_nil _) E (Tup xs) n I (Nat.le_refl _))).
Qed.

(* Two calls at the same smaller rank with zero answers. This used
   to take exponential time even though every interval is [0,0]. *)
Definition noAnswers := Cases (Number,many) (Fail Number) (Or Self Self).
Theorem double_empty r : indexCounts (compileSizes [] noAnswers) r = zero.
Proof.
  apply (index_unique [] noAnswers eq_refl (fun _ => zero)).
  intros [|n]; reflexivity.
Qed.
Example shared_calls :
  checkedCount Number (Number,many) [] noAnswers 600 = Some zero.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions stronger_fit.
Print Assumptions stronger_assert.
Print Assumptions recursive_safe.
Print Assumptions recursive_erasure.
Print Assumptions double_empty.

(* The public query retains the exact result of the split recurrence
   for every length, including zero. *)
Theorem checked_splits r :
  checkedCount Tuple atLeastOne [] splitBody r = Some (exactly (S r)).
Proof.
  change (Some (meet (B 1 None) (splitIndex r)) = Some (exactly (S r))).
  rewrite split_formula. reflexivity.
Qed.
Print Assumptions checked_splits.
