(* Regression proofs for REVIEW-5 at a27d851. The old judgments and
   their counterexamples remain available for comparison. *)
Require Import Core Erasure Termination Checks Tuples SizeChecks Splits
  Refinement RefinementChecks Branching BranchCompatibility.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Definition tight := TupleCases oneNumber (Or (Lit (Num 7)) Each) (Var 0).
Definition inside := TupleCases loose (AssertOne (Or (Lit (Num 7)) Each)) (Var 0).
Definition hinted := TupleCases oneNumber (AssertOne (Or (Lit (Num 7)) FilterNum)) Self.
Definition noCall := TupleCases loose
  (AssertOne (Or (Lit (Num 7)) FilterNum)) (Var 0).
Definition later :=
  LetIn Input (TupleCases loose (Lit (Num 7))
    (Then Self (Then (Var 1) (AssertOne zeroEach)))).

Example prior_limits :
  checkedCount Tuple oneNumber [] tight 1 = None /\
  checkedCount Tuple oneNumber [] inside 1 = None /\
  checkedCount Tuple loose [] (erase hinted) 1 = None /\
  checkedCount Tuple oneNumber [] (erase noCall) 0 = None.
Proof. repeat split; reflexivity. Qed.

Theorem tight_count r : countAt Tuple oneNumber [] tight r = Some single.
Proof. apply (curve_induction _ _ _ _ (fun _ => single)). intros [|n]; reflexivity. Qed.
Theorem inside_count r : countAt Tuple oneNumber [] inside r = Some single.
Proof. apply (curve_induction _ _ _ _ (fun _ => single)). intros [|n]; reflexivity. Qed.
Theorem fixed_inside r :
  countAt Number oneNumber [Tuple] (Then (Var 0) inside) r = Some single.
Proof. apply (curve_induction _ _ _ _ (fun _ => single)). intro n. cbn. rewrite Nat.sub_diag. reflexivity. Qed.

Theorem hinted_count r : countAt Tuple loose [] hinted r = Some single.
Proof.
  apply (curve_induction _ _ _ _ (fun _ => single)).
  intros [|n]; reflexivity.
Qed.
Theorem hinted_erased r : countAt Tuple loose [] (erase hinted) r = Some single.
Proof. apply countAt_erase, hinted_count. Qed.

(* The case itself used to forget the child's precise count, even
   without recursion. No change to a recursive lookup can fix that. *)
Theorem noCall_erased r : countAt Tuple oneNumber [] (erase noCall) r = Some single.
Proof.
  apply countAt_erase. apply (curve_induction _ _ _ _ (fun _ => single)).
  intros [|n]; reflexivity.
Qed.

Theorem later_count r : countAt Tuple oneNumber [] later r = Some single.
Proof.
  apply (curve_induction _ _ _ _ (fun _ => single)).
  intros [|n]; reflexivity.
Qed.

Definition base0 := Cases oneNumber (Lit (Num 0)) Self.
Theorem base0_count r : countAt Number (Number,optional) [] base0 r = Some single.
Proof.
  apply (curve_induction _ _ _ _ (fun _ => single)).
  intros [|n]; reflexivity.
Qed.

Definition twice := Then FilterNum (Or Input Input).
Example improved_report :
  checkedCount Number (Number,many) [] twice 3 = Some (B 0 (Some 2)) /\
  countAt Number (Number,many) [] twice 3 = Some (exactly 2).
Proof. split; reflexivity. Qed.

(* The successor arm restores the original input, so the call there
   cannot pass descent. Only the rank-zero query may ignore it. *)
Definition loopAboveZero := LetIn Input
  (Cases oneNumber (Lit (Num 9)) (Then (Var 0) Self)).
Example descent_is_local :
  countAt Number oneNumber [] loopAboveZero 0 = Some single /\
  countAt Number oneNumber [] loopAboveZero 1 = None /\
  run 2 loopAboveZero (Num 1) = Cut.
Proof. repeat split; reflexivity. Qed.

Definition typeFault := TupleCases oneNumber (Lit (Num 7)) Inc.
Example faults_are_local :
  countAt Tuple oneNumber [] typeFault 0 = Some single /\
  countAt Tuple oneNumber [] typeFault 1 = None /\
  run 2 typeFault (Tup [8]) = Wrong /\
  countAt Number oneNumber [Tuple] (Then (Var 0) typeFault) 0 = None.
Proof. repeat split; reflexivity. Qed.

Example failed_obligations :
  countAt Tuple oneNumber [] badBase 1 = None /\
  countAt Number oneNumber [] broken 0 = None /\
  countAt Tuple (Number,zero) [] (Then (AssertOne FilterNum) (Fail Number)) 1 = None /\
  countAt Number oneNumber [] Self 0 = None /\
  countAt Number (Number, B 2 (Some 1)) [] Input 0 = None /\
  countAt Number oneNumber [] (One (Or Input (AssertOne (Fail Number)))) 0 = None.
Proof. repeat split; reflexivity. Qed.

(* As in oneOrTwo, the join merges offsets 1 and 2. At rank two
   the result can be empty or nonempty, so both arms must check. *)
Definition mixed := TupleCases oneNumber (Lit (Num 0))
  (TupleCases oneNumber (Var 0) (One (Then (Or Input (ConsVar 0)) inside))).
Example mixed_checked :
  countAt Tuple oneNumber [] mixed 2 = Some single /\
  countAt Tuple oneNumber [] mixed 10 = Some single /\
  countAt Tuple (Tuple,B 1 None) [] (All inside) 4 = Some single /\
  countAt Tuple (Tuple,optional) [] evenLength 8 = Some single /\
  countAt Tuple (Tuple,optional) [] evenLength 9 = Some zero /\
  countAt Tuple (Tuple,many) [] oneOrTwo 2 = Some (B 0 (Some 2)).
Proof. repeat split; reflexivity. Qed.

(* The new reporting path retains the split count for every length. *)
Theorem split_count r : countAt Tuple atLeastOne [] splitBody r = Some (exactly (S r)).
Proof.
  apply (curve_induction _ _ _ _ (fun n => exactly (S n))).
  intros [|n]; [reflexivity|]. cbn. rewrite Nat.sub_0_r.
  unfold plus, times, meet, exactly, single. simpl.
  repeat rewrite Nat.add_0_r. repeat rewrite Nat.mul_1_r. reflexivity.
Qed.

Print Assumptions tight_count.
Print Assumptions inside_count.
Print Assumptions fixed_inside.
Print Assumptions hinted_erased.
Print Assumptions noCall_erased.
Print Assumptions later_count.
Print Assumptions base0_count.
Print Assumptions split_count.
