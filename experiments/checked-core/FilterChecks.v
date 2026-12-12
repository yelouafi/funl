(* The same Core.expr programs in the old and new analyses. *)
Require Import Core Termination Branching ShapeCounts FilterCoherence.
From Coq Require Import List.
Import ListNotations.

Definition perLeafNNT :=
  Or (filtered (Lit (Num 1))) (Or (filtered (Lit (Num 2))) (filtered (Lit (Tup [])))).
Definition perLeafNTT :=
  Or (filtered (Lit (Num 1))) (Or (filtered (Lit (Tup []))) (filtered (Lit (Tup [])))).

Example actual_answers call env x :
  evalIn call env (filtered nnt) x = Give (Num 1) (ret (Num 2)) /\
  evalIn call env perLeafNNT x = Give (Num 1) (ret (Num 2)) /\
  evalIn call env (filtered ntt) x = ret (Num 1) /\
  evalIn call env perLeafNTT x = ret (Num 1).
Proof. repeat split; reflexivity. Qed.

(* Both searches have precisely three answers. The old profile joins
   them into Any, so each answer may or may not pass the filter. *)
Theorem previous_bounds r :
  countAt Number (Number,many) [] (filtered nnt) r = Some (B 0 (Some 3)) /\
  countAt Number (Number,many) [] (filtered ntt) r = Some (B 0 (Some 3)) /\
  countAt Number (Number,many) [] perLeafNNT r = Some (exactly 2) /\
  countAt Number (Number,many) [] perLeafNTT r = Some single.
Proof.
  repeat split.
  - apply (curve_induction _ _ _ _ (fun _ => B 0 (Some 3))). reflexivity.
  - apply (curve_induction _ _ _ _ (fun _ => B 0 (Some 3))). reflexivity.
  - apply (curve_induction _ _ _ _ (fun _ => exactly 2)). reflexivity.
  - apply (curve_induction _ _ _ _ (fun _ => single)). reflexivity.
Qed.

Example previous_verdicts :
  countAt Number (Number,exactly 2) [] (filtered nnt) 0 = None /\
  countAt Number (Number,exactly 2) [] perLeafNNT 0 = Some (exactly 2) /\
  countAt Number (Number,single) [] (filtered ntt) 0 = None /\
  countAt Number (Number,single) [] perLeafNTT 0 = Some single.
Proof. repeat split; reflexivity. Qed.

Example separate_kinds ctx t :
  profile nnt ctx t = Some (Counts 2 1) /\
  profile ntt ctx t = Some (Counts 1 2) /\
  filterReport ctx t nnt = Some (exactly 2) /\
  filterReport ctx t ntt = Some single.
Proof. repeat split; reflexivity. Qed.

Example new_verdicts :
  verdict Any (Number,exactly 2) [] (filtered nnt) = Some true /\
  verdict Any (Number,exactly 2) [] perLeafNNT = Some true /\
  verdict Any (Number,single) [] (filtered ntt) = Some true /\
  verdict Any (Number,single) [] perLeafNTT = Some true /\
  verdict Any (Number,single) [] (filtered nnt) = Some false /\
  verdict Any (Number,exactly 2) [] (filtered ntt) = Some false.
Proof. repeat split; reflexivity. Qed.

(* Count checks do not turn faults into ordinary empty searches. A
   continuation fault matters exactly when its input reaches it. *)
Example boundaries :
  verdict Any (Number,zero) [] (Fail Tuple) = Some true /\
  verdict Any (Number,zero) [] (Then (Fail Tuple) Inc) = Some true /\
  verdict Any (Number,zero) [] (Then (Then nnt Inc) (Fail Number)) = Some false /\
  verdict Number (Number,zero) [] (AssertOne (Fail Number)) = Some false /\
  verdict Any (Number,single) [] (AssertOne (filtered ntt)) = Some true /\
  verdict Any (Number,many) [] (AssertOne (filtered nnt)) = Some false /\
  verdict Any (Tuple,single) [] (All (filtered nnt)) = Some true /\
  verdict Any (Tuple,single) [] (All nnt) = Some false /\
  verdict Any (Number,single) [] (One nnt) = None /\
  verdict Number (Number,many) [] Self = None.
Proof. repeat split; reflexivity. Qed.

Example bindings_and_inputs :
  verdict Any (Any,single) [] Input = Some true /\
  verdict Any (Number,single) [] FilterNum = Some false /\
  verdict Any (Number,optional) [] FilterNum = Some true /\
  verdict Any (Number,exactly 2) [] (LetIn nnt (Then (Var 0) FilterNum)) = Some true /\
  verdict Number (Tuple,single) [Tupled] (LetIn Input (Then (Var 1) (ConsVar 0))) = Some true /\
  verdict Number (Number,single) [Numeric] (AddVar 0) = Some true /\
  verdict Number (Number,single) [Tupled] (AddVar 0) = Some false /\
  verdict Number (Number,many) [] (Var 0) = Some false.
Proof. repeat split; reflexivity. Qed.

(* Distribution inside a local binding and an assertion. Composition
   preserves the proof even if the contract itself is rejected. *)
Example nested_distribution d q ctx a b c :
  verdict d q ctx (AssertOne (LetIn (Then (Or a b) c) (Var 0))) =
  verdict d q ctx (AssertOne (LetIn (Or (Then a c) (Then b c)) (Var 0))).
Proof.
  apply same_verdict, same_assert, same_let; [apply profile_distributes|].
  split; reflexivity.
Qed.

Print Assumptions previous_bounds.
Print Assumptions new_verdicts.
Print Assumptions nested_distribution.
