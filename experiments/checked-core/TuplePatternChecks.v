(* The same patterns operate from either end. Variables in a prefix
   relation name the left slots followed by the right slots. *)
Require Import TuplePatternAgreement ModeChecks.
Import ListNotations.

Definition fwd l u := Spec [true;false] l (Some u).
Definition rev l u := Spec [false;true] l (Some u).
Definition tupleRow (xs:list nat) := Give (map (@Some nat) xs).

(* tag(t, h::t) if pick(h). The numeric guard is the original pick.
   It sees just the head. The tail may have any length. *)
Definition tag := TuplesOf [fwd 2 2; rev 0 1] [Pattern 0 1 Rest 0].
Example tag_contract :
  inferTuples [pick Declared] tag Forward = exact 2 /\
  inferTuples [pick Declared] tag Backward = Bounds 0 (Some 1) /\
  runTuples [pick Declared] tag Forward [8;9] =
    [tupleRow [1;8;9];tupleRow [2;8;9]] /\
  runTuples [pick Declared] tag Backward [2;8;9] = [tupleRow [8;9]] /\
  runTuples [pick Declared] tag Backward [] = [] /\
  runTuples [pick Declared] tag Backward [3;8;9] = [].
Proof. vm_compute. repeat split. Qed.
Theorem tag_generate v xs :
  runTuples [pick v] tag Forward xs = [tupleRow (1::xs);tupleRow (2::xs)].
Proof. reflexivity. Qed.
Theorem tag_strip v h xs :
  runTuples [pick v] tag Backward (h::xs) =
    if (h =? 1) || (h =? 2) then [tupleRow xs] else [].
Proof. destruct h as [|[|[|h]]]; reflexivity. Qed.

(* swap([],[]). swap([a],[a]). swap(a::b::t,b::a::t).
   At lengths zero and one, exactly one End pattern applies.
   At every greater length, exactly one Rest pattern applies. *)
Definition unchanged := Def Transparent [Spec [] 1 (Some 1)] Skip.
Definition cross := Def Transparent
  [Spec [true;true;false;false] 1 (Some 1);
   Spec [false;false;true;true] 1 (Some 1);
   Spec [true;true;true;true] 0 (Some 1)]
  (Then (Eq (Slot 0) (Slot 3)) (Eq (Slot 1) (Slot 2))).
Definition swapLib := [unchanged;echo;cross].
Definition swapPatterns :=
  [Pattern 0 0 End 0;Pattern 1 1 End 1;Pattern 2 2 Rest 2].
Definition swapTwo := TuplesOf [fwd 1 1;rev 1 1] swapPatterns.
Definition switch xs : list nat :=
  match xs with a::b::tail => b::a::tail | _ => xs end.

Example swap_contract :
  inferTuples swapLib swapTwo Forward = exact 1 /\
  inferTuples swapLib swapTwo Backward = exact 1 /\
  runTuples swapLib swapTwo Forward [9;5;6;7;8] = [tupleRow [5;9;6;7;8]].
Proof. vm_compute. repeat split. Qed.
Theorem swap_exact w xs :
  runTuples swapLib swapTwo w xs = [tupleRow (switch xs)].
Proof. destruct w, xs as [|a [|b tail]]; reflexivity. Qed.
Theorem swap_roundtrip xs :
  runTuples swapLib swapTwo Backward (switch xs) = [tupleRow xs].
Proof. rewrite swap_exact. destruct xs as [|a [|b tail]]; reflexivity. Qed.

Definition twiceTag := TuplesOf [fwd 4 4;rev 0 2] [Pattern 0 1 Rest 0;Pattern 0 1 Rest 0].
Example duplicate_patterns :
  certifyTuples [pick Transparent] twiceTag = exact 0 /\
  runTuples [pick Transparent] twiceTag Forward [] =
    [tupleRow [1];tupleRow [2];tupleRow [1];tupleRow [2]] /\
  runTuples [pick Transparent] twiceTag Backward [1;4] =
    [tupleRow [4];tupleRow [4]].
Proof. vm_compute. repeat split. Qed.

Example pattern_limits :
  (* Forgetting the short cases violates totality. *)
  certifyTuples swapLib (TuplesOf [fwd 1 1] [Pattern 2 2 Rest 2]) =
    Problem CountViolation /\
  (* A wildcard also matches an empty tuple. *)
  certifyTuples swapLib (TuplesOf [fwd 1 1] [Pattern 0 0 Rest 0;Pattern 0 0 End 0]) =
    Problem CountViolation /\
  (* The declared contract is too weak to guarantee success. *)
  certifyTuples [Def Declared [Spec [] 0 (Some 1)] Skip]
    (TuplesOf [rev 1 1] [Pattern 0 0 Rest 0]) = Problem Inconclusive /\
  certifyTuples [onlyOut Transparent] tag = Problem MissingMode /\
  inferTuples [pick Transparent] (TuplesOf [fwd 2 2] (rules tag)) Backward =
    Problem MissingMode /\
  certifyTuples [pick Declared] (TuplesOf [Spec [false;false] 0 None] (rules tag)) =
    Problem MissingMode.
Proof. vm_compute. repeat split. Qed.
Print Assumptions swap_exact.
Print Assumptions swap_roundtrip.
Print Assumptions tag_strip.

Theorem tag_agreement xs ys :
  hits ys (runTuples [pick Declared] tag Forward xs) =
  hits xs (runTuples [pick Declared] tag Backward ys).
Proof. apply tuple_agreement; reflexivity. Qed.
Theorem twice_agreement xs ys :
  hits ys (runTuples [pick Declared] twiceTag Forward xs) =
  hits xs (runTuples [pick Declared] twiceTag Backward ys).
Proof. apply tuple_agreement; reflexivity. Qed.
Theorem swap_agreement xs ys :
  hits ys (runTuples swapLib swapTwo Forward xs) =
  hits xs (runTuples swapLib swapTwo Backward ys).
Proof. apply tuple_agreement; reflexivity. Qed.
Print Assumptions tag_agreement.
Print Assumptions twice_agreement.
Print Assumptions swap_agreement.
