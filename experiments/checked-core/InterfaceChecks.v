(* Exercise the executable decisions, independently of their specifications. *)
Require Import FiniteObservation CountObservation DisciplineChecks Review15Checks
  InterfaceComposition.
From Coq Require Import List Bool.
Import ListNotations.

Example open_terms :
  checkSame oneNum (Then Input (Var 1)) (Var 1) = true /\
  checkSame oneNum (Var 0) (Var 1) = false /\
  checkSame oneNum (LetIn (Var 0) (Var 1)) (Var 0) = true.
Proof. vm_compute. auto. Qed.

(* The two producers agree at emit. The whole interface distinguishes them. *)
Example public_collision :
  infer oneNum mixedViaFirst [] emit = infer oneNum mixedAnswers [] emit /\
  checkSame oneNum mixedViaFirst mixedAnswers = false /\
  interfaceSame (sequence (interfaceOf oneNum mixedViaFirst) (interfaceOf oneNum FilterNum))
                (interfaceOf oneNum (Then mixedViaFirst FilterNum)) = true.
Proof. vm_compute. auto. Qed.

(* Clients can compose independently compiled interfaces and ask for
   the public result without recovering either producer from source. *)
Example filter_client :
  let client m := certifies (report (sequence m (interfaceOf oneNum FilterNum)) [] Number) oneNum in
  client (interfaceOf oneNum mixedAnswers) = true /\
  client (interfaceOf oneNum mixedViaFirst) = false.
Proof. split; reflexivity. Qed.

Example same_interface_different_first :
  checkSame oneNum mixedAnswers (Or (Lit (Tup [])) (Lit (Num 1))) = true /\
  run 1 (One mixedAnswers) (Num 0) = ret (Num 1) /\
  run 1 (One (Or (Lit (Tup [])) (Lit (Num 1)))) (Num 0) = ret (Tup []).
Proof. vm_compute. auto. Qed.

Example different_circuits :
  checkSame oneNum (Or Input (Fail Tuple)) Input = true /\
  circuitSame (Branch (Read Pos) (Read Pos)) (Read Pos) = true /\
  circuitSame (Scale nonempty (Read Pos)) (Read Pos) = false.
Proof. vm_compute. auto. Qed.
Example unbounded_times_zero :
  evalCircuit (Scale nonempty (Read Pos)) (allRows (Stream (Exact Zero) zero)) =
    Stream (Exact Zero) zero /\
  evalCircuit (Scale nonempty (Read Pos)) (allRows (Stream (Exact Zero) single)) =
    Stream (Exact Zero) nonempty.
Proof. split; reflexivity. Qed.

(* Every one-bit test passes x+y <= max(3x,y). With more digits,
   x=1 and y=3 refute it. This forces actual reachability search. *)
Local Definition x := (Zero,true).
Local Definition y := (Pos,true).
Local Definition comparison :=
  choose (compare_sums [x;y] [x;x;x]) (constant column (left I)) (compare_sums [x;y] [y]).
Example beyond_one_bit :
  everyItem (fun a => accept comparison (step comparison a (start comparison))) columns8 = true /\
  universal columns8 comparison = false.
Proof. vm_compute. auto. Qed.

Print Assumptions open_terms.
Print Assumptions public_collision.
Print Assumptions filter_client.
Print Assumptions same_interface_different_first.
Print Assumptions different_circuits.
Print Assumptions unbounded_times_zero.
Print Assumptions beyond_one_bit.
