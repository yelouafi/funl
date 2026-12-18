Require Import RecTotal List Arith.
Import ListNotations.
Definition missing (d:nat* (bool * nat * nat) -> nat) :=
  map fst (filter (fun e => (d e =? 0)) (combine (seq 0 (length rows)) rows)).
Example same_gaps :
  missing (fun '(_,(_,f,_)) => f) = [4;5;10;11;16;17;22;23] /\
  missing (fun '(_,(_,_,b)) => b) = [4;5;10;11;16;17;22;23].
Proof. vm_compute. split; reflexivity. Qed.
Print Assumptions same_gaps.

(* Both directions in the same declaration, without any upper promise. *)
Require Import RecBase.
Definition safeRow (row:tupleDefinition * tupleDefinition * sizes * sizes) :=
  let '(b,h,_,_) := row in
  ok (certifyRecursive lib (Recur b h (Some safetyOnly) (Some safetyOnly))).
Example all_safe : length observed = 30 /\ forallb safeRow observed = true.
Proof. vm_compute. split; reflexivity. Qed.
Print Assumptions all_safe.
