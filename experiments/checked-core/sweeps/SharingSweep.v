(* Optional rerun of the Review 21 operand pool. Build Pool21 from the
   review as described in README.md. Reuse the same sampled runs and
   the same 45 public settings, but compare every valid output claim.
   The extra binding example lives in the normal proof build. *)
Require Import SetCore Pool21.
Require BindingBoundary.
From Coq Require Import List Bool.
Import ListNotations H H20.

(* spubOf evaluates both programs in the same order. All five call
   contracts are valid, so lostClaim applies directly to each summary. *)
Example calls_valid : forallb valid QQ = true.
Proof. reflexivity. Qed.

Definition losesClaim (p : effect * effect) :=
  match lostClaim (fst p) (snd p) with Some _ => true | None => false end.

(* Count pairs with equal run fingerprints, then count those losing
   an approval under sharing, under copying, and in both directions. *)
Definition tallyPairs (pairs : list (expr * expr)) :=
  fold_left (fun acc pair =>
    let '(same, sharing, copying, both) := acc in
    let '(shared, copied) := pair in
    if list_beq trace_beq (runsOf shared) (runsOf copied) then
      let a := spubOf shared in let b := spubOf copied in
      let s := existsb losesClaim (combine b a) in
      let c := existsb losesClaim (combine a b) in
      (S same, if s then S sharing else sharing, if c then S copying else copying,
       if s && c then S both else both)
    else acc) pairs (0,0,0,0).

Definition withBoundary :=
  Sharing.schemas ++ [(201, [(BindingBoundary.reuse, BindingBoundary.twice)])].
Eval vm_compute in map (fun p => (fst p, tallyPairs (snd p))) withBoundary.
