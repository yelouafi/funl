(* One small syntax for paired runs. Lower it to the Coq evaluator
   and print a fully grouped funl expression for the Machine. The four
   known differences below are explicit probes outside the shared subset. *)
Require Import Core.
From Coq Require Import List String Numbers.DecimalString.
Import ListNotations.
Local Open Scope string_scope.

Inductive probe :=
  | PNum (n : nat)
  | PPair (a b : nat)
  | PFail
  | POr (a b : probe)
  | POne (a : probe)
  | PAll (a : probe)
  | PInc (a : probe)
  | PDiscard (a : probe).

Fixpoint lower p :=
  match p with
  | PNum n => Lit (Num n)
  | PPair a b => Lit (Tup [a;b])
  | PFail => Fail Number
  | POr a b => Or (lower a) (lower b)
  | POne a => One (lower a)
  | PAll a => All (lower a)
  | PInc a => Then (lower a) Inc
  | PDiscard a => Then (lower a) (Fail Number)
  end.
Definition decimal n := NilZero.string_of_uint (Nat.to_uint n).
Fixpoint source p :=
  match p with
  | PNum n => decimal n
  | PPair a b => "(" ++ decimal a ++ ", " ++ decimal b ++ ")"
  | PFail => "fail"
  | POr a b => "(" ++ source a ++ " | " ++ source b ++ ")"
  | POne a => "one { " ++ source a ++ " }"
  | PAll a => "all { " ++ source a ++ " }"
  | PInc a => "(" ++ source a ++ " + 1)"
  | PDiscard a => "(" ++ source a ++ "; fail)"
  end.

Inductive comparison := Shared | Blocked | Discarded | Nested.
Definition tupleInc := PInc (PPair 1 2).
Definition original : list (comparison * probe) :=
  [(Shared, PFail);
   (Shared, POr (PNum 1) (POr (PNum 2) (PNum 1)));
   (Shared, POne (POr (PNum 1) (PNum 2)));
   (Shared, PAll (POr (PNum 2) (POr PFail (POr (PNum 2) (PNum 1)))));
   (Nested, PAll (PAll (POr (PNum 1) (PNum 2))));
   (Blocked, tupleInc);
   (Blocked, POr tupleInc (PNum 7));
   (Shared, POne (POr (PNum 7) tupleInc));
   (Discarded, PDiscard tupleInc)].

(* Exercise order, duplicates, empty searches and demand on every
   pair of atoms. Both associations of triples test ordered choice. *)
Definition atoms := [PFail; PNum 0; PNum 3].
Definition combinations := flat_map (fun a => flat_map (fun b =>
  let p := POr a b in
  [p; POne p; PAll p; PInc p; PAll (PInc p); POne (PInc p);
   PAll (POne p); PDiscard p] ++
  flat_map (fun c => [POr a (POr b c); POr p c]) atoms)%list atoms) atoms.
Definition probes := (original ++ map (fun p => (Shared,p)) combinations)%list.
Definition probeRun p := evalIn (fun _ => Cut) [] (lower p) (Num 0).

Example paired_runs : map (fun p => probeRun (snd p)) original =
  [Done; Give (Num 1) (Give (Num 2) (ret (Num 1))); ret (Num 1);
   ret (Tup [2;2;1]); Wrong; Wrong; Wrong; ret (Num 7); Wrong].
Proof. reflexivity. Qed.
Example generated_complete : Forall (fun p => complete (probeRun p)) combinations.
Proof. vm_compute. repeat constructor. Qed.

(* Print a bounded alphabet for this closed syntax. Fields contain
   no '#'. The TypeScript runner reads one row for each live Coq run. *)
Fixpoint elements xs :=
  match xs with
  | [] => ""
  | [n] => decimal n
  | n::rest => decimal n ++ ", " ++ elements rest
  end.
Definition display v :=
  match v with
  | Num n => decimal n
  | Tup [n] => "(" ++ decimal n ++ ",)"
  | Tup ns => "(" ++ elements ns ++ ")"
  end.
Fixpoint ending s :=
  match s with
  | Done => "done" | Cut => "cut" | Wrong => "wrong"
  | Give _ r => ending r
  end.
Fixpoint outputs s :=
  match s with
  | Give v r => display v ++ ";" ++ outputs r
  | _ => ""
  end.
Definition row (test : comparison * probe) :=
  let '(tag,p) := test in
  let label := match tag with
               | Shared => "shared" | Blocked => "blocked"
               | Discarded => "discarded" | Nested => "nested"
               end in
  let r := probeRun p in
  "probe#" ++ label ++ "#" ++ source p ++ "#" ++ ending r ++ "#" ++ outputs r.

Ltac printRows rows :=
  lazymatch rows with
  | [] => idtac
  | ?line :: ?rest => idtac line; printRows rest
  end.
Ltac printProbes :=
  let rows := eval vm_compute in (map row probes) in printRows rows.

Print Assumptions paired_runs.
Print Assumptions generated_complete.
