(* The corpus of REVIEW-24, generated with the interpreter that does not
   refuse a return with an unbound output. *)
Require Import CmpBase NArith.
Require Cmp0 Cmp1 Cmp2 Cmp3 Cmp4 Cmp5 Cmp6 Cmp7.
Import ListNotations.
Definition chunks := [Cmp0.cases; Cmp1.cases; Cmp2.cases; Cmp3.cases;
                      Cmp4.cases; Cmp5.cases; Cmp6.cases; Cmp7.cases].
Definition add (a b:list N) := map (fun p => (fst p + snd p)%N) (combine a b).
Definition total n (ls:list (list nat)) :=
  fold_right add (repeat 0%N n) (map (map N.of_nat) ls).

Definition openOutcome (c:case) :=
  let '(bs,g,n,_) := c in
  let s := repeat None n in
  let t := run (program (open bs)) g s in
  if forallb isGive t && hasFault OpenReturn (run (monitored (open bs)) g s)
  then match t with [] => 0 | _ => 1 end else 2.
Example openCosts :
  total 3 (map (fun cs => tally 3 (map openOutcome cs)) chunks)
  = [819;6506;100347]%N.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions openCosts.
