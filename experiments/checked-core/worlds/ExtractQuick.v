(* The checker with machine integers for nat, which are places and counts. It
   is about four times as fast, and nothing relies on it: see Extract.v. build.sh also makes its [exp_eqb] look first
   whether two terms are the same object, which must never be done to the other version. *)
Require Import Check Search.
Require Extraction.
Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Extract Constant letters => "Letters.are_there".
(* An integer is a number of JavaScript, which is exact up to 2^53. The search stops at a
   larger one: see fast.ml. *)
Extract Inductive positive => float ["Fast.odd" "Fast.even" "1."] "Fast.match_positive".
Extract Inductive Z => float ["0." "" "(~-.)"] "Fast.match_z".
Extract Constant Pos.compare => "fun (x:float) (y:float) -> if x = y then Eq else if x < y then Lt else Gt".
Extract Constant Pos.eqb => "Fast.same".
Extract Constant Pos.of_succ_nat => "fun n -> float_of_int (n + 1)".
Extract Constant Z.add => "Fast.add".
Extract Constant Z.sub => "Fast.sub".
Extract Constant Z.mul => "Fast.mul".
Extract Constant Z.opp => "(~-.)".
Extract Constant Z.compare => "fun (x:float) (y:float) -> if x = y then Eq else if x < y then Lt else Gt".
Extract Constant Z.eqb => "Fast.same".
Extract Constant Z.leb => "Fast.at_most".
Extract Constant Z.ltb => "Fast.less".
Extract Constant Z.gcd => "Fast.gcd".
Extract Constant Z.div => "Fast.div".
Extract Constant Z.of_nat => "float_of_int".
Extract Constant Z.to_nat => "Fast.to_nat".
Extract Constant next_world => "Clock.next_world".
Extraction "worlds.ml" run complaint approve_next true_after true_at.
