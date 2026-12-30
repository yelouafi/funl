(* The checker with machine integers for nat, which are places and counts. It
   is about four times as fast, and nothing relies on it: see Extract.v. build.sh also makes its [exp_eqb] look first
   whether two terms are the same object, which must never be done to the other version. *)
Require Import Check Search.
Require Extraction.
Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Extraction Language OCaml.
Extract Constant next_world => "Clock.next_world".
Extraction "worlds.ml" run complaint approve_next true_after true_at.
