(* The checker and the evaluator as OCaml, for scripts/worlds. Numbers keep
   their Coq definition, so nothing can overflow. *)
Require Import Check Search.
Require Extraction.
Require Import ExtrOcamlBasic.
Extraction Language OCaml.
Extraction "worlds.ml" run complaint approve_all true_after true_at.
