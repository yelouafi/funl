(* The checker and the evaluator as OCaml, for scripts/worlds. Numbers keep
   their Coq definition, so nothing can overflow. *)
Require Import Check.
Require Extraction.
Require Import ExtrOcamlBasic.
Extraction Language OCaml.
Extraction "worlds.ml" run complaint approve_all.
