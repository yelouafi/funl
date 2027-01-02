(* The checker and the evaluator as OCaml, for scripts/worlds. Numbers keep
   their Coq definition, so nothing can overflow. Coq's nat is slow, so there is
   a second version for searching, ExtractQuick.v. What that finds is only
   proved once this one approves it. *)
Require Import Check Search.
Require Extraction.
Require Import ExtrOcamlBasic.
Extraction Language OCaml.
(* Whether programs have characters is said where the checker is loaded: see build.sh. Nothing makes
   a character in the other case, where Coq has none: see [letter] in glue.ml. *)
Extract Constant letters => "Letters.are_there".
Extraction "worlds.ml" run complaint approve_next true_after true_at.
