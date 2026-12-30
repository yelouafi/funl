#!/bin/sh
# Prove everything, then compile the checker to DIRECTORY/worlds.cjs, and to
# DIRECTORY/quick.cjs for searching. Copy these to scripts/worlds to use them.
# build.sh DIRECTORY [--proofs-only|--js-only]; needs Coq 8.18, OCaml and js_of_ocaml.
set -e
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1" && cp "$here"/*.v "$here"/glue.ml "$1" && cd "$1"
compile() { for module in "$@"; do coqc -R . Worlds "$module.v"; done; }
compile Core Run Facts Check Search
if [ "$2" != --js-only ]; then
  compile Related FactsSound &
  compile RunLemmas Follow && wait $!
  compile Limit CheckSound Approved
fi
[ "$2" = --proofs-only ] && exit
# numbers.ml says what a nat is in each of the two versions.
version() {
  mkdir -p "$1" && cp glue.ml "$1"
  coqc -R . Worlds "$2.v" && mv worlds.ml "$1" && rm -f worlds.mli
  printf '%s\n' "$3" > "$1/numbers.ml"
  # Terms share most of their parts, so the version for searching looks first
  # whether two are the same object. Nothing relies on that version.
  if [ "$1" = quick ]; then
    sed -i 's/^let rec exp_eqb a b =$/& a == b ||/' "$1/worlds.ml"
    grep -q 'exp_eqb a b = a == b' "$1/worlds.ml"
  fi
  # Only that version stops when time is over.
  cat > "$1/clock.ml" <<'END'
exception Over
let is_over = ref (fun () -> false)
let next_world world = if !is_over () then raise Over else world
END
  (cd "$1" && ocamlfind ocamlc -w -a -package js_of_ocaml -linkpkg \
    clock.ml worlds.ml numbers.ml glue.ml -o worlds.byte)
  js_of_ocaml --opt 3 "$1/worlds.byte" -o "$1.cjs"
}
version worlds Extract 'open Worlds
let rec of_int n = if n = 0 then O else S (of_int (n - 1))
let rec to_int = function O -> 0 | S n -> 1 + to_int n'
version quick ExtractQuick 'let of_int n = n let to_int n = n'
