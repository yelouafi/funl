#!/bin/sh
# Prove everything, then compile the checker to DIRECTORY/worlds.cjs.
# Copy that file to scripts/worlds to use it.
# build.sh DIRECTORY [--proofs-only|--js-only]; needs Coq 8.18, OCaml and js_of_ocaml.
set -e
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1" && cp "$here"/*.v "$here"/glue.ml "$1" && cd "$1"
compile() { for module in "$@"; do coqc -R . Worlds "$module.v"; done; }
compile Core Run Facts Check
if [ "$2" != --js-only ]; then
  compile Related FactsSound &
  compile RunLemmas Follow && wait $!
  compile Limit CheckSound Approved Examples
fi
[ "$2" = --proofs-only ] && exit
coqc -R . Worlds Extract.v
rm -f worlds.mli
ocamlfind ocamlc -w -a -package js_of_ocaml -linkpkg worlds.ml glue.ml -o worlds.byte
js_of_ocaml --opt 3 worlds.byte -o worlds.cjs
