#!/bin/sh
# Prove everything, then compile the checker to DIRECTORY/worlds.cjs, and to
# DIRECTORY/quick.cjs for searching. Copy these to scripts/worlds to use them.
# build.sh DIRECTORY [--proofs-only|--js-only]; needs Coq 8.18, OCaml and js_of_ocaml.
set -e
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1" && cp "$here"/*.v "$here"/glue.ml "$1" && cd "$1"
compile() { for module in "$@"; do coqc -R . Worlds "$module.v"; done; }
compile Core Run Facts Equal Check Search
if [ "$2" != --js-only ]; then
  compile Related FactsSound EqualSound &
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
  # Whoever loads the checker says whether programs have characters: see the end.
  cat > "$1/letters.ml" <<'END'
let are_there = Js_of_ocaml.Js.to_bool (Js_of_ocaml.Js.Unsafe.js_expr "programs_have_letters")
END
  # Its integers, too: used by ExtractQuick.v only.
  cat > "$1/fast.ml" <<'END'
exception Too_large
let exact (x:float) = if x > 9007199254740991. || x < -9007199254740991. then raise Too_large else x
let add x y = exact (x +. y)
let sub x y = exact (x -. y)
let mul x y = exact (x *. y)
let same (x:float) (y:float) = x = y
let at_most (x:float) (y:float) = x <= y
let less (x:float) (y:float) = x < y
(* As in Coq, a division rounds down, and by 0 gives 0. *)
let div x y = if y = 0. then 0. else
  let r = Float.rem x y in let q = (x -. r) /. y in if r <> 0. && (r < 0.) <> (y < 0.) then q -. 1. else q
let rec gcd x y = if y = 0. then Float.abs x else gcd y (Float.rem x y)
let to_nat x = if x <= 0. then 0 else if x > 1e6 then raise Too_large else int_of_float x
let odd p = exact (2. *. p +. 1.)
let even p = exact (2. *. p)
let match_positive odd even one p =
  if p <= 1. then one () else
  let half = floor (p /. 2.) in if half *. 2. = p then even half else odd half
let match_z zero positive negative z = if z = 0. then zero () else if z > 0. then positive z else negative (-. z)
END
  (cd "$1" && ocamlfind ocamlc -w -a -package js_of_ocaml -linkpkg \
    clock.ml letters.ml fast.ml worlds.ml numbers.ml glue.ml -o worlds.byte)
  js_of_ocaml --opt 3 "$1/worlds.byte" -o "$1.js"
  { echo 'module.exports = (programs_have_letters) => { const module = { exports: {} };'
    cat "$1.js"; echo 'return module.exports; };'; } > "$1.cjs"
}
version worlds Extract 'open Worlds
let rec of_int n = if n = 0 then O else S (of_int (n - 1))
let rec to_int = function O -> 0 | S n -> 1 + to_int n
let zero = Z0
let of_digits is_negative digits =
  let p = ref XH in
  String.iteri (fun i digit -> if i > 0 then p := if digit = (Char.chr 49) then XI !p else XO !p) digits;
  if is_negative then Zneg !p else Zpos !p
let rec digits = function XH -> "1" | XO p -> digits p ^ "0" | XI p -> digits p ^ "1"
let show_z = function Z0 -> "0" | Zpos p -> "+" ^ digits p | Zneg p -> "-" ^ digits p'
version quick ExtractQuick 'let of_int n = n let to_int n = n
let zero = 0.
let of_digits is_negative digits =
  let n = String.fold_left (fun n digit -> Fast.add (2. *. n) (if digit = (Char.chr 49) then 1. else 0.)) 0. digits in
  if is_negative then -. n else n
let rec digits n = if n <= 1. then "1" else digits (floor (n /. 2.)) ^ (if Float.rem n 2. = 0. then "0" else "1")
let show_z n = if n = 0. then "0" else if n > 0. then "+" ^ digits n else "-" ^ digits (-. n)'
