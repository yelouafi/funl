import { describe, expect, it } from "vite-plus/test";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { ParseError } from "./source.ts";
import { verify } from "./verify.ts";

/**
 * Programs measured on the authors' Essential Verse rewriter (commit d0eabab,
 * reduction/Red.hs), translated to funl: `x:any` is `x: any`, `array{7}` is
 * `(7,)`, `:any` as a term is `_`, and a for term `t = for(…){…}` matched
 * against t is a parameter, `f := (r := for(…){…}) => r; f[t]`. Each entry is
 * the rewriter's result: answers, failure (no answers), stuck (a normal form
 * without a value) or limited (its step budget ran out). A check with the
 * wrong count is stuck in both. funl's one error is its own nesting limit,
 * a resource limit (below). Programs using Length are left out: funl has no
 * length.
 */
interface Measured {
  readonly id: string;
  readonly source: string;
  readonly status: "complete" | "stuck" | "limited";
  readonly answers?: readonly string[];
  /** Steps to run funl for, when not the default 20000: a run that slows as it grows. */
  readonly budget?: number;
}

const nats = "nats(n: int): int := (n | nats[n + 1]); ";
const up = "up(n: int): int := (n | (n < 5; up[n + 1])); ";
const id = "id := (z: any) => z; ";
const forInt = "f := (r := for (i := 1 | 2) { :int }) => r; ";
const done = (...answers: string[]): Pick<Measured, "status" | "answers"> => ({
  status: "complete",
  answers,
});
const stuck = { status: "stuck" } as const;
const limited = { status: "limited" } as const;

const measured: readonly Measured[] = [
  { id: "A1", source: "x: any; y := all{ (x = 1; 99) | 5 }; x = 1; y", ...done("(99, 5)") },
  {
    id: "A5",
    source: "x: any; y := all{ 5 | (x = 5; 99) }; y = (_, _); x = 5; y",
    ...done("(5, 99)"),
  },
  { id: "A6", source: "x: any; y := all{ 5 | (x = 5; 99) }; y = (_,); x = 5; y", ...done() },
  { id: "F3", source: "x: any; y := for (i := (x = 7; 1) | 2) { i > 1 }; x = 7; y", ...done() },
  { id: "F5", source: "x: any; y := for (i := 1 | (x = 7; 2)) { i > 1 }; y", ...done() },
  { id: "F6", source: "x: any; y := for (i := 1 | (x = 7; 2)) { i > 1 }; x = 7; y", ...done() },
  { id: "F7", source: "x: any; y := for (i := 1 | 2) { x = i }; x = 1; y", ...done() },
  {
    id: "F8",
    source: "for (i := 1 | 2) { i | 10 }",
    ...done("(1, 2)", "(1, 10)", "(10, 2)", "(10, 10)"),
  },
  { id: "M1", source: `${forInt}f[(7, 8)]`, ...done("(7, 8)") },
  { id: "M2", source: `${forInt}f[(7,)]`, ...done() },
  { id: "M3", source: `${forInt}f[(7, 8, 9)]`, ...done() },
  {
    id: "M4",
    source: "x: any; f := (r := for (i := 1 | 2) { x }) => r; f[(7, 8)]",
    ...done(),
  },
  {
    id: "M5",
    source: "x: any; f := (r := for (i := 1 | 2) { x }) => r; r := f[(7, 7)]; (x, r)",
    ...done("(7, (7, 7))"),
  },
  {
    id: "M6",
    source:
      "q: any; f := (r := for (1 | (q > 0; 2)) { (q, _) }) => r; r := f[((3, 0), (3, 0))]; (q, r)",
    ...stuck,
  },
  {
    id: "M7",
    source: "q: any; f := (r := for (1 | 2) { (q, _) }) => r; r := f[((3, 0), (3, 0))]; (q, r)",
    ...done("(3, ((3, 0), (3, 0)))"),
  },
  {
    id: "M8",
    source:
      "q: any; f := (r := for (1 | 2 | (q > 5; 2)) { (q, _) }) => r; r := f[((3, 0), (3, 0))]; (q, r)",
    ...stuck,
  },
  {
    id: "M9",
    source:
      "q: any; f := (r := for (1 | 2 | (q > 0; 2)) { (q, _) }) => r; r := f[((3, 0), (3, 0))]; (q, r)",
    ...stuck,
  },
  {
    id: "R1",
    source:
      "f := (xs := for (y := 1 | 2) { (a: int, for (i := 1 | 2; i <= a) { :int }) }) => xs; f[((1, (7,)), (2, (8, 9)))]",
    ...done("((1, (7,)), (2, (8, 9)))"),
  },
  {
    id: "R2",
    source: "q: any; f := (for (1 | (q > 0; 2)) { (q, _) }) => 0; f[((3, 0), (3, 0))]",
    ...stuck,
  },
  {
    id: "N2",
    source: `${nats}one{ f := (r := for (y := 1 | 2) { nats[0] }) => r; f[(2, 2)] }`,
    ...limited,
  },
  {
    id: "N3",
    source: `${up}f := (r := for (y := 1 | 2) { up[0] }) => r; f[(2, 2)]`,
    ...done("(2, 2)"),
  },
  { id: "N4", source: `${up}f := (r := for (y := 1 | 2) { up[0] }) => r; f[(2, 2, 2)]`, ...done() },
  { id: "N5", source: `${up}f := (r := for (y := 1 | 2) { up[0] }) => r; f[(2, 9)]`, ...done() },
  {
    id: "P00",
    source: `${nats}one{ f := (r := for (y := 1 | 2) { nats[0] }) => r; f[(0, 0)] }`,
    ...done("(0, 0)"),
  },
  {
    id: "P01",
    source: `${nats}one{ f := (r := for (y := 1 | 2) { nats[0] }) => r; f[(0, 1)] }`,
    ...done("(0, 1)"),
  },
  {
    id: "P10",
    source: `${nats}one{ f := (r := for (y := 1 | 2) { nats[0] }) => r; f[(1, 0)] }`,
    ...limited,
  },
  {
    id: "P11",
    source: `${nats}one{ f := (r := for (y := 1 | 2) { nats[0] }) => r; f[(1, 1)] }`,
    ...limited,
  },
  { id: "Q10", source: `${nats}one{ (1, 0) = (nats[0], nats[0]) }`, ...done("(1, 0)") },
  {
    id: "B1",
    source: "t: any; ys := for (i := 1 | 2) { if (i = 1) then { t[0] } else { t = (5,); 7 } }; ys",
    ...done("(5, 7)"),
  },
  { id: "B2", source: `${id}t: any; a := t[0]; t = all{ id[5] }; a`, ...done("5") },
  {
    id: "B3",
    source: `${id}t: any; a := t[0]; t = for (i := 1 | 2) { id[i] }; a`,
    ...done("1"),
  },
  { id: "B4", source: `${id}t: any; a := t[0]; t = (one{ id[5] }, 1); a`, ...done("5") },
  {
    id: "B5",
    source: `${id}t: any; a := t[0]; if (id[1]) then { t = (5,) } else { t = (6,) }; a`,
    ...done("5"),
  },
  {
    id: "B6",
    source:
      "t: any; u: any; ys := for (i := 1 | 2) { if (i = 1) then { t[0] } else { u[0] } }; t = (5,); u = (6,); ys",
    ...done("(5, 6)"),
  },
  {
    id: "K1",
    source: "all{ x: any; ys := for (i := (x > 0; 5)) { i | 10 }; x = (1 | 2); (x, ys) }",
    ...done("((1, (5,)), (1, (10,)), (2, (5,)), (2, (10,)))"),
  },
  {
    id: "K2",
    source: "all{ f: any; a := f[0]; b := (10 | 20); f = ((z: any) => (1 | 2)); (a, b) }",
    ...done("((1, 10), (2, 10), (1, 20), (2, 20))"),
  },
  {
    id: "K3",
    source: "all{ x: any; ys := for (i := 5 | 6) { x > 0; (i | 10) }; x = (1 | 2); (x, ys) }",
    ...done(
      "((1, (5, 6)), (2, (5, 6)), (1, (5, 10)), (2, (5, 10)), (1, (10, 6)), (2, (10, 6)), (1, (10, 10)), (2, (10, 10)))",
    ),
  },
  {
    id: "K4",
    source: "all{ x: any; ys := all{ x > 0; (5 | 10) }; x = (1 | 2); (x, ys) }",
    ...done("((1, (5, 10)), (2, (5, 10)))"),
  },
  { id: "C1", source: "for (x: any) { x = 3; x }", ...done("(3,)") },
  { id: "C2", source: "for (x: any; y := 1 | 2) { x = y; x }", ...done("(1, 2)") },
  { id: "C3", source: "x: any; ys := for (i := 1 | 2; x = i) { i }; x = 2; ys", ...done("(2,)") },
  { id: "C4", source: "x: any; ys := for (z: any; z = x) { z }; ys[0] = 5; x", ...done("5") },
  { id: "C5", source: "ys := all{ z: any; z }; ys[0] = 4; ys", ...done("(4,)") },
  {
    id: "C6",
    source: "x: any; ys := for (i := 1 | 2) { x[i] }; x = (7, 8, 9); ys",
    ...done("(8, 9)"),
  },
  { id: "C7", source: "x: any; ys := for (i := 1 | 2) { i }; x = ys[0]; x", ...done("1") },
  { id: "C8", source: "x: any; ys := for (i := 1 | 2) { x + i }; ys[0] = 5; ys", ...stuck },
  {
    id: "D1",
    source:
      "x: any; ys := for (i := 1 | 2) { if (i = 1) then { x + 1 } else { 7 } }; x = ys[1]; ys",
    ...stuck,
  },
  {
    id: "D3",
    source:
      "x: any; ys := for (i := 1 | 2) { if (i = 1) then { x + 1 } else { 7 } }; ys = (_, x); ys",
    ...stuck,
  },
  {
    id: "D4",
    source: "x: any; ys := for (i := 1 | 2) { if (i = 1) then { x } else { 7 } }; x = ys[1]; ys",
    ...done("(7, 7)"),
  },
  { id: "D5", source: "x: any; ys := all{ x | 7 }; x = ys[1]; ys", ...done("(7, 7)") },
  {
    id: "D6",
    source:
      "x: any; ys := for (i := 1 | 2) { if (i = 1) then { x + 1 } else { 7 } }; ys = (_, _, _); ys",
    ...stuck,
  },
  {
    id: "D7",
    source:
      "x: any; f := (r := for (i := 1 | 2) { if (i = 1) then { int[x] } else { 7 } }) => r; f[(_, x)]",
    ...done("(7, 7)"),
  },
  {
    id: "D8",
    source:
      "x: any; f := (r := for (i := 1 | 2) { if (i = 1) then { :int } else { :int } }) => r; f[(x, 7)]",
    ...stuck,
  },
  {
    id: "D9",
    source: "x: any; f := (r := for (i := 1 | 2) { (a: int, a < 6) }) => r; f[((x, 5), (7, _))]",
    ...done(),
  },
  {
    id: "D10",
    source: "x: any; f := (r := for (i := 1 | 2) { (a: int, a < 8) }) => r; f[((x, 5), (7, _))]",
    ...stuck,
  },
  {
    id: "D11",
    source: "x: any; f := (r := for (i := 1 | 2) { (a: int, a < 8) }) => r; f[((x, 5), (7, x))]",
    ...done(),
  },
  {
    id: "E1",
    source: `x: any; ys := all{ ${forInt}f[x] }; x = (7, 8); ys`,
    ...done("((7, 8),)"),
  },
  {
    id: "E3",
    source: "all{ f := (r := for (i := 1 | 2) { 7 | 8 }) => r; f[(7, 8)] }",
    ...done("((7, 8),)"),
  },
  {
    id: "E4",
    source: "all{ for (i := 1 | 2) { 7 | 8 } }",
    ...done("((7, 7), (7, 8), (8, 7), (8, 8))"),
  },
  {
    id: "E5",
    source: "all{ f := (r := for (i := 1 | 2) { 7 | 8 }) => r; f[(_, 8)] }",
    ...done("((7, 8), (8, 8))"),
  },
  {
    id: "E6",
    source: "all{ x: any; ys := for (i := 1 | 2) { x[i] }; x = ((1, 2, 3) | (4, 5, 6)); ys }",
    ...done("((2, 3), (5, 6))"),
  },
  {
    id: "E7",
    source: `all{ x: any; ${forInt}ys := f[x]; x = ((1, 2) | (4, 5, 6) | (7, 8)); ys }`,
    ...done("((1, 2), (7, 8))"),
  },
  { id: "E10", source: "x: any; r := all{ 5 | (x = 5; 99) | 7 }; x = 5; r", ...done("(5, 99, 7)") },
  { id: "E11", source: "x: any; r := one{ (x = 5; 99) | 7 }; x = 6; r", ...done("7") },
  {
    id: "E12",
    source:
      "x: any; f := (r := for (i := 1 | 2) { if (i = 1) then { x > 0; :int } else { 7 } }) => r; f[(_, x)]",
    ...stuck,
  },
  { id: "G1", source: "all{ x: any; y := one{ x > 0; 5 }; x = (1 | 2); (x, y) }", ...stuck },
  {
    id: "G2",
    source: "all{ x: any; y := if (x > 0) then { 5 } else { 6 }; x = (1 | 2); (x, y) }",
    ...stuck,
  },
  {
    id: "G3",
    source: "all{ x: any; y := x + 1; x = (1 | 2); (x, y) }",
    ...done("((1, 2), (2, 3))"),
  },
  {
    id: "G4",
    source: "all{ x: any; t: any; y := t[0]; x = (1 | 2); t = ((7,) | (8,)); (x, y) }",
    ...done("((1, 7), (1, 8), (2, 7), (2, 8))"),
  },
  {
    id: "G5",
    source: "all{ x: any; y := for (i := 1 | 2) { x > 0; (i | 10) }; z := (7 | 8); x = 1; (y, z) }",
    ...done(
      "(((1, 2), 7), ((1, 2), 8), ((1, 10), 7), ((1, 10), 8), ((10, 2), 7), ((10, 2), 8), ((10, 10), 7), ((10, 10), 8))",
    ),
  },
  {
    id: "G6",
    source: "all{ x: any; ys := for (i := 5 | (x > 0; 6)) { i | 10 }; x = (1 | 2); (x, ys) }",
    ...done(
      "((1, (5, 6)), (1, (5, 10)), (2, (5, 6)), (2, (5, 10)), (1, (10, 6)), (1, (10, 10)), (2, (10, 6)), (2, (10, 10)))",
    ),
  },
  // Choice order around waiting searches and calls (measured for the tests
  // the choice-free analysis changed). FO1 and FO4 call with f[x]: with
  // f(x) each call nests a check, and funl's nesting limit ends the run
  // with an error before the step budget does.
  {
    id: "ONE1",
    source: "all{ x: any; a := one{ (x = 1; 10) | 99 }; x = (1 | 2); (x, a) }",
    ...stuck,
  },
  {
    id: "FO1",
    source:
      "all{ f: any; x: any; a := one{ f[x] }; x = (0 | 2); f = ((n: any) => (n = 1; f[n]) | 7); a }",
    ...limited,
    budget: 2000,
  },
  {
    id: "FO2",
    source:
      "all{ f: any; x: any; a := all{ f(x) }; x = (0 | 2); f = ((n: any) => (n = 1; f(n)) | 7); a }",
    ...done("((7,), (7,))"),
  },
  {
    id: "FO3",
    source:
      "all{ f: any; x: any; a := for (y := f(x)) { y }; x = (0 | 2); f = ((n: any) => (n = 1; f(n)) | 7); a }",
    ...done("((7,), (7,))"),
  },
  {
    id: "FO4",
    source:
      "f := (n: any) => if (n = 1) then { f[n] } else { 7 }; all{ x: any; a := one{ f[x] }; x = (0 | 2); x = 1; a }",
    ...limited,
    budget: 2000,
  },
  {
    id: "FO4b",
    source:
      "f := (n: any) => if (n = 1) then { f(n) } else { 7 }; all{ x: any; a := all{ f(x) }; x = (0 | 2); x = 1; a }",
    ...done("()"),
  },
  {
    id: "V1",
    source: "f := (x: any)<decides> => { r := all{ x > 0 }; r[0]; (10, 20, 30)[x] }; f[()]",
    ...done(),
  },
  {
    id: "V3",
    source: "f := (x: any)<decides> => { one{ x > 0 }; (10, 20, 30)[x] }; f[()]",
    ...stuck,
  },
  // Head-first all: a later alternative waits while an earlier one is
  // blocked, divergent or not, and a broken check is blocked for good.
  {
    id: "H5",
    source: "loop := (u: any) => loop[u]; x: any; y := all{ (x = 1; 99) | loop[0] }; y",
    ...stuck,
  },
  { id: "H4", source: "all{ 1 | (x: any; x + 1) | 42 }", ...stuck },
  { id: "H6", source: "all{ check<succeeds>{ fail } | (() >= 0; 1) }", ...stuck },
  // Broken checks: a check<fx> whose count is wrong has no rule, so it is
  // stuck, at the root, in all, one, if and for, through f(x) and a declared
  // range. The rest of its branch still runs, and a failure there fails the
  // branch (K3, K22, K23, K27).
  { id: "K1", source: "check<succeeds>{ fail }", ...stuck },
  { id: "K2", source: "check<succeeds>{ 1 | 2 }", ...stuck },
  { id: "K3", source: "check<succeeds>{ fail }; fail", ...done() },
  { id: "K5", source: "check<fails>{ 1 }", ...stuck },
  { id: "K6", source: "all{ check<succeeds>{ fail } }", ...stuck },
  { id: "K7", source: "one{ check<succeeds>{ fail } | 1 }", ...stuck },
  { id: "K8", source: "one{ 1 | check<succeeds>{ fail } }", ...done("1") },
  { id: "K9", source: "if (check<succeeds>{ fail }) then { 1 } else { 2 }", ...stuck },
  { id: "K10", source: "for (i := 1|2) { check<decides>{ i | i } }", ...stuck },
  { id: "K11", source: "for (i := 1|2; check<succeeds>{ i > 1 }) { i }", ...stuck },
  { id: "K12", source: "f := (x: int) => x > 0; f(0)", ...stuck },
  { id: "K13", source: "f := (x: int) => (x | x); f(1)", ...stuck },
  { id: "K14", source: "f(x: any): int := x; f(())", ...stuck },
  { id: "K16", source: "(check<succeeds>{ fail }; 1) | 2", ...stuck },
  { id: "K17", source: "all{ 1 | (check<succeeds>{ fail }; 2) }", ...stuck },
  { id: "K19", source: "x := check<decides>{ 1 | 2 }; 3", ...stuck },
  { id: "K20", source: "one{ fail | check<succeeds>{ fail } }", ...stuck },
  { id: "K21", source: "check<decides>{ check<succeeds>{ fail } | 1 }", ...stuck },
  { id: "K22", source: "x: any; check<succeeds>{ fail }; x = 1; x = 2", ...done() },
  { id: "K23", source: "x: any; check<succeeds>{ fail }; x > 0; x = 0", ...done() },
  { id: "K24", source: "x: any; check<succeeds>{ x > 0 }; x = 0", ...stuck },
  { id: "K25", source: "x: any; check<succeeds>{ x > 0 }; x = 1; 7", ...done("7") },
  { id: "K27", source: "one{ (check<succeeds>{ fail }; fail) | 2 }", ...done("2") },
  { id: "K29", source: "f := (x: int) => x > 0; g := (y: int) => f(y); all{ g[0] }", ...stuck },
  { id: "K30", source: "for (i := 1|2) { f := (x: int) => x > 1; f(i) }", ...stuck },
  { id: "K31", source: "f(x: int): int := (x | x); f(1)", ...stuck },
  {
    id: "K32",
    source: "f(x: any): int := x; f(1 | ())",
    status: "stuck",
    answers: ["1"],
  },
  // Statements as terms: an equation is Essential Verse's MUnif, both
  // sides matched against one input, so a tuple on the right binds x to a
  // tuple of new parts first (MTup), and `:t` applies t to x itself. A
  // value equals itself (EqVal), a function too.
  { id: "S1", source: "x: any; x = ((x,),); x[0] = 9", ...done() },
  { id: "S2", source: "x := ((x,),); x[0] = 9", ...stuck },
  { id: "S3", source: "x: any; ((x,),) = x; x[0] = 9", ...stuck },
  { id: "S4", source: "x: any; y := (x = ((x,),)); x[0] = 9", ...done() },
  { id: "S7", source: "f := (y: any) => y; x: any; x = f[((x,),)]; x[0] = 9", ...stuck },
  { id: "S8", source: "x: any; x = (x, 1); x[1] = 2", ...done() },
  { id: "S9", source: "x: any; x = (1, x); x[0] = 1; 5", ...stuck },
  { id: "S10", source: "x: any; z := (x, 1); x = z; x[1] = 2", ...stuck },
  { id: "S11", source: "x: any; x = (x, 1); x[0] = 5", ...done() },
  { id: "S12", source: "x: any; x = (x, 1); x[1]", ...stuck },
  { id: "S13", source: "x: any; (x, 1) = ((x,), 1); x[0] = 3", ...done() },
  { id: "S14", source: "x: any; x = ((x,),) | 7; x[0] = 9", ...stuck },
  { id: "S15", source: "x: any; x = (((x,),) | 7); x[0] = 9", ...stuck },
  { id: "S16", source: "x: any; x = if (1 = 1) then { ((x,),) } else { 7 }; x[0] = 9", ...done() },
  { id: "S17", source: "x: any; x = { 3; ((x,),) }; x[0] = 9", ...done() },
  { id: "S18", source: "x: any; y: any; x = (y,); y = (x,); x[0] = 9", ...done() },
  { id: "S19", source: "x: any; x = (x,); x[0] = 9", ...done() },
  { id: "S20", source: "x: any; x = (x, x); x[0] = 5", ...done() },
  { id: "S21", source: "x: any; x = all{ (x,) }; x[0] = 9", ...stuck },
  { id: "S22", source: "x: any; x = one{ ((x,),) }; x[0] = 9", ...stuck },
  { id: "S23", source: "x: any; x = (((x,),) where 1 = 1); x[0] = 9", ...done() },
  { id: "S24", source: "x: any; x = check<succeeds>{ ((x,),) }; x[0] = 9", ...stuck },
  { id: "S26", source: "x: any; x = ((x,),); 5", ...stuck },
  { id: "T1", source: "x: any; x = :int; x = 3; x", ...done("3") },
  { id: "T2", source: "t := (k: any) => k + 1; x: any; x = :t; x = 3; x", ...done() },
  { id: "T3", source: "x: any; x = for (i := 1|2) { :int }; x = (5, 6); x", ...done("(5, 6)") },
  { id: "T4", source: "x: any; x = for (i := 1|2) { i }; x", ...done("(1, 2)") },
  { id: "T5", source: "x: any; x = (1 | 2); x", ...done("1", "2") },
  { id: "T6", source: "x: any; y: any; (x, y) = (1, 2); (y, x)", ...done("(2, 1)") },
  { id: "T7", source: "x: any; x = (3, :int); x[1] = 4; x", ...done("(3, 4)") },
  { id: "T8", source: "f := (y: any) => (y = :int; 1); f[5]", ...done("1") },
  { id: "T9", source: "x: any; x = if (1 = 1) then { :int } else { 7 }; x = 2; x", ...done("2") },
  { id: "T10", source: "x: any; :int = x; x = 3; x", ...done("3") },
  { id: "T11", source: "x: any; x = (y := :int); x = 3; x", ...done("3") },
  { id: "T12", source: "x: any; x = ((z: int) => z); x[4]", ...done("4") },
  { id: "T13", source: "x: any; x = for (i := 1|2) { :int }; x", ...stuck },
  { id: "R1", source: "x: any; x = x; 5", ...done("5") },
  { id: "R2", source: "x: any; x = x; x = 3; x", ...done("3") },
  { id: "R3", source: "f := (y: any) => y; f = f; 1", ...done("1") },
  { id: "R5", source: "x: any; y: any; x = y; y = x; 5", ...done("5") },
  { id: "Q1", source: "p := (int,); p = ((v: any) => v)[p]; 1", ...done("1") },
  { id: "Q3", source: "p := (int,); p = ((v: any) => v)(p); 1", ...done("1") },
  {
    id: "W3",
    source: "if (exists x, y { x = (y, 1); 1 }) then { y = 5; x } else { 0 }",
    ...done("(5, 1)"),
  },
  { id: "W6", source: "t := (i: int)<decides> => (3, 7)[i]; exists i { i = :t }", ...done() },
  // An equation on the right is split (Norm2): each part meets x, not the
  // other part, so an outer x inside a search waits in both (review round 1).
  {
    id: "Q1",
    source: "x: any; all{ y: any; z: any; x = ((y,) = (z,)); y = 1; z = 2 }",
    ...stuck,
  },
  {
    id: "Q11",
    source: "x: any; if (y: any; z: any; x = ((y,) = (z,)); y = 1; z = 2) then { 1 } else { 2 }",
    ...stuck,
  },
  {
    id: "Q12",
    source: "x: any; one{ (y: any; z: any; x = ((y,) = (z,)); y = 1; z = 2) | 7 }",
    ...stuck,
  },
  // Norm2 through the rules that hand the value on (Norm1, a resolved
  // choice or if, a block, MDef): each part meets x (review round 2).
  {
    id: "Y0",
    source: "x: any; all{ y: any; z: any; w: any; x = { 1; (y,) = (z,) }; y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Y1",
    source:
      "x: any; all{ y: any; z: any; w: any; x = (((y,) = (z,)) | ((y,) = (z,))); y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Y2",
    source:
      "x: any; all{ y: any; z: any; w: any; x = (if (1 = 1) then { (y,) = (z,) } else { 0 }); y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Y4",
    source:
      "x: any; all{ y: any; z: any; w: any; x = (((y,) = (z,)) where 1 = 1); y = 1; z = 2 }; 5",
    ...done("5"),
  },
  {
    id: "Y5",
    source: "x: any; all{ y: any; z: any; w: any; { 1; x } = ((y,) = (z,)); y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Y6",
    source: "x: any; all{ y: any; z: any; w: any; x = exists k { (y,) = (z,) }; y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Y7",
    source:
      "x: any; all{ y: any; z: any; w: any; r := (x = ((y,) = (z,))); r = (1,); y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Z12",
    source:
      "f := (a: any) => 5; x: any; all{ y: any; z: any; f[x = ((y,) = (z,))]; y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Z13",
    source: "x: any; all{ y: any; z: any; x = (k := ((y,) = (z,))); y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Z15",
    source: "x: any; all{ y: any; z: any; x = ((y,) = (k := (z,))); y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Z17",
    source: "x: any; all{ y: any; z: any; x = ((y,) = { 1; (z,) }); y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Z18",
    source: "x: any; all{ y: any; z: any; x = ({ 1; (y,) } = (z,)); y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Z19",
    source: "x: any; all{ y: any; z: any; x = (((y,) | (y,)) = (z,)); y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Z20",
    source:
      "x: any; all{ y: any; z: any; x = (if (1 = 1) then { (y,) } else { 0 } = (z,)); y = 1; z = 2 }; 5",
    ...stuck,
  },
  {
    id: "Z21",
    source: "x: any; all{ y: any; z: any; x = ({ 1; (y,) = (z,) } = (z,)); y = 1; z = 2 }; 5",
    ...stuck,
  },
  // `(:t) = e` is the ascription `e |> t` and `(x: t) = e` is `x := e |> t`
  // (DSTY, DSWILD2): in a domain `y := e; check<succeeds>{t[y]}; y |> t`
  // (TOfTypeVD), in a range without the final assertion (TOfTypeVR).
  { id: "C6", source: "f := (y: any) => (:int = y); f[()]", ...stuck },
  { id: "E11", source: "f := (y: any) => (:tuple = y); f[3]", ...stuck },
  { id: "E13", source: "g := (z: int) => z; f := (y: any) => (:g = y); f[()]", ...stuck },
  {
    id: "N6",
    source: "x: any; if ({ x = 1; x } = (:int = ())) then { 7 } else { 8 }",
    ...done("8"),
  },
  { id: "N7", source: "x: any; if (x = (:int = ())) then { 7 } else { 8 }", ...done("8") },
  {
    id: "W5a",
    source: "t := (i: int)<decides> => (3, 7)[i]; exists i { :t = i }",
    ...done("3", "7"),
  },
  {
    id: "Y90",
    source: "f := ((a: any) = ((y: any,) = (z: any,))) => (y = 1; z = 2; 5); x: any; all{ f[x] }",
    ...done("()"),
  },
  { id: "Z5", source: "f := ((a: any) = (1 = 2)) => 5; x: any; all{ f[x] }; 5", ...done("5") },
  {
    id: "Z6",
    source: "f := ((a: any) = (y: any,)) => (a = (2,); y = 1); x: any; all{ f[x] }; 5",
    ...done("5"),
  },
  {
    id: "Z7",
    source: "f := ((a: any) = ((y: any,) = (z: any,))) => (y = 1; z = 2; 5); x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "Z8",
    source:
      "f := ((a: any) = (y: any,)) => (z: any; a = (z,); y = 1; z = 2; 5); x: any; all{ f[x] }",
    ...done("()"),
  },
  { id: "T10a", source: "x: any; :int = x; x = 3; x", ...done("3") },
  { id: "AS1", source: "x: any; :int = 3", ...done("3") },
  { id: "AS2", source: ":int = (1, 2)", ...done() },
  { id: "AS3", source: "t := (k: any) => k + 1; :t = 3", ...done("4") },
  { id: "AS4", source: "f := ((a: any) = 3) => a; f[7]", ...done("3") },
  { id: "AS5", source: "y: any; :int = y; y = 4; y", ...done("4") },
  { id: "AS6", source: "t := (k: any) => (k | k + 1); :t = 3", ...stuck },
  // Norm2 in a match (review round 3): a body's tail `x = T` meets T with q
  // as the value (R*), and the `u = e` of a part whose rule is an equation
  // is split too, `v = u; v = e` (P*).
  {
    id: "NR1",
    source:
      "f := (x: any) => (y: any; z: any; y = 1; z = 2; x = { 1; (y,) = (z,) }); x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "NR10",
    source:
      "f := (x: any) => (y: any; z: any; y = 1; z = 2; x = { 1; (y,) = (z,) }; 0); x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "NR11",
    source:
      "f := (x: any) => (y: any; z: any; y = 1; z = 2; x = ((y,) = (z,))); x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "NR12",
    source:
      "f := (x: any) => (y: any; z: any; y = 1; z = 2; x = (k := ((y,) = (z,)))); x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "NR13",
    source:
      "f := (x: any) => (y: any; z: any; y = 1; z = 2; x = (if (1 = 1) then { (y,) = (z,) } else { 0 })); x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "NR14",
    source:
      "f := (x: any) => (y: any; z: any; y = 1; z = 2; if (1 = 1) then { x = { 1; (y,) = (z,) } } else { 0 }); x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "NR15",
    source:
      "f(x: any): any := (y: any; z: any; y = 1; z = 2; x = { 1; (y,) = (z,) }); x: any; all{ f[x] }",
    ...stuck,
  },
  { id: "NR16", source: "x: any; all{ w := 3; x = (((x,) = w) where 1 = 1); 5 }", ...done("()") },
  { id: "NR17", source: "x: any; all{ w := 3; x = (((x,) = w) where 1 = 1) }; 5", ...done("5") },
  {
    id: "NR22",
    source:
      "f := (x: any, w: any) => (x = { 1; (((x,) = w) where 1 = 1) }); x: any; all{ f[x, 3] }",
    ...done("()"),
  },
  { id: "NP1", source: "f := ((y: any,) = 3) => 5; x: any; all{ f[x] }", ...done("()") },
  { id: "NP2", source: "w := 3; f := ((y: any,) = w) => 5; x: any; all{ f[x] }", ...done("()") },
  { id: "NP3", source: "f := (3 = (y: any,)) => 5; x: any; all{ f[x] }", ...stuck },
  { id: "NP4", source: "f := (3 = 4) => 5; x: any; all{ f[x] }", ...stuck },
  { id: "NP5", source: "w := 3; v := 4; f := (w = v) => 5; x: any; all{ f[x] }", ...stuck },
  { id: "NP6", source: "f := ((y: any,) = { 1; 3 }) => 5; x: any; all{ f[x] }", ...done("()") },
  {
    id: "NP7",
    source: "g := (a: any) => a; f := ((y: any,) = g[3]) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  { id: "NP10", source: "x: any; all{ x = (((x,) = 3) where 1 = 1) }; 5", ...done("5") },
  {
    id: "NP12",
    source: "f := (a: any, (y: any,) = 3) => 5; x: any; all{ f[1, x] }",
    ...done("()"),
  },
  // Review round 4: a tuple of integers matched against a rigid input
  // gives the tuple as its value (CT*); a where or a part with binders on
  // the right keeps its own rule (W*, H2, L*).
  { id: "CT1", source: "f := ((3,) = 3) => 5; x: any; all{ f[x] }", ...done("()") },
  { id: "CT2", source: "f := ((3,) = (4,)) => 5; x: any; all{ f[x] }", ...done("()") },
  { id: "CT3", source: "f := ((3,) = (a: any, b: any)) => 5; x: any; all{ f[x] }", ...done("()") },
  { id: "CT4", source: "f := ((a: any, b: any) = (3,)) => 5; x: any; all{ f[x] }", ...done("()") },
  { id: "CT7", source: "x: any; all{ x = (((3,) = 3) where 1 = 1); 5 }", ...done("()") },
  {
    id: "CT9",
    source: "f := (x: any) => (x = (((3,) = 3) where 1 = 1)); x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "CT10",
    source: "f := (((3,),) = (a: any,)) => (a = 4; 5); x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "CT11",
    source: "f := ((a: any,) = ((3,),)) => (a = 4; 5); x: any; all{ f[x] }",
    ...done("()"),
  },
  { id: "CT12", source: "x: any; all{ (3,) = x; x = 3 }", ...stuck },
  {
    id: "CT13",
    source: "g := (a: any) => a; f := ((3,) = g[3]) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  { id: "CT15", source: "x: any; all{ x = (3,); x = 3 }", ...stuck },
  {
    id: "W0_6",
    source: "f := ({ 1; 3 } = ((3 = (3, 4)) where 1 = 1)) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "W2_6",
    source: "f := ((b: any,) = ((3 = (3, 4)) where 1 = 1)) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "W2_13",
    source: "f := ((b: any,) = ((3 = (c: any, d: any)) where 1 = 1)) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "W0_9",
    source: "f := ({ 1; 3 } = ((3 = (c: any, d: any)) | 7)) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "W0_10",
    source:
      "f := ({ 1; 3 } = (if (1 = 1) then { (3 = (c: any, d: any)) } else { 0 })) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "W0_12",
    source: "f := ({ 1; 3 } = exists e { (3 = (c: any, d: any)) }) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "H2",
    source:
      "v := 3; g := (a: any) => a; f := ((4 | 3) = ((g[3] = (v,)) where 1 = 1)) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  { id: "X1", source: "f := (((3,) = (a: any,)) | 3) => 5; f[(3,)]", ...done("5") },
  {
    id: "X2",
    source: "f := (if (1 = 1) then { ((3,) = (a: any,)) } else { 3 }) => 5; f[(3,)]",
    ...done("5"),
  },
  // Review round 5: at MTop a function term leaves its input alone, its
  // value is the lambda (FT*); `()` is MTup with no items (E1, E3, P40).
  {
    id: "FT1",
    source: "x: any; all{ x = (((3,) = type{(:int) => :int}) where 1 = 1); 5 }",
    ...done("()"),
  },
  { id: "FT3", source: "x: any; all{ x = ((3,) = type{(:int) => :int}); 5 }", ...stuck },
  { id: "FT4", source: "x: any; all{ x = ((3 = type{(:int) => :int}) where 1 = 1); 5 }", ...stuck },
  {
    id: "FT5",
    source: "x: any; all{ x = (((3,) = ((z: any) => z)) where 1 = 1); 5 }",
    ...done("()"),
  },
  {
    id: "FT12",
    source: "f := (x: any) => (x = (((3,) = ((z: any) => z)) where 1 = 1)); x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "FT13",
    source: "x: any; all{ x = (((y: any,) = ((z: any) => z)) where 1 = 1); 5 }",
    ...done("()"),
  },
  {
    id: "E1",
    source: "g := (a: any) => a; f := ((() = g[3])) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  { id: "E3", source: "x: any; all{ x = ((() = 3) where 1 = 1); 5 }", ...done("()") },
  {
    id: "R5P40",
    source:
      "v := 3; g := (a: any) => a; t := type{((if (1 = 1) then { exists e1 { exists e2 { (() = g[3]) } } } else { (v,) })) => :any}; h := (a: any) => a; f := t[h]; x: any; all{ f[x] }",
    ...done("()"),
  },
  // The check ahead of a fork tries nothing that binds an unknown the
  // alternatives reach, where they reach a rigid one: an alternative may
  // alias it to that rigid unknown, and the work then waits (CA*, K*, G*).
  { id: "ACA1", source: "x: any; all{ v: any; v = (x | x); v = (1,); v = 3 }; 5", ...stuck },
  { id: "ACA2", source: "x: any; all{ v := (x | x); v = 1; v = 2 }; 5", ...stuck },
  { id: "ACA3", source: "x: any; if (v := (x | x); v = 1; v = 2) then { 1 } else { 2 }", ...stuck },
  {
    id: "ACA4",
    source: "f := (x: any) => one{ (v := (x | x); v = 1; v = 2; 7) | 8 }; x: any; f[x]",
    ...stuck,
  },
  { id: "ACA5", source: "x: any; all{ v := (x | 5); v = 1; v = 2 }; 5", ...stuck },
  {
    id: "AG0",
    source: "v := 3; g := (a: any) => a; f := ((v | 3) = (a: any,)) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG1",
    source:
      "v := 3; g := (a: any) => a; f := ((v | 3) = { 1; (a: any,) }) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG10",
    source:
      "v := 3; g := (a: any) => a; f := ((v | 3) = (if (1 = 1) then { (a: any,) = v } else { 0 })) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG11",
    source:
      "v := 3; g := (a: any) => a; f := ((v | 3) = (k := ((a: any,) = v))) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG12",
    source:
      "v := 3; g := (a: any) => a; f := ((v | 3) = (((a: any,) = v) | 4)) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG13",
    source:
      "v := 3; g := (a: any) => a; f := ((v | 3) = (((a: any,) = v) where 1 = 1)) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "AG14",
    source:
      "v := 3; g := (a: any) => a; f := (((b: any,) | 3) = { 1; ((a: any,) = v) }) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG15",
    source:
      "v := 3; g := (a: any) => a; f := (((b: any, c: any) | (d: any, e: any)) = { 1; ((a: any,) = v) }) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "AG16",
    source:
      "v := 3; g := (a: any) => a; f := ((b: any, c: any) = { 1; ((a: any,) = (d: any,)) }) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "AG17",
    source:
      "v := 3; g := (a: any) => a; f := ({ 1; (b: any, c: any) } = { 1; (v = (d: any,)) }) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "AG2",
    source:
      "v := 3; g := (a: any) => a; f := ((v | 3) = ((a: any,) = v)) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG3",
    source:
      "v := 3; g := (a: any) => a; f := ((v | 3) = { 1; ((a: any,) = v) }) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG4",
    source:
      "v := 3; g := (a: any) => a; f := ((v | 3) = { 1; ((a: any,) = 3) }) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG5",
    source:
      "v := 3; g := (a: any) => a; f := ({ 1; v } = { 1; ((a: any,) = v) }) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG6",
    source:
      "v := 3; g := (a: any) => a; f := ((if (1 = 1) then { v } else { 3 }) = { 1; ((a: any,) = v) }) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG7",
    source:
      "v := 3; g := (a: any) => a; f := ((k := v) = { 1; ((a: any,) = v) }) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG8",
    source:
      "v := 3; g := (a: any) => a; f := (exists e { v } = { 1; ((a: any,) = v) }) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AG9",
    source:
      "v := 3; g := (a: any) => a; f := (v = { 1; ((a: any,) = v) }) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  {
    id: "AJ1",
    source: "x: any; all{ a: any; (if (x = 1) then { x } else { x }) = ((a,) = 3); 5 }",
    ...done("()"),
  },
  { id: "AJ10", source: "x: any; all{ a: any; (x | x) = ((a,) = (:int,)); a = (); 5 }", ...stuck },
  { id: "AJ11", source: "x: any; all{ a: any; (x | x) = (a, :int); 5 }", ...stuck },
  { id: "AJ2", source: "x: any; all{ a: any; one{ x = 1; x } = ((a,) = 3); 5 }", ...done("()") },
  {
    id: "AJ3",
    source: "h := (k: any) => k; x: any; y: any; all{ a: any; y[x] = ((a,) = 3); 5 }",
    ...done("()"),
  },
  { id: "AJ4", source: "x: any; all{ a: any; (x | x) = (a,); (x | x) = 3; 5 }", ...stuck },
  { id: "AJ5", source: "all{ a: any; (4 | 5) = ((a,) = 3); 5 }", ...done("()") },
  { id: "AJ6", source: "all{ a: any; (4 | (5,)) = ((a,) = 3); 5 }", ...done("()") },
  { id: "AJ7", source: "x: any; all{ a: any; (x | (5,)) = ((a,) = (6,)); a }", ...stuck },
  { id: "AJ8", source: "x: any; all{ a: any; (x | x) = (a,); 5 }", ...stuck },
  { id: "AJ9", source: "x: any; all{ a: any; (x | x) = :int; 5 }", ...stuck },
  { id: "AK1", source: "x: any; all{ a: any; (x | 3) = ((a,) = 3); 5 }", ...stuck },
  {
    id: "AK10",
    source: "f := ((3 | 4) = ((a: any,) = 3)) => 5; x: any; r := all{ f[x] }; x = 3; r",
    ...done("()"),
  },
  { id: "AK11", source: "x: any; all{ a: any; ((x | x) where 1 = 1) = ((a,) = 3); 5 }", ...stuck },
  { id: "AK12", source: "x: any; all{ a: any; (k := (x | x)) = ((a,) = 3); 5 }", ...stuck },
  { id: "AK13", source: "x: any; all{ a: any; ((x | x), 1) = (((a,) = 3), 1); 5 }", ...done("()") },
  { id: "AK14", source: "x: any; all{ a: any; { 1; (x | x) } = ((a,) = 3); 5 }", ...stuck },
  { id: "AK2", source: "x: any; all{ a: any; (x | x) = ((a,) = 3); 5 }", ...stuck },
  { id: "AK3", source: "x: any; all{ a: any; (x | x) = { 1; ((a,) = 3) }; 5 }", ...stuck },
  {
    id: "AK4",
    source: "f := (x: any) => (a: any; (x | x) = ((a,) = 3)); x: any; all{ f[x] }",
    ...stuck,
  },
  { id: "AK5", source: "x: any; all{ a: any; q := ((x | x) = ((a,) = 3)); 5 }", ...stuck },
  {
    id: "AK6",
    source: "x: any; all{ a: any; (if (1 = 1) then { x } else { 3 }) = ((a,) = 3); 5 }",
    ...stuck,
  },
  {
    id: "AK7",
    source: "x: any; all{ a: any; (if (x = x) then { x } else { 3 }) = ((a,) = 3); 5 }",
    ...stuck,
  },
  {
    id: "AK8",
    source: "f := ((if (1 = 1) then { 3 } else { 4 }) = ((a: any,) = 3)) => 5; x: any; all{ f[x] }",
    ...stuck,
  },
  { id: "AK9", source: "f := ((3 | 4) = ((a: any,) = 3)) => 5; x: any; all{ f[x] }", ...stuck },
  {
    id: "AP66",
    source:
      "v := 3; g := (a: any) => a; h0 := g; f := (((k1 := { 1; ((3,) = (3,)) }) = (if (1 = 1) then { ((v,) = v) } else { (a2: any,) }))) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  // A tuple of integers is matched by MTup like any other (CT*, E*, P40).
  { id: "TCT1", source: "f := ((3,) = 3) => 5; x: any; all{ f[x] }", ...done("()") },
  {
    id: "TCT10",
    source: "f := (((3,),) = (a: any,)) => (a = 4; 5); x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "TCT11",
    source: "f := ((a: any,) = ((3,),)) => (a = 4; 5); x: any; all{ f[x] }",
    ...done("()"),
  },
  { id: "TCT12", source: "x: any; all{ (3,) = x; x = 3 }", ...stuck },
  {
    id: "TCT13",
    source: "g := (a: any) => a; f := ((3,) = g[3]) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  { id: "TCT14", source: "f := ((3,)) => 5; x: any; all{ f[x]; x = 3 }", ...stuck },
  { id: "TCT15", source: "x: any; all{ x = (3,); x = 3 }", ...stuck },
  { id: "TCT16", source: "x: any; all{ x = ((3,), 4); x = (5, 4) }", ...stuck },
  { id: "TCT2", source: "f := ((3,) = (4,)) => 5; x: any; all{ f[x] }", ...done("()") },
  { id: "TCT3", source: "f := ((3,) = (a: any, b: any)) => 5; x: any; all{ f[x] }", ...done("()") },
  { id: "TCT4", source: "f := ((a: any, b: any) = (3,)) => 5; x: any; all{ f[x] }", ...done("()") },
  {
    id: "TCT5",
    source: "f := ((a: any,) = (3,)) => a; x: any; r := all{ f[x] }; x = (3,); r",
    ...done("(3,)"),
  },
  { id: "TCT6", source: "x: any; all{ q := (((3,) = 3) where 1 = 1); 5 }", ...done("()") },
  { id: "TCT7", source: "x: any; all{ x = (((3,) = 3) where 1 = 1); 5 }", ...done("()") },
  { id: "TCT8", source: "f := (x: any) => ((3,) = 3); x: any; all{ f[x] }", ...done("()") },
  {
    id: "TCT9",
    source: "f := (x: any) => (x = (((3,) = 3) where 1 = 1)); x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "TP40",
    source:
      "v := 3; g := (a: any) => a; t := type{((if (1 = 1) then { exists e1 { exists e2 { (() = g[3]) } } } else { (v,) })) => :any}; h := (a: any) => a; f := t[h]; x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "TE1",
    source: "g := (a: any) => a; f := ((() = g[3])) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  {
    id: "TE2",
    source: "g := (a: any) => a; f := (((4,) = g[3])) => 5; x: any; all{ f[x] }",
    ...done("()"),
  },
  { id: "TE3", source: "x: any; all{ x = ((() = 3) where 1 = 1); 5 }", ...done("()") },
  // The check ahead also leaves alone what work it does not run may alias:
  // a later call, choice or search (review round 7, D*).
  { id: "R7D1", source: "x: any; all{ w: any; v := (w | w); w = x; v = 1; v = 2 }; 5", ...stuck },
  {
    id: "R7D2",
    source: "x: any; all{ w: any; v := (w | w); w = (x,); k: any; v = (k,); k = 1; k = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D3",
    source: "g := (a: any) => a; x: any; all{ v := (g[x] | g[x]); v = 1; v = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D4",
    source: "x: any; all{ c := ((a: any) => x); v := (c[0] | c[0]); v = 1; v = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D5",
    source: "x: any; all{ t := (x, 7); v := (t[0] | t[0]); v = 1; v = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D6",
    source: "x: any; all{ t := (x, 7); i := (0 | 1); v := t[i]; v = 1; v = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D7",
    source: "x: any; all{ t := (x, x); i: any; v := t[i]; v = 1; v = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D8",
    source: "x: any; all{ i := (0 | 1); v := (if (i = 0) then { x } else { x }); v = 1; v = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D9",
    source: "x: any; all{ i := (0 | 1); v := one{ i; x }; v = 1; v = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D10",
    source:
      "x: any; all{ i := (0 | 1); v := for (j := i) { x }; k: any; v = (k,); k = 1; k = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D11",
    source: "g := (a: any) => a; x: any; all{ i := (0 | 1); v := g[x]; v = 1; v = 2 }; 5",
    ...stuck,
  },
  { id: "R7D12", source: "x: any; all{ i := (0 | 1); v: any; v = x; v = 1; v = 2 }; 5", ...stuck },
  { id: "R7D13", source: "x: any; all{ i := (0 | 1); v: any; v = 1; v = 2 }; 5", ...done("5") },
  { id: "R7D14", source: "x: any; all{ v := (3 | 4); v = 1; v = 2 }; 5", ...done("5") },
  { id: "R7D15", source: "x: any; all{ v := (3 | 4); w: any; w = 1; w = 2 }; 5", ...done("5") },
  { id: "R7D16", source: "x: any; all{ v := (x | x); w: any; w = 1; w = 2 }; 5", ...done("5") },
  {
    id: "R7D17",
    source: "x: any; all{ w: any; v := ((w = x; 1) | 2); w = 1; w = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D18",
    source: "x: any; all{ w: any; v := ((w = x; 1) | (w = x; 2)); w = 1; w = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D19",
    source:
      "f := (p: any, w: any) => (p = w); x: any; all{ w: any; v := (f[x, w] | f[x, w]); w = 1; w = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D20",
    source:
      "x: any; all{ w: any; c := ((a: any) => (w = x)); v := (c[0] | c[0]); w = 1; w = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D21",
    source: "x: any; all{ w: any; v := (1 | 2); u: any; u = w; w = x; u = 1; u = 2 }; 5",
    ...stuck,
  },
  { id: "R7D22", source: "x: any; y: any; all{ all{ v := (x | y); v = 1; v = 2 } }; 5", ...stuck },
  {
    id: "R7D23",
    source: "x: any; all{ y: any; all{ v := (y | y); v = 1; v = 2 }; y = x }; 5",
    ...stuck,
  },
  {
    id: "R7D24",
    source: "x: any; all{ w: any; v := (w | w); k: any; k = x; w = k; v = 1; v = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D30",
    source: "g := (a: any) => a; x: any; all{ i := (0 | 1); v := g[x]; v = 1; v = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D31",
    source:
      "g := (a: any) => a; x: any; if (i := (0 | 1); v := g[x]; v = 1; v = 2) then { 1 } else { 2 }",
    ...stuck,
  },
  {
    id: "R7D32",
    source: "x: any; all{ i := (0 | 1); v := all{ x }; k: any; v = (k,); k = 1; k = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D33",
    source: "x: any; all{ i := (0 | 1); v := check<succeeds>{ x }; v = 1; v = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D34",
    source: "x: any; all{ i := (0 | 1); v := :any; v = x; v = 1; v = 2 }; 5",
    ...stuck,
  },
  { id: "R7D35", source: "x: any; all{ i := (0 | 1); v := any[x]; v = 1; v = 2 }; 5", ...stuck },
  { id: "R7D36", source: "x: any; all{ i := (0 | 1); v := int[x]; v = 1; v = 2 }; 5", ...stuck },
  { id: "R7D37", source: "x: any; all{ i := (0 | 1); (v: int) = x; v = 1; v = 2 }; 5", ...stuck },
  {
    id: "R7D38",
    source:
      "t := (a: any) => a; x: any; all{ i := (0 | 1); v: t; v = x; w: any; w = v; w = 1; w = 2 }; 5",
    ...stuck,
  },
  {
    id: "R7D39",
    source:
      "g := (a: any) => a; x: any; all{ i := (0 | 1); exists v { (v, 1) = g[(x, 1)]; v = 1; v = 2 } }; 5",
    ...stuck,
  },
  {
    id: "R7D40",
    source: "x: any; all{ i := (0 | 1); j := (0 | 1); v := (x, x)[j]; v = 1; v = 2 }; 5",
    ...stuck,
  },
  { id: "R7D41", source: "x: any; all{ i := (0 | 1); v := (x | x); v = 1; v = 2 }; 5", ...stuck },
  {
    id: "R7D42",
    source:
      "g := (a: any) => a; f := (x: any) => one{ (i := (0 | 1); v := g[x]; v = 1; v = 2; 7) | 8 }; x: any; f[x]",
    ...stuck,
  },
  // A function equals itself and a search's copy of it (F13, F14), not the
  // closures two calls make (F2) nor two wrappers of one function (F21).
  { id: "F13", source: "f := (x: any) => x; x := all{ f }; x[0] = f; 5", ...done("5") },
  { id: "F14", source: "f := (x: any) => x; x := all{ f | f }; x[0] = x[1]; 5", ...done("5") },
  {
    id: "F2",
    source: "h := (y: any) => ((x: any) => x + y); a := h[1]; b := h[1]; a = b; 5",
    ...stuck,
  },
  {
    id: "F21",
    source: "f := (x: int) => x; t := type{(:int) => :int}; a := t[f]; b := t[f]; a = b; 5",
    ...stuck,
  },
  // Ranges (measured with --assume-verified, as funl runs). A declared range
  // is `e |> t` in the range: check<succeeds>{t[q]}, broken (stuck)
  // when t rejects the result, whatever the effect. A `:t` in a body is the
  // assertion `q |> t`, run as t[q] on the new unknown q.
  { id: "O1", source: "f(x: any): int := x; f[()]", ...stuck },
  { id: "O2", source: "f(x: any): int := x; f[3]", ...done("3") },
  { id: "O3", source: "f := (x: any) => :int; f[()]", ...stuck },
  { id: "O8", source: "f(x: any): int := x; one{ f[()] | 7 }", ...stuck },
  { id: "O9", source: "f(x: any): int := (x | 9); all{ f[()] }", ...stuck },
  { id: "O10", source: "f(x: any)<decides>: int := x; one{ f[()] | 7 }", ...stuck },
  { id: "R3", source: "ten := (r: any) => r * 10; f(n: int): ten := n; f[4]", ...done("40") },
  {
    id: "R4",
    source:
      "nat := (k: any) => { k >= 0; k }; f(n: int)<decides>: nat := n - 5; all{ f[7] | f[3] }",
    ...stuck,
  },
  {
    id: "R5",
    source: "two := (r: any) => (r | r + 1); f(n: int): two := n; f[4]",
    ...stuck,
  },
  { id: "R8", source: "f := (x: any) => (:int, :int); f[0]", ...stuck },
  { id: "R9", source: "f := (x: any) => (y: int); f[0]", ...stuck },
  { id: "R10", source: "f(x: any): int := (x | 9); f[3]", ...done("3", "9") },
  { id: "R11", source: "k := 5; f(n: int): int := k; f[0]", ...done("5") },
  // No occurs check: an equation that would make a tuple contain itself is
  // one no rule reduces, until its unknown gets a value elsewhere.
  { id: "OC1", source: "x: any; ys := for (i := 1 | 2) { x[0] }; x = (ys,); ys", ...stuck },
  { id: "OC2", source: "x: any; x = (x,); 5", ...stuck },
  { id: "OC3", source: "x: any; y: any; x = (y,); y = (x,); 5", ...stuck },
  { id: "OC4", source: "x: any; x = (x, 1); 5", ...stuck },
  { id: "OC5", source: "x: any; x = (x, 1); x = (1, 1)", ...done() },
  { id: "OC6", source: "x: any; x = (x, 1) | 7", ...stuck },
  { id: "OC7", source: "r := all{ x: any; x = (x,); 5 }; r", ...stuck },
  { id: "OC8", source: "x: any; x = (x,); x = 3", ...done() },
  { id: "OC9", source: "x: any; one{ x = (x,) | 7 }", ...stuck },
  { id: "OC10", source: "x: any; y: any; x = (y, 1); y = (x, 2); x = (1, 1)", ...done() },
  // Operator precedence, as the authors' parser reads it (pc.cmp, all
  // agree): `|` binds tighter than comparisons and `=`, `<` is looser
  // than `>`, both chain to the right, `=` chains to the left, and `,`
  // binds tighter than `;`.
  { id: "PC1", source: "all{ x: any; x = 1 | 7; x }", ...done("(1, 7)") },
  { id: "PC2", source: "all{ x := 1 | 2; x }", ...done("(1, 2)") },
  { id: "PC3", source: "all{ x: any; x | 6 = 5; x }", ...done("(5,)") },
  { id: "PC4", source: "all{ x := 0; x < 1 | 2 }", ...done("(0, 0)") },
  { id: "PC5", source: "all{ 3 < 1 | 5 }", ...done("(3,)") },
  { id: "PC6", source: "all{ 1 | 2 < 3 }", ...done("(1, 2)") },
  { id: "PC7", source: "all{ 1 + 2 | 10 * 3 }", ...done("(3, 30)") },
  { id: "PC8", source: "all{ x: any; x = 1 + 1 | 2 + 3; x }", ...done("(2, 5)") },
  { id: "PC9", source: "all{ 1 < 2 < 3 }", ...done("(1,)") },
  { id: "PC10", source: "all{ 1 < 3 < 2 }", ...done("()") },
  { id: "PC11", source: "all{ 3 > 2 < 5 }", ...done("(3,)") },
  { id: "PC12", source: "all{ 3 > 2 > 1 }", ...done("(3,)") },
  { id: "PC13", source: "all{ x: any; y: any; x = y = 3; (x, y) }", ...done("((3, 3),)") },
  { id: "PC14", source: "all{ (1; 2, 3) }", ...done("((2, 3),)") },
  { id: "PC15", source: "all{ (1, 2; 3) }", ...done("(3,)") },
  { id: "PC16", source: "all{ x: any; x = 3 > 2; x }", ...done("(3,)") },
  { id: "PC17", source: "all{ x: any; (x = 1) | (x = 2); x }", ...done("(1, 2)") },
  { id: "PC18", source: "all{ x := 1 | 2 where x > 1; x }", ...done("(2,)") },
  { id: "PC19", source: "all{ x: int = 3; x }", ...done("(3,)") },
  { id: "PC20", source: "all{ x: int = 2 | 3; x }", ...done("(2, 3)") },
  { id: "PC21", source: "all{ 2 * 3 + 4 }", ...done("(10,)") },
  { id: "PC22", source: "all{ 10 - 2 - 3 }", ...done("(5,)") },
  { id: "PC23", source: "all{ x: any; x = 2 > 1 | 7; x }", ...done("(2,)") },
  { id: "PC24", source: "all{ (x := 1; x) | 4 }", ...done("(1, 4)") },
  { id: "PC25", source: "all{ x: any; x = 1 | 2 = 2; x }", ...done("(2,)") },
  { id: "PC26", source: "all{ 1 | 2 = 1 | 2 }", ...done("(1, 2)") },
  { id: "PC27", source: "all{ x := 2; x > 1 | 0 < 3 }", ...done("(2, 2)") },
  { id: "PC28", source: "all{ (1 | 2) + 10 * (3 | 4) }", ...done("(31, 41, 32, 42)") },
  { id: "PC29", source: "all{ x := 1 + 2 * 3 | 4; x }", ...done("(7, 4)") },
  {
    id: "PC30",
    source: "all{ x: any; y: any; (x, y) = (1 | 2, 3); (x, y) }",
    ...done("((1, 3), (2, 3))"),
  },
  { id: "PC31", source: "all{ x: any; x = 1 | 2 | 3; x }", ...done("(1, 2, 3)") },
  { id: "PC32", source: "all{ 5 >= 5 | 6 }", ...done("(5,)") },
  { id: "PC33", source: "all{ 5 <= 4 | 6 }", ...done("(5,)") },
  { id: "PC34", source: "all{ x := 1 < 2 | 0; x }", ...done("(1,)") },
  { id: "PC35", source: "all{ x := 5; 0 < x < 20 }", ...done("(0,)") },
  { id: "PC36", source: "all{ x := 25; 0 < x < 20 }", ...done("()") },
  { id: "PC37", source: "all{ x: any; x = 1 | 7 where x > 3; x }", ...done("(7,)") },
  { id: "PC38", source: "all{ x := (1, 2; 3, 4); x }", ...done("((3, 4),)") },
  { id: "PC39", source: "all{ f := ((x: int) => x + 1 | 10); f[2] }", ...done("(3, 10)") },
  { id: "PC40", source: "all{ f := ((x: int) => x = 1 | 2); (f[1], f[2]) }", ...done("((1, 2),)") },
  { id: "PC41", source: "all{ (:int) = 3 }", ...done("(3,)") },
  { id: "PC42", source: "all{ x: any; x = (:int) = 3; x }", ...done("(3,)") },
  { id: "PC43", source: "all{ x: any; x = 1 + 2 > 2 | 1; x }", ...done("(3, 3)") },
  {
    id: "PC44",
    source: "all{ x: any; y: any; x = 1 | 2; y = x + 1 | x * 10; (x, y) }",
    ...done("((1, 2), (1, 10), (2, 3), (2, 20))"),
  },
  { id: "PC45", source: "all{ x: any; (x, 2) = (1, 2) | (3, 4); x }", ...done("(1,)") },
  { id: "PC46", source: "all{ f := (x: int) => x; f[(1, 9)] }", ...done("()") },
  { id: "PC47", source: "all{ f := (x: int, y > 7; y: int) => y; f[9] }", ...stuck },
  { id: "PC48", source: "all{ f := (x: int, y: int) => x + y; f[1, 2] }", ...done("(3,)") },
  { id: "PC49", source: "all{ x := 3; y := 1 < x < 5 | 2; y }", ...done("(1,)") },
  { id: "PC50", source: "all{ x: any; x = 7; x > 2 | 9 > 1 }", ...done("(7,)") },
  // where's right side is a braced block alone or a list (`KeyBlock | Defs`).
  { id: "PC51", source: "all{ (1 where {2 = 2}, 3) }", ...done("((1, 3),)") },
  {
    id: "PC52",
    source: "all{ f := (x: int where {x > 0}, y: int) => x + y; f[1, 2] }",
    ...done("(3,)"),
  },
  { id: "PC53", source: "all{ (x := 1 where {2 > 1}, 7) }", ...done("((1, 7),)") },
  { id: "PC54", source: "all{ (1 where 2 = 2, 3) }", ...done("(1,)") },
  // Review round 2 (review-prec/r2.cmp): a where after a braced condition
  // applies to the whole, in parameters too; `where {}` holds nothing.
  { id: "R1", source: "all{ x := 5 where {x > 1} where x < 9; x }", ...done("(5,)") },
  { id: "R2", source: "all{ x: any; x = 5 where {x > 1} where {x < 9}; x }", ...done("(5,)") },
  { id: "R3", source: "all{ (1 where {2 = 2} where 3 = 3, 4) }", ...done("(1,)") },
  { id: "R4", source: "all{ (1 where 3 = 3 where {2 = 2}, 4) }", ...done("(1,)") },
  { id: "R5", source: "all{ (1 where 3 = 3, 5 where {2 = 2}, 4) }", ...done("(1,)") },
  {
    id: "R6",
    source: "all{ f := ((x: int where {x > 0} where {x < 5}, y: int) => x + y); f[1 | 7, 2] }",
    ...done("(3,)"),
  },
  {
    id: "R7",
    source: "all{ f := ((1 | 2 where {3 = 3}, y: int) => y); f[1 | 5, 2] }",
    ...done("(2,)"),
  },
  {
    id: "R8",
    source: "all{ f := ((x := 1 | 2 where {x > 1}, y: int) => x + y); f[1 | 2, 2] }",
    ...done("(4,)"),
  },
  { id: "R9", source: "all{ x := 1 | 2 where {x > 1}, 9; x }", ...done("(2,)") },
  { id: "R10", source: "all{ x: int = 1 | 2 where {x > 1}, 9; x }", ...done("(2,)") },
  { id: "R11", source: "all{ f := ((x: int) => x where {x > 1}); f[1 | 2] }", ...done("(2,)") },
  { id: "R12", source: "all{ f := ((x: int) => x where {x > 1}, 5); f[1][2] }", ...stuck },
  { id: "R13", source: "all{ x := 3 where {y := 1 | 2; y > 1}; x }", ...done("(3,)") },
  { id: "R14", source: "all{ x := 3 where {y := 4}, z := y; z }", ...done("(4,)") },
  { id: "R15", source: "all{ (1 where {2 = 2}; 3, 4) }", ...done("((3, 4),)") },
  { id: "R16", source: "all{ x: any; x = 1 where {}; x }", ...done("(1,)") },
  { id: "R17", source: "all{ (1 where {2 = 2}, (y: int) => y)[0] }", ...done("(1,)") },
  {
    id: "R21",
    source: "all{ g := ((x: int) => (y: int) => x + y where {y > 1}); g[1][1 | 2] }",
    ...done("(3,)"),
  },
  { id: "R24", source: "all{ x := (1 where {2 = 2}) | 5; x }", ...done("(1, 5)") },
  { id: "R25", source: "all{ f := ((x: int where {x > 0}; 5) => x); f[5] }", ...stuck },
  { id: "R26", source: "all{ g := ((a: int) => a); g[3 where {1 = 1}, 4] }", ...done("()") },
  { id: "R27", source: "all{ x := 1 where {2 = 2} where 3 = 3, y := 2; y }", ...done("(2,)") },
  // Tuple + (n4.cmp): + appends two tuples, as the rewriter's reduceArithOp
  // Add on two arrays, and waits for unknown operands (so it does not run
  // backwards); an integer with a tuple, and -, * and < on tuples, are stuck.
  { id: "TP1", source: "all{ (3, 5) + (2, 3) }", ...done("((3, 5, 2, 3),)") },
  { id: "TP2", source: "all{ () + (2, 3) }", ...done("((2, 3),)") },
  { id: "TP3", source: "all{ (2, 3) + () }", ...done("((2, 3),)") },
  { id: "TP4", source: "all{ () + () }", ...done("((),)") },
  { id: "TP5", source: "all{ 1 + (2, 3) }", ...stuck },
  { id: "TP6", source: "all{ (2, 3) + 1 }", ...stuck },
  {
    id: "TP7b",
    source: "all{ x:any; y:any; z := (x, 1) + (y,); x = 4; y = 5; z }",
    ...done("((4, 1, 5),)"),
  },
  { id: "TP8", source: "all{ x:any; (x + (2,)) = (1, 2) }", ...stuck },
  { id: "TP9", source: "all{ x:any; (x + (2,)) = (1, 2); x }", ...stuck },
  { id: "TP10", source: "all{ x:any; z := x + (2,); x = (1,); z }", ...done("((1, 2),)") },
  { id: "TP11", source: "all{ x := (1, 2); x + (3,) }", ...done("((1, 2, 3),)") },
  { id: "TP12", source: "all{ x := (1, 2); y := (3,); x + y }", ...done("((1, 2, 3),)") },
  { id: "TP13", source: "all{ ((1, 2) + (3,))[2] }", ...done("(3,)") },
  { id: "TP14", source: "all{ x:any; (1,) + (x,) = (1, 7); x }", ...done("(7,)") },
  { id: "TP15", source: "all{ (1 | 2,) + (3,) }", ...done("((1, 3), (2, 3))") },
  { id: "TP16", source: "all{ ((1, 2) | (3,)) + (4,) }", ...done("((1, 2, 4), (3, 4))") },
  { id: "TP17", source: "all{ ((1, 2), 3) + ((4,),) }", ...done("(((1, 2), 3, (4,)),)") },
  { id: "TP18", source: "all{ (3, 5) - (2, 3) }", ...stuck },
  { id: "TP19", source: "all{ (3, 5) * (2, 3) }", ...stuck },
  { id: "TP20", source: "all{ (3, 5) < (2, 3) }", ...stuck },
  { id: "TP21", source: "all{ f := ((a:any) => a); f + (1,) }", ...stuck },
  { id: "TP22", source: "all{ ((1,) + (2,)) = (1, 2) }", ...done("((1, 2),)") },
  { id: "TP23", source: "all{ ((1,) + (2,)) = (1, 3) }", ...done("()") },
  { id: "TP24", source: "all{ x:any; x = (1, 2); x + (3,) }", ...done("((1, 2, 3),)") },
  { id: "TP25", source: "all{ (1, 2) + 0 }", ...stuck },
  { id: "TP26", source: "all{ ((1, 2) + (3,)) + (4,) }", ...done("((1, 2, 3, 4),)") },
  { id: "TP27", source: "all{ for (x : (1, 2) + (3,)) { x } }", ...done("((1, 2, 3),)") },
  // Operand blocks (n5.cmp): an operator waits until its operands'
  // statements are done, as they stay in the primitive's argument there
  // (`intSub$[u0 = intMul$[<3, u1>]; <8, 3>]`); a name bound by `:=` first
  // (OB1, OBR2) does not wait, as the statements float out of an equation.
  { id: "OB1", source: "all{ y:any; x := (3 * y; 3); 2 = 8 - x }", ...done("()") },
  { id: "OB2", source: "all{ y:any; 8 - (y = 1; 3) }", ...done("(5,)") },
  { id: "OB3", source: "all{ y:any; 8 - (z := 3 * y; 3) }", ...stuck },
  { id: "OB4", source: "all{ y:any; 2 = 8 - (3 * y; 3); y = 1 }", ...done("()") },
  { id: "OB5", source: "all{ y:any; (8 - (3 * y; 3)) | 7 }", ...stuck },
  { id: "OB6", source: "all{ f := ((a:any) => a); y:any; 2 = f[(3 * y; 3)] }", ...done("()") },
  { id: "OB7", source: "all{ y:any; ((3 * y; 3), 4) }", ...stuck },
  { id: "OB8", source: "all{ y:any; 8 < (3 * y; 3) }", ...stuck },
  { id: "OB9", source: "all{ y:any; (3 * y; 9) > 8 }", ...stuck },
  { id: "OB10", source: "all{ y:any; xs := (5, 6); xs[(3 * y; 0)] }", ...stuck },
  { id: "OB11", source: "all{ y:any; 2 = 8 - ((3 * y; 3)) }", ...stuck },
  { id: "OB12", source: "all{ y:any; z := 8 - (3 * y; 3); y = 1; z }", ...done("(5,)") },
  { id: "OB13", source: "all{ y:any; 2 = (3 * y; 8) - 3 }", ...stuck },
  { id: "OB14", source: "all{ y:any; 2 = 8 - (3 * y; 3) }", ...stuck },
  { id: "OB15", source: "all{ 8 - (z := 1; 3) }", ...done("(5,)") },
  { id: "OB16", source: "all{ 8 - (1 | 2) }", ...done("(7, 6)") },
  { id: "OB17", source: "all{ y:any; 8 - (3 * y; 3 | 4) }", ...stuck },
  { id: "OB18", source: "all{ y:any; 8 - (3 * y; (1 | 2)); 7 }", ...stuck },
  { id: "OB19", source: "all{ y:any; x := 8 - (3 * y; 3); 1 }", ...stuck },
  { id: "OB20", source: "all{ y:any; (2 = 8 - (3 * y; 3)) | 7 }", ...stuck },
  { id: "OB21", source: "all{ y:any; 8 - (3 * y; fail) }", ...done("()") },
  { id: "OB22", source: "all{ y:any; 8 - (y; 3) }", ...done("(5,)") },
  { id: "OB23", source: "all{ y:any; z:any; 8 - (z = 3 * y; 3); y = 2; z }", ...done("(6,)") },
  { id: "OB24", source: "all{ y:any; 8 - (3 * y; 3) + 1; y = 1 }", ...done("(1,)") },
  { id: "OB25", source: "all{ y:any; z := (1, 2); (3 * y; z) + (3,) }", ...stuck },
  { id: "OB26", source: "all{ y:any; 1 + (3 * y; 1); y = 2 }", ...done("(2,)") },
  { id: "OB27", source: "all{ y:any; 1 + (y = 2; 1) }", ...done("(2,)") },
  { id: "OB28", source: "all{ y:any; 8 - (z:int; 3) }", ...stuck },
  { id: "OB29", source: "all{ y:any; 8 - (y = 1 | 2; 3) }", ...done("(5, 5)") },
  { id: "OBR1", source: "all{ f := ((a:any) => (3 * a; 3)); y:any; 2 = 8 - f[y] }", ...stuck },
  {
    id: "OBR2",
    source: "all{ f := ((a:any) => (3 * a; 3)); y:any; z := f[y]; 2 = 8 - z }",
    ...done("()"),
  },
  { id: "OBR4", source: "all{ y:any; 2 = 8 - (x := 3; 3 * y; x) }", ...stuck },
  { id: "OBR6", source: "all{ y:any; 2 = 8 - (3, (3 * y; 4))[0] }", ...stuck },
  { id: "OBR7", source: "all{ f := ((a:any) => 3); y:any; 2 = 8 - f[(3 * y; 1)] }", ...stuck },
  { id: "OBR8", source: "all{ y:any; 2 = 8 - ((3 * y; 3) | 4) }", ...stuck },
  { id: "OBR9", source: "all{ y:any; w:any; 8 - (y = w; 3) }", ...done("(5,)") },
  { id: "OBR10", source: "all{ y:any; w:any; 8 - (y = (1, w); 3) }", ...done("(5,)") },
  { id: "OBR11", source: "all{ y:any; 2 = 8 - (3 * (3 * y; 1)) }", ...stuck },
  { id: "OBR12", source: "all{ y:any; 2 = 8 - 3 * (3 * y; 1) }", ...stuck },
  { id: "OBR13", source: "all{ y:any; g := ((a:any) => a); g[8 - (3 * y; 3)] }", ...stuck },
  { id: "OBR14", source: "all{ y:any; (8 - (3 * y; 3), 1)[1] }", ...stuck },
  { id: "OBR15", source: "all{ y:any; 8 - (all{3 * y}; 3) }", ...stuck },
  { id: "OBR16", source: "all{ y:any; 8 - (if (y = 1) then { 3 } else { 4 }) }", ...stuck },
  { id: "OBR17", source: "all{ y:any; 8 - (z:int; z = 3; z) }", ...done("(5,)") },
  { id: "OBR18", source: "all{ y:any; 8 - (z := 3; z) }", ...done("(5,)") },
  { id: "OBR19", source: "all{ f := ((a:any) => a); 8 - f[3] }", ...done("(5,)") },
  { id: "OBR20", source: "all{ y:any; 8 - (y; 3); y = 1 }", ...done("(1,)") },
  { id: "OBR21", source: "all{ y:any; 8 - (3 + y; 3); y = 1 }", ...done("(1,)") },
  { id: "OBR22", source: "all{ y:any; 2 = 8 - (y + 0; 3) }", ...stuck },
  { id: "OBR23", source: "all{ y:any; (8 - (3 * y; 3)) = 2 }", ...stuck },
  { id: "OBR24", source: "all{ y:any; 8 - (y = 1; 3) - (3 * y; 1) }", ...done("(4,)") },
  // An operator waits with a fork around too: the check ahead of a fork
  // (failureAhead) counts its operand work as pending (review round 1).
  { id: "OFF1", source: "all{ y:any; c := (1 | 2); 7 = 8 - (3 * y; 3) }", ...stuck },
  { id: "OFF2", source: "all{ y:any; c := (1 | 2); 8 < (3 * y; 3) }", ...stuck },
  {
    id: "OFF3",
    source: "all{ y:any; z := (1, 2); c := (1 | 2); (1, 2) = (3 * y; z) + (3,) }",
    ...stuck,
  },
  {
    id: "OFF4",
    source: "all{ y:any; if ((1 | 2); 5 = 8 - (3 * y; 1)) then { 1 } else { 2 } }",
    ...stuck,
  },
  { id: "OFF6", source: "all{ y:any; all{ (1 | 2); 9 = 8 - (3 * y; 3) } }", ...stuck },
  { id: "OFF7", source: "all{ y:any; for (x := (1 | 2); 9 = 8 - (3 * y; 3)) { x } }", ...stuck },
  { id: "OFF8", source: "all{ y:any; 99 = 8 - ((3 * y | 1); 3) }", ...stuck },
  { id: "OFF9", source: "all{ y:any; 99 = 8 - ((y < 3 | 1); 3) }", ...stuck },
  { id: "OFF10", source: "all{ y:any; c := (1 | 2); 7 = 8 - (3 * y; 3); y = 1 }", ...done("()") },
  { id: "OFF11", source: "all{ c := (1 | 2); 7 = 8 - (c; 3) }", ...done("()") },
  { id: "OFF12", source: "all{ y:any; c := (1 | 2); 5 = 8 - (y = 1; 3) }", ...done("(5, 5)") },
  // `99 = …` observes whether the operator ran: it fails if so (review round 1).
  { id: "OWM4", source: "all{ y:any; 99 = (0 < (3 * y; 5)) }", ...stuck },
  { id: "OWM6", source: "all{ y:any; 99 = 8 - ((y, 1) = (y, 1); 3) }", ...done("()") },
  {
    id: "OWM7",
    source: "all{ y:any; z:any; w:any; 99 = 8 - ((y, 1) = (z, w); 3) }",
    ...done("()"),
  },
  { id: "OWM8", source: "all{ y:any; 99 = 8 - (z:any; z = (y, 1); 3) }", ...done("()") },
  { id: "OWM9", source: "all{ y:any; 99 = 8 - (z:any; z; 3) }", ...done("()") },
  { id: "OWM10", source: "all{ y:any; 99 = 8 - (z:any; (z, y); 3) }", ...done("()") },
  { id: "OWM11", source: "all{ y:any; 99 = 8 - (f := ((a:any) => 3 * y); 3) }", ...done("()") },
  { id: "OWM12", source: "all{ y:any; 99 = 8 - (y = y; 3) }", ...done("()") },
  { id: "OWM13", source: "all{ y:any; 99 = 8 - (all{y}; 3) }", ...done("()") },
  { id: "OWM14", source: "all{ y:any; 99 = 8 - (one{y}; 3) }", ...done("()") },
  { id: "OWM15", source: "all{ y:any; 99 = 8 - (for (x : (1, 2)) { y }; 3) }", ...done("()") },
  {
    id: "OWM16",
    source: "all{ y:any; 99 = 8 - (if (y) then { 1 } else { 2 }; 3) }",
    ...done("()"),
  },
  { id: "OWM17", source: "all{ y:any; 99 = 8 - (z := (y | 2); 3) }", ...done("()") },
  { id: "OWM18", source: "all{ y:any; 99 = 8 - (one{(3 * y; 1) | 2}; 3) }", ...stuck },
  { id: "OWM19", source: "all{ y:any; 99 = 8 - (one{1 | (3 * y; 2)}; 3) }", ...done("()") },
  {
    id: "OWM20",
    source: "all{ y:any; 99 = 8 - (if (1) then { (3 * y; 3) } else { 4 }) }",
    ...stuck,
  },
  { id: "OWM21", source: "all{ y:any; 99 = 8 - (check<succeeds>{y}; 3) }", ...done("()") },
  { id: "OWM22", source: "all{ y:any; 99 = 8 - ((3 * y | 1); 3) }", ...stuck },
  { id: "OWM23", source: "all{ y:any; 99 = 8 - (all{1 | 2}[0]; 3) }", ...done("()") },
  { id: "OWM24", source: "all{ y:any; 99 = 8 - ((y < 3 | 1); 3) }", ...stuck },
  { id: "OWM25", source: "all{ y:any; 99 = (3 * y; (1, 2)) + (y = 1; (3,)) }", ...done("()") },
  { id: "OWM27", source: "all{ y:any; 99 = 8 - (z := (1, y); z[0]) }", ...done("()") },
  { id: "OWM28", source: "all{ y:any; 99 = 8 - (z:any; z[0] = 1; 3) }", ...stuck },
  { id: "OWK9", source: "all{ y:any; 99 = 8 - one{3 | (3 * y; 4)} }", ...done("()") },
  { id: "OWK10", source: "all{ y:any; 99 = 8 - (one{3 * y}; 3) }", ...stuck },
  { id: "OWK11", source: "all{ y:any; 99 = 8 - (all{3 * y}; 3) }", ...stuck },
  { id: "OWK12", source: "all{ y:any; 99 = 8 - (for (x : (1, 2)) { 3 * y }; 3) }", ...stuck },
  { id: "OWK13", source: "all{ y:any; 99 = 8 - (if (3 * y) then { 1 } else { 2 }; 3) }", ...stuck },
  { id: "OWK14", source: "all{ y:any; 99 = 8 - (y[0]; 3) }", ...stuck },
  { id: "OWK15", source: "all{ y:any; 99 = 8 - (f := ((a:any) => 3 * a); f[y]; 3) }", ...stuck },
  { id: "OWK20", source: "all{ y:any; f := ((a:any) => (3 * y; a)); 99 = 8 - f[1] }", ...stuck },
  {
    id: "OWK21",
    source: "all{ y:any; f := ((a:any) => (3 * y; a)); z := f[1]; 99 = 8 - z }",
    ...done("()"),
  },
  { id: "OWK22", source: "all{ y:any; 99 = 8 - (g := ((a:any) => (3 * y; a)); g)[3] }", ...stuck },
  {
    id: "OWK23",
    source: "all{ y:any; f := (3 * y; ((a:any) => a)); 99 = 8 - f[3] }",
    ...done("()"),
  },
  { id: "OWK24", source: "all{ y:any; 99 = 8 - (3 * y; ((a:any) => a))[3] }", ...stuck },
  { id: "OWK25", source: "all{ y:any; 99 = 8 - ((3 * y; 1) = 1; 3) }", ...stuck },
  { id: "OWK26", source: "all{ y:any; z:any; z = (3 * y; 1); 99 = 8 - z }", ...done("()") },
  { id: "OWK27", source: "all{ y:any; 99 = 8 - (z:any; z = (3 * y; 1); z) }", ...stuck },
  { id: "OWK28", source: "all{ y:any; for (x : (1, 2)) { 99 = 8 - (3 * y; x) } }", ...stuck },
  { id: "OWK29", source: "all{ y:any; 99 = 8 - (for (x : (1, 2)) { 3 * y; x })[0] }", ...stuck },
  { id: "OWK31", source: "all{ y:any; 99 = 8 - (check<succeeds>{3 * y}; 3) }", ...stuck },
  { id: "OWK32", source: "all{ y:any; check<fails>{ 99 = 8 - (3 * y; 3) } }", ...stuck },
  { id: "OWK33", source: "all{ y:any; 99 = 8 - (int[y]; 3) }", ...stuck },
  { id: "OWK41", source: "all{ y:any; if (99 = 8 - (3 * y; 3)) then { 1 } else { 2 } }", ...stuck },
  { id: "OWK42", source: "all{ y:any; 99 = 8 - (if (y = 1) then { 3 } else { 3 }) }", ...stuck },
  // Operand work the check ahead does not run (a call, a search, a choice)
  // still holds the operator there (review round 2).
  {
    id: "OG1",
    source: "all{ y:any; g := ((a:any) => 3 * a); c := (1 | 2); 7 = 8 - (g[y]; 3) }",
    ...stuck,
  },
  { id: "OG2", source: "all{ y:any; c := (1 | 2); 7 = 8 - (all{3 * y}; 3) }", ...stuck },
  { id: "OG3", source: "all{ y:any; c := (1 | 2); 7 = 8 - (one{3 * y}; 3) }", ...stuck },
  {
    id: "OG4",
    source: "all{ y:any; c := (1 | 2); 7 = 8 - (if (3 * y) then { 1 } else { 2 }; 3) }",
    ...stuck,
  },
  {
    id: "OG5",
    source: "all{ y:any; c := (1 | 2); 7 = 8 - (for (x : (1, 2)) { 3 * y }; 3) }",
    ...stuck,
  },
  {
    id: "OG6",
    source: "all{ y:any; c := (1 | 2); 7 = 8 - (check<succeeds>{3 * y}; 3) }",
    ...stuck,
  },
  { id: "OG7", source: "all{ y:any; c := (1 | 2); 7 = 8 - ((3 * y | 1); 3) }", ...stuck },
  {
    id: "OG8",
    source: "all{ y:any; g := ((a:any) => 3 * a); c := (1 | 2); 8 < (g[y]; 3) }",
    ...stuck,
  },
  {
    id: "OG10",
    source:
      "all{ y:any; g := ((a:any) => 3 * a); if ((1 | 2); 5 = 8 - (g[y]; 1)) then { 1 } else { 2 } }",
    ...stuck,
  },
  {
    id: "OG11",
    source: "all{ y:any; g := ((a:any) => 3 * a); c := (1 | 2); 7 = 8 - (h := g; h[y]; 3) }",
    ...stuck,
  },
  {
    id: "OG12",
    source: "all{ g := ((a:any) => 3 * a); c := (1 | 2); 7 = 8 - (g[1]; 3) }",
    ...done("()"),
  },
];

describe("Essential Verse's measured results", () => {
  // A chain that turns reads as the reference reads it, except where its
  // parser takes `< … >` as a specifier: after `<` with no space, or before a
  // name (builtins, for, check, type and _ included), when a `>` follows the
  // choice, and unless a space follows an index before `<` (prec/zch*.cmp).
  it.each([
    ["1 < 2 > 0", "(1,)"],
    ["1 < (x) > 0", "(1,)"],
    ["1 < 1 + x > 0", "(1,)"],
    ["1 < -1 > 0", "()"],
    ["1 <= x > 0", "(1,)"],
    ["x <= y >= 0", "(2,)"],
    ["1 < 1> 0", "()"],
    ["1 < one{1} > 0", "()"],
    ["1 < 2 | x > 0", "(1, 1)"],
    ["5 > x < 9", "(5,)"],
    ["1 < x < 5 > 0", "(1,)"],
    ["1 < 2 > 0 < 3", "(1,)"],
    ["g[2] < x > 0", "()"],
    ["g[2] <x> 0", "()"],
    ["g[2] <y> 0", "(2,)"],
    ["1 < exists z { z = 1; z } > 0", "()"],
    ["1 < fail > 0", "()"],
  ])("reads the turning chain %s as the reference", (expression, answers) => {
    const result = new Machine(
      parse(`all{ x := 2; y := 3; g := ((a: int) => a); ${expression} }`),
    ).run(20000);
    expect(result.answers.map((answer) => answer.text)).toEqual([answers]);
  });

  it.each([
    "x < y > 0",
    "x < y >= 0",
    "1 < x > 0",
    "1 < g[2] > 0",
    "1 < x + 1 > 0",
    "1 < y | 4 > 0",
    "1 <1 > 0",
    "1 <(x) > 0",
    "1<1>0",
    "g[2]<x>0",
    "1 < 2 < x > 0",
    "5 > 1 < x > 0",
    "1 < int[1] > 0",
    "1 < check<decides>{1} > 0",
    "1 < for (i := 1) { i }[0] > 0",
    "1 < _ > 0",
    "1 < type{1}[1] > 0",
  ])("rejects %s, which the reference reads as a specifier", (expression) => {
    expect(() => parse(`all{ x := 2; y := 3; g := ((a: int) => a); ${expression} }`)).toThrow(
      "as a specifier",
    );
  });

  // A `:t` starts a declaration (the reference's `In := ':' (In | NotEq)`,
  // tried only where a `Def` starts) and is no operand: the reference gives a
  // parse error at the `:` of each (q2.cmp, q3.cmp), funl asks for brackets.
  // After `=` funl reads it, an approved departure (T1).
  it.each([
    "x | :int",
    ":int | :int",
    "x | :int | x",
    ":int | x | :int",
    "x = 1 | :int",
    "x = (1 | :int)",
    "y := 1 | :int; 1",
    "int[1 | :int]",
    "(x | :int)",
    "g[1] | :int",
    "1 + :int",
    "x * :int",
    "x < :int",
    "x > :int",
    "f := ((y: int) => 1 | :int); 1",
    "f := ((x | :int) => 7); f[1]",
    "f := ((1 | :int) => 7); f[1]",
  ])("rejects %s, where :t is an operand", (expression) => {
    expect(() => parse(`all{ x := 1; g := ((a: int) => a); ${expression} }`)).toThrow(
      "Put :t in parentheses here: (:t).",
    );
  });

  // Where the reference reads `:t`: a choice after it is its type, and in
  // brackets it is an operand (q5.cmp; xs = (1, 2), ys = (3,)). The last
  // rows parse in both, and both are stuck on them.
  it.each([
    ["all{ (:xs) | ys }", ["(1, 2, (3,))"]],
    ["all{ ys | (:xs) }", ["((3,), 1, 2)"]],
    ["all{ (:xs) | (:ys) }", ["(1, 2, 3)"]],
    ["all{ :xs | ys }", ["(1, 2, 3)"]],
    ["all{ (:xs | ys) }", ["(1, 2, 3)"]],
    ["all{ x: (1 | 2) = 2; x }", "stuck"],
    ["all{ x: int = :int; 1 }", "stuck"],
    ["all{ y := :int | 7; 1 }", "stuck"],
    ["all{ ::xs; 1 }", "stuck"],
    ["all{ x: :xs; x }", "stuck"],
  ] satisfies [string, string[] | "stuck"][])(
    "reads %s as the reference",
    (expression, expected) => {
      const result = new Machine(parse(`xs := (1, 2); ys := (3,); ${expression}`)).run(20000);
      if (expected === "stuck") expect(result.status).toBe("stuck");
      else expect(result.answers.map((answer) => answer.text)).toEqual(expected);
    },
  );

  // The approved departure is only `x = :t`, a whole statement after a plain
  // operand. The reference rejects every `=` row at the `:` (q8.cmp), and so
  // does funl here; it reads T1, `(x) = :int` and `x = :int | 3` (E1, E11).
  it.each([
    "x = 1 = :int; 1",
    ":int = 1 = :int; 1",
    "y := 1 = :int; 1",
    "f := ((a: int, 5 = :int) => a); 1",
    "if (x = :int) then { 1 } else { 2 }",
    "x | 1 = :int; 1",
    "x = :int = 1; 1",
    "(x = :int)",
    "x = :int, 1",
    "f := ((p: any) => p = :int); 1",
    "x = :int where 1 = 1; 1",
  ])("rejects %s, where :t is not the approved x = :t", (expression) => {
    expect(() => parse(`all{ x: any; ${expression} }`)).toThrow(
      "Put :t in parentheses here: (:t).",
    );
  });

  it.each(["x = :int | 3; 1", "(x) = :int; 1", "(x = :int; 1)", "{ x = :int }; 1"])(
    "reads %s, the approved x = :t",
    (expression) => {
      expect(new Machine(parse(`all{ x: any; ${expression} }`)).run(20000).status).toBe("stuck");
    },
  );

  // Forms the reference reads that funl once rejected (q7.cmp, measured):
  // `:t := e` and `x: t := e` (the ascription, DSTY), the infix colon
  // `e1 : u` after `x: t` or `:t` (`e1 := :u`), a bare `:t` parameter, and a
  // where after the parameter's brackets (`Fun := Def {'=>' Fun}`).
  it.each([
    ["A1", ":int := 3", ["3"]],
    ["A2", "y := :int := 3; 1", ["1"]],
    ["A3", ":int := (1, 2)", []],
    ["A4", "x: int := 3; x", ["3"]],
    ["A5", "x: int := (1, 2); x", []],
    ["A7", "(:int := 3) + 1", ["4"]],
    ["B1", "y: int : int; 1", "stuck"],
    ["B2", ":int : int; 1", "stuck"],
    ["B3", ":int:int; 1", "stuck"],
    ["B4", "y: int : int; y = 3; y", ["3"]],
    ["B5", "y: int : int : int; y = 3; y", ["3"]],
    ["B6", "y: int : int = 3; y", ["3"]],
    ["B9", "(:int : int)", "stuck"],
    ["B11", "y: int : (1 | 2); y", "stuck"],
    ["B12", "y: any : int; y = 4; y", ["4"]],
    ["C1", "f := (:int => 3); f[1]", ["3"]],
    ["C2", "f := (:int => 3); f[(1, 2)]", []],
    ["C3", "xs := (1, 2); f := (:xs => 3); f[1]", ["3"]],
    ["C6", "f := (::int => 3); f[1]", "stuck"],
    ["C7", "f := (:int where 1 = 1 => 3); f[1]", ["3"]],
    ["D1", "f := ((x: int) where x > 0 => x); f[3]", ["3"]],
    ["D2", "f := ((x: int) where x > 0 => x); f[0]", []],
    ["D3", "f := ((x: int) where y := 2 * x => y); f[3]", ["6"]],
    ["D4", "f := ((x: int, z: int) where x > z, z > 0 => x + z); f[3, 1]", ["4"]],
    ["D5", "f := ((x: int) where {x > 0} => x); f[3]", ["3"]],
    ["D6", "f := ((x: int) where x > 0 where x < 5 => x); f[3] | f[7]", ["3"]],
    ["D9", "x := 3; f := (x where x > 0 => 7); f[3]", ["7"]],
  ] satisfies [string, string, string[] | "stuck"][])(
    "%s: reads %s as the reference",
    (_id, source, expected) => {
      const result = new Machine(parse(source)).run(20000);
      if (expected === "stuck") expect(result.status).toBe("stuck");
      else {
        expect(result.status).toBe("complete");
        expect(result.answers.map((answer) => answer.text)).toEqual(expected);
      }
    },
  );

  // Any declaration followed by `=>` is a parameter (`Fun := Def {'=>'
  // Fun}`), and a where's conditions stop at the parameter's own arrow
  // (q15.cmp, q16.cmp, measured; review round 3 L3-L8).
  it.each([
    ["M2", "all{ f := (int => 7); f[int] }", ["(7,)"]],
    ["M3", "all{ f := x: int => x; 1 }", ["(1,)"]],
    ["M5", "all{ x := 1; g := (1 | x => x); g[1] }", ["(1, 1)"]],
    ["M6", "all{ x: any = (y: int) => y; 0 }", ["(0,)"]],
    ["M9", "all{ (1 where {2 = 2}, (y: int) => y)[0] }", ["(1,)"]],
    ["M10", "all{ f := (x: int => x); f[3] }", ["(3,)"]],
    ["M11", "all{ f := (_: int => 3); f[3] }", ["(3,)"]],
    ["M12", "all{ f := (:int = 3 => 7); f[3] }", ["(7,)"]],
    ["M13", "all{ f := (:int := 3 => 7); f[3] }", ["(7,)"]],
    ["M14", "all{ f := (1 => 3); f[1] }", ["(3,)"]],
    ["M15", "all{ f := ((x:int): int where x > 0 => x); f[3] }", "stuck"],
    ["M17", "all{ x := 1; f := (x = 1 => 2); f[1] }", ["(2,)"]],
    ["M18", "all{ f := ((x) | 1 => 2); x := 5; f[1] | f[5] | f[6] }", ["(2, 2)"]],
    ["M19", "all{ f := (int[1] => 2); f[1] }", ["(2,)"]],
    ["M20", "all{ f := (y: any = 3 => y); f[3] }", ["(3,)"]],
    ["M21", "all{ f := ((x:int) where (x > 0) => x); f[3] }", ["(3,)"]],
    ["M22", "all{ ok := 1; f := ((x:int) where ok => x); f[3] }", ["(3,)"]],
    ["M23", "all{ f := ((x:int) where x > 0, (x < 5) => x); f[3] }", ["(3,)"]],
    ["M24", "all{ x := 3; f := (x where (x > 0) => 7); f[3] }", ["(7,)"]],
    ["M25", "all{ x := 3; (x where x > 0, (y: int) => y)[3] }", "stuck"],
    ["M26", "all{ f := (:int => :int => 3); f[1][2] }", ["(3,)"]],
    ["M27", "all{ f := (x: int => y: int => x + y); f[1][2] }", ["(3,)"]],
    ["M28", "all{ f := ((x:int) => (y:int) where y > x => x + y); f[1][2] | f[3][2] }", ["(3,)"]],
    ["M29", "all{ g := (x: int => x)[4]; g }", ["(4,)"]],
    ["M30", "all{ f := (x: int where x > 1 => x); f[1] | f[2] }", ["(2,)"]],
    ["N1", "all{ f := ((x:int): int where x > 0 => x); f[3] }", "stuck"],
    ["N2", "all{ (x: int) : int; x = 3; x }", ["(3,)"]],
    ["N3", "all{ (x: int) := 3; x }", ["(3,)"]],
    ["N4", "all{ (:int) := 3 }", ["(3,)"]],
    ["N5", "all{ (:int) : int; 1 }", "stuck"],
    ["N7", "all{ (x: int) := (1, 2); x }", ["()"]],
  ] satisfies [string, string, string[] | "stuck"][])(
    "%s: reads %s as the reference",
    (_id, source, expected) => {
      const result = new Machine(parse(source)).run(20000);
      if (expected === "stuck") expect(result.status).toBe("stuck");
      else {
        expect(result.status).toBe("complete");
        expect(result.answers.map((answer) => answer.text)).toEqual(expected);
      }
    },
  );

  // Verse's definition form, `f(p)<fx>: t := e` (the rewriter's rewriteDef,
  // `lam p fx (e |> t)`), and the `=>` that has no range: `(x: int): int => x`
  // is the infix colon on the parameter, `x := (:int |> int)` (d2.cmp, d3.cmp,
  // measured with --assume-verified, as funl runs).
  it.each([
    ["DF1", "all{ f(x: int) := x + 1; f[3] }", ["(4,)"]],
    ["DF2", "all{ f(x: int): int := x + 1; f[3] }", ["(4,)"]],
    ["DF3", "all{ f(x: int)<decides> := x + 1; f[3] }", ["(4,)"]],
    ["DF4", "all{ f(x: int)<decides>: int := x > 2; f[3] | f[1] }", ["(3,)"]],
    ["DF5", "all{ f(x: int)(y: int) := x + y; f[3][4] }", ["(7,)"]],
    ["DF6", "all{ f(x: int)(y: int): int := x + y; f[3][4] }", ["(7,)"]],
    ["DF7", "all{ f(x: int)<decides>(y: int) := x + y; f[3][4] }", ["(7,)"]],
    ["DF8", "all{ f(x: int)(y: int)(z: int): int := x + y + z; f[1][2][3] }", ["(6,)"]],
    ["DF9", "all{ f(x: int, y: int) := x + y; f(3, 4) }", ["(7,)"]],
    ["DF10", "all{ f(x: int, y: int): int := x + y; f[(3, 4)] }", ["(7,)"]],
    ["DF11", "all{ f(): int := 5; f[()] }", ["(5,)"]],
    ["DF12", "all{ f(:int): int := 5; f[3] }", ["(5,)"]],
    ["DF13", "all{ f(3) := 4; f[3] | f[2] }", ["(4,)"]],
    [
      "DF14",
      "all{ f(n: int): int := if (n = 0) then { 0 } else { n + f(n - 1) }; f[3] }",
      ["(6,)"],
    ],
    ["DF15", "all{ f(x: int): int = x + 1; f[3] }", ["(4,)"]],
    ["DF16", "all{ f(x: int): int; f[3] }", "stuck"],
    ["DF17", "all{ f(x: int): int : int := x; f[3] }", ["(3,)"]],
    ["DF18", "all{ f(x: int): int := x where x > 0; f[3] }", ["(3,)"]],
    ["DF19", "all{ g := (f(x: int): int := x + 1; f); g[3] }", ["(4,)"]],
    ["DF20", "all{ f(x: int): int := g[x]; g(y: int): int := y * 2; f[3] }", ["(6,)"]],
    ["DF21", "all{ f(x: int) := x; y := 4; f[y] }", ["(4,)"]],
    ["DF23", "all{ f(x: any): int := x; f[(1, 2)] }", "stuck"],
    ["DF25", "all{ f(x: int) := ((y: int) => x + y); f[1][2] }", ["(3,)"]],
    ["DF28", "all{ f(x: int): int : int; f[3] }", "stuck"],
    ["DF29", "all{ f(x: int): int := 1 | 2; f[3] }", ["(1, 2)"]],
    ["DF30", "all{ f(x: int)<decides>: int := (x > 2) | 7; f[3] }", ["(3, 7)"]],
    ["DF31", "all{ f(x: int): int := (1, 2); f[3] }", "stuck"],
    ["DF32", "all{ f(x: int)(y: int)<decides>: int := x > y; f[3][1] | f[1][3] }", ["(3,)"]],
    // A ranged definition matched against a value (MFUN) is `e |> t` there.
    ["DF33", "all{ g(f(x: int): int := 3) := f[1]; g[(y: int) => 4] }", ["(3,)"]],
    ["DF34", "all{ h := (f(x: int): int := 3 => f[1]); h[(y: int) => 4] }", ["(3,)"]],
    ["DF35", "all{ f(g(:int): int = 3, z: int): int := g[z]; f[((y: int) => y), 4] }", ["(3,)"]],
    ["DF36", "all{ f(g(:int): int : int, z: int): int := g[z]; f[((y: int) => y), 4] }", "stuck"],
    [
      "DF37",
      "all{ f(x: int): int : nat := x; nat := (k: int) => { k >= 0; k }; f[0 - 3] }",
      ["()"],
    ],
    ["G1", "all{ f := ((x: int): int => x); f[3] }", "stuck"],
    ["G2", "all{ f := ((x: int): int => x + 1); f[3] }", "stuck"],
    ["G6", "all{ f := ((x: int) => (:int = x + 1)); f[3] }", ["(4,)"]],
    ["G8", "all{ f := ((x: int): int => x); f[(1, 2)] }", "stuck"],
    ["G9", "all{ f := ((x: any): int => x); f[(1, 2)] }", "stuck"],
    ["G13", "all{ f := ((x: int): int => 7); f[3] }", "stuck"],
    ["G14", "all{ f := ((x: int): int => 7); f[(1, 2)] }", "stuck"],
    ["G15", "all{ ((x: int): int => x)[3] }", "stuck"],
    ["X1", "all{ x := 3 => x; 5 }", ["(5,)"]],
  ] satisfies [string, string, string[] | "stuck"][])(
    "%s: reads %s as the reference",
    (_id, source, expected) => {
      const result = new Machine(parse(source)).run(20000);
      if (expected === "stuck") expect(result.status).toBe("stuck");
      else {
        expect(result.status).toBe("complete");
        expect(result.answers.map((answer) => answer.text)).toEqual(expected);
      }
    },
  );

  // Rejected, as the reference rejects them: `Bad LHS to :=` (DR1, DR8), a
  // type with effects after it and effects before a `=>` range
  // (NotImplemented: DR2, DR10, and a tuple parameter with a colon, G17),
  // and two counts or an unknown effect (SplitEffectError, SpecError).
  it.each([
    ["DR1", "all{ f[x: int] := x + 1; f[3] }"],
    ["DR2", "all{ f(x: int): int<decides> := x + 1; f[3] }"],
    ["DR3", "all{ f(x: int)<decides><succeeds> := x; f[3] }"],
    ["DR4", "all{ f(x: int)<maybe> := x; f[3] }"],
    ["DR8", "all{ g := 5; g[0](x: int) := x + 1; 3 }"],
    ["DR10", "all{ f := ((x: int)<decides>: int => x); f[3] }"],
    ["G17", "all{ f := ((x: int, y: int): int => 7); f[(1, 2)] }"],
  ])("%s: rejects %s", (_id, source) => {
    expect(() => parse(source)).toThrow(ParseError);
  });

  // Approved: a function starting a value where the reference makes the
  // whole declaration its parameter is rejected (r2.cmp R18-R20: Verse gives
  // a function there). funl reads `(1 where 2 = 2, (y: int) => y)` and
  // `x: any = (y: int) => y` as the reference does now (q15.cmp M6-M8).
  it.each(["all{ x := 1 where f := (y: int) => y; x }", "all{ var x := (y: int) => y; 1 }"])(
    "rejects the function in %s",
    (source) => {
      expect(() => parse(source)).toThrow("Put the function in parentheses");
    },
  );

  for (const entry of measured) {
    it(`${entry.id}: ${entry.source}`, () => {
      const result = new Machine(parse(entry.source)).run(entry.budget ?? 20000);
      expect(result.status).toBe(entry.status);
      if (entry.answers !== undefined) {
        expect(result.answers.map((answer) => answer.text)).toEqual(entry.answers);
      }
    });
  }

  it("Q10b departs by the check ahead of a fork, which Verse does not have", () => {
    // Verse: TIMEOUT. Its leftmost choice gives a = 0, then tries every b,
    // and never comes back to a. funl's check ahead of a fork (failureAhead)
    // sees (1, 0) = (0, b) fail for every b and cuts that branch at once.
    const result = new Machine(
      parse(`${nats}one{ a := nats[0]; b := nats[0]; (1, 0) = (a, b) }`),
    ).run(20000);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(["(1, 0)"]);
  });

  // The check ahead is an approved departure in both directions. Verse:
  // TIMEOUT on both (20000 steps, `nats(n:int):int := (n | nats[n+1])`).
  it.each([
    // An answer: the branch b = 1 is cut at nats' first fork.
    ["one{ b := (1 | 2); a := nats[0]; (a, b) = (3, 2) }", ["(3, 2)"]],
    // A search that ends with fewer results: a = 5 fails ahead of every fork.
    ["all{ a := (1 | 2); b := nats[0]; a = 5; b }", ["()"]],
  ])("departs by the check ahead of a fork: %s", (program, expected) => {
    for (const definition of [nats, "nats := (n: int)<iterates> => (n | nats[n + 1]); "]) {
      const result = new Machine(parse(`${definition}${program}`)).run(20000);
      expect(result.status).toBe("complete");
      expect(result.answers.map((answer) => answer.text)).toEqual(expected);
    }
  });

  it("leaves a var's later read alone in the check ahead, as the run without the fork (review round 8)", () => {
    // No Verse spelling for references: the reference is funl's own run of the
    // same program without the unrelated choice, which is stuck.
    const pairs: readonly (readonly [string, string])[] = [
      [
        "x: any; all{ var r := x; i := (0 | 1); v := r; v = 1; v = 2 }; 5",
        "x: any; all{ var r := x; v := r; v = 1; v = 2 }; 5",
      ],
      [
        "x: any; if (var r := x; i := (0 | 1); v := r; v = 1; v = 2) then { 1 } else { 2 }",
        "x: any; if (var r := x; v := r; v = 1; v = 2) then { 1 } else { 2 }",
      ],
    ];
    for (const [withFork, without] of pairs) {
      const status = (source: string) => new Machine(parse(source)).run(20000).status;
      expect([status(withFork), status(without)]).toEqual(["stuck", "stuck"]);
    }
  });

  it("departs by comparing two functions only when they are the same one (R4)", () => {
    // Verse: 1. Its EqVal compares two function terms by what they say, so
    // two identity functions written apart are equal; funl compares a
    // function only with itself (or a copy a search hands back).
    const result = new Machine(parse("f := (y: any) => y; g := (y: any) => y; f = g; 1")).run(
      20000,
    );
    expect(result.status).toBe("stuck");
  });

  it("departs by funl's own resource limit: searches nest at most 200 deep", () => {
    // Verse: TIMEOUT on `loop(x:any) := loop(x); loop(0)` and on loop[0].
    // Each f(x) nests a check, and funl's nesting limit is an error.
    expect(new Machine(parse("loop := (x: any) => loop(x); loop(0)")).run(20000).status).toBe(
      "error",
    );
    expect(new Machine(parse("loop := (x: any) => loop[x]; loop[0]")).run(2000).status).toBe(
      "limited",
    );
  });
});

describe("Essential Verse's verify on broken checks", () => {
  // Measured with the rewriter's verify (V1 to V6): it rejects a function
  // whose body may leave a check stuck on its count, and accepts one whose
  // body fails beside it. funl's verdict for the first is "stuck".
  it.each([
    ["V1", "f := (x: int)<decides> => (check<succeeds>{ fail } | x)", "stuck"],
    ["V2", "f := (x: int)<decides> => { check<succeeds>{ fail }; fail }", "proved"],
    ["V3", "g := (n: int)<decides> => { n > 0; n }; f := (x: int)<succeeds> => g(x)", "stuck"],
    ["V4", "f := (x: int)<decides> => { check<succeeds>{ fail }; 1 }", "stuck"],
    ["V5", "f := (x: int)<succeeds> => { y := (x | 0); check<succeeds>{ y > 0 } }", "stuck"],
    ["V6", "f := (x: int)<succeeds> => 1", "proved"],
  ])("%s: %s", (_, source, verdict) => {
    expect(verify(parse(`${source}; 0`)).functions.at(-1)?.verdict).toBe(verdict);
  });
});

describe("Essential Verse's verify on ascriptions (Skolemise)", () => {
  // Measured with the rewriter's verify (vd.cmp, vd2.cmp, and the rows of
  // docs/verify-machine.md, "Skolemise"): an assertion `e |> t` a verify
  // reaches is skolemised, e dropped. A callee's range ascription is,
  // wherever its body's value comes from it (TOfTypeXR): a declared range,
  // the end of a block, each branch of an if, a name bound as the whole
  // body, `:t` alone. The caller's `g(y) > y` is then not proved. The
  // function's own verify checks a range ascription (TOfTypeVR) and
  // skolemises a statement `z: t := e` after its check (TOfTypeVD); a
  // callee's statement is run (TOfTypeXD).
  it.each([
    ["VD1", "g(x: int): int := x + 1; f := (y: int)<succeeds> => g(y) > y", "violated"],
    ["VD2", "g := ((x: int) => (:int = x + 1)); f := (y: int)<succeeds> => g(y) > y", "violated"],
    ["VD3", "g(x: int)<decides>: int := x > 0; f := (y: int)<decides> => g[y]", "proved"],
    ["VD4", "g(x: int)<succeeds>: int := x > 0", "violated"],
    ["VD5", "g(n: int)<succeeds>: int := if (n < 1) then { 0 } else { n + g(n - 1) }", "proved"],
    ["VD6", "g := ((x: int) => (:int = (x > 0))); f := (y: int)<succeeds> => g(y)", "proved"],
    [
      "S1",
      "g := ((x: int) => (z := x + 1; :int = z)); f := (y: int)<succeeds> => g(y) > y",
      "violated",
    ],
    [
      "S2",
      "g := ((x: int) => if (x > 0) then { :int = x + 1 } else { :int = 1 }); f := (y: int)<succeeds> => g(y) > 0",
      "violated",
    ],
    ["S3", "g := ((x: int) => (z: int := x + 1)); f := (y: int)<succeeds> => g(y) > y", "violated"],
    ["S4", "g := ((x: int) => :int); f := (y: int)<succeeds> => g(y) > y", "violated"],
    [
      "S7",
      "g := ((x: int) => (:int = x + 1) | 5); f := (y: int)<succeeds> => g[y] > y",
      "violated",
    ],
    [
      "R3-2",
      "g := ((x: int) => (:int = (z := x + 1; z))); f(y: int)<succeeds> := g(y) > y",
      "violated",
    ],
    [
      "Q1",
      "g := ((x: int) => (:int = x + 1) where x > 0); f(y: int)<succeeds> := g[y] > y",
      "violated",
    ],
    ["P12", "g := ((x: int) => (:int, :int)); f(y: int)<succeeds> := g(y)(0) < y", "violated"],
    [
      "P14",
      "g := ((x: int) => (z := x - 1; :int = z)); f(y: int)<succeeds> := g(y) < y",
      "violated",
    ],
    // The ascription's value is dropped, its failure with it: g is
    // flagged on its own, its caller is not.
    ["P16", "g := ((x: int) => (:int = (x > 0; x))); f(y: int)<succeeds> := g(y)", "proved"],
    // A statement of the callee runs (TOfTypeXD).
    ["P5", "g(x: int) := (z: int := x - 1; z); f(y: int)<succeeds> := g(y) < y", "proved"],
    // The function's own statement is skolemised (TOfTypeVD) ...
    ["P1", "f(x: int)<succeeds> := (z: int := x - 1; z < x)", "violated"],
    ["P2", "f(x: int)<succeeds> := (z := x - 1; z < x)", "proved"],
    // ... and its own range ascription checked (TOfTypeVR).
    ["P3", "f(x: int)<succeeds> := (:int = (x < x - 1))", "violated"],
    // A function made in the body is the body's code: its range is checked.
    ["P6", "f(y: int)<succeeds> := (g := ((x: int) => (:int = x - 1)); g(y) < y)", "proved"],
    ["P10", "g := ((n: int) => (:int = (if (n < 1) then { 0 } else { n + g(n - 1) })))", "proved"],
  ])("%s: %s", (_, source, verdict) => {
    const verified = verify(parse(`${source}; 0`)).functions;
    // The first function written is the one the row is about where a function is made in it.
    const row = source.startsWith("f(") ? verified[0] : verified.at(-1);
    expect(row?.verdict).toBe(verdict);
  });

  // Matched since departure (d) was decided: a function made inside the
  // verification by a callee's code, and a contract's wrapper made there,
  // runs, and its ascription's value is then forgotten. The rewriter, which
  // verifies such a function where it is made and skolemises, rejects each
  // f too (measured: R3-1 both spellings, P7, P8).
  it.each([
    ["R3-1", "g(x: int)(w: int): int := x + w; f := (y: int)<succeeds> => g(y)(1) > y"],
    [
      "R3-1b",
      "g := ((x: int) => (w: int) => (:int = x + w)); f := (y: int)<succeeds> => g(y)(1) > y",
    ],
    ["P7", "mk(n: int) := ((x: int) => (:int = x - n)); f(y: int)<succeeds> := mk(1)(y) < y"],
    [
      "P8",
      "gg(x: int) := x - 1; h := (k: type{(:int)<succeeds> => :int}, x: int) => k(x); m(y: int)<succeeds> := h(gg, y) < y",
    ],
  ])("%s: %s", (_, source) => {
    expect(verify(parse(`${source}; 0`)).functions.at(-1)?.verdict).toBe("violated");
  });

  // A curried definition with no range has nothing to forget: proved, as the rewriter.
  it("P7c: g(x: int)(w: int) := w - x; f(y: int)<succeeds> := g(1)(y) < y", () => {
    const source = "g(x: int)(w: int) := w - x; f(y: int)<succeeds> := g(1)(y) < y; 0";
    expect(verify(parse(source)).functions.at(-1)?.verdict).toBe("proved");
  });

  // Not matched (A1): the rewriter skolemises a statement's value that
  // holds an unknown, and accepts f, whose calls give two results.
  it("departs on a statement's value with an unknown (A1)", () => {
    const source = "f(x: int)<decides> := (z: any := _; z = (1 | 2)); 0";
    expect(verify(parse(source)).functions[0]?.verdict).toBe("violated");
  });

  it("departs on the function's own `:t` (S4's g)", () => {
    expect(verify(parse("g := ((x: int) => :int); 0")).functions[0]?.verdict).toBe("stuck");
  });
});

describe("Essential Verse's verify on tuple + and operand blocks", () => {
  // Measured with the rewriter's verify: + on two tuples appends them even
  // where their items are skolems (find_step runs before verify's rules), and
  // a skolem with a tuple is stuck, as its precondition asks for integers
  // (unless a fact equates the skolem with a tuple: see docs/feature-map.md).
  // An operator also waits there for its operand block's statements.
  it.each([
    ["TV1", "f := (a: int, b: int) => (a, b) + (1,)", "proved"],
    ["TV2", "f := (a: any) => a + (1,)", "stuck"],
    ["TV3", "f := (a: int) => a + (1,)", "stuck"],
    ["TV4", "f := (a: any, b: any) => (a, b) + ()", "proved"],
    ["TV5", "f := (a: int) => (a,) + (a + 1,)", "proved"],
    ["TV6", "f := (a: int) => ((a,) + (1,))[0] + 1", "proved"],
    ["TV9", "f := (a: any) => (a + (1,); 1)", "stuck"],
    ["OV1", "f := (a: int) => 8 - (3 * a; 3)", "proved"],
    ["OV2", "f := (a: any) => 8 - (3 * a; 3)", "stuck"],
    ["OV4", "y: any; f := (a: int) => 8 - (3 * y; a)", "stuck"],
  ])("%s: %s", (_, source, verdict) => {
    expect(verify(parse(`${source}; 0`)).functions.at(-1)?.verdict).toBe(verdict);
  });
});
