import { describe, expect, it } from "vite-plus/test";
import { infer } from "./infer.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { declaredNames, grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";
import { verify } from "./verify.ts";

/*
 * The verdict table (docs/verify.md, "Three-way comparison"): small
 * functions with the verdict verify should reach, the verdict the analysis
 * reaches, and what it needs to close the gap. Rows named like T16 are translations of the
 * authors' tests (tests/verify.versetest in augustss/verse-semantics); the
 * others are ours, for the facts their table does not test.
 *
 * Every row is checked twice:
 * - against the Machine, so the expected verdict is a fact about runs and not
 *   an opinion: a "pass" row keeps its effect on every listed argument, a
 *   "fail" row breaks it on at least one, and a "stuck" row gets stuck on one;
 * - against the analysis (src/infer.ts, the `analysis` column), so a change in
 *   its verdict shows up here. A row that should fail must fail there: a
 *   miss is a soundness bug. The analysis feeds no verdict; it is a
 *   standalone tool, compared here.
 *
 * And a third time against verify's machine mode, the only source of
 * verdicts: its verdict is recorded beside the analysis's, and the rows
 * where the two differ are listed at the end. Two oracles hold it to
 * runs. Each finished world is replayed on the Machine on several witnesses,
 * and the worlds that cannot be (their path takes a call by its
 * declaration, so no argument determines it) are listed. And each function
 * reported proved, in a program whose declarations it relies on are proved
 * too, is run over a grid of arguments, where every finished run must keep
 * the effect.
 */

type Effect = "succeeds" | "decides" | "fails";

/**
 * pass: every call keeps the effect. fail: some call breaks it.
 * stuck: some call gets stuck. The authors reject such a function, and
 * so does funl's verify, with its own verdict, stuck.
 */
type Verdict = "pass" | "fail" | "stuck";

/**
 * What verify needs to reach the expected verdict:
 * none: it does already.
 * facts: facts from comparisons and equations on a path.
 * join: as facts, kept where two paths meet.
 * domain: facts a parameter's type establishes, in the body and at calls.
 * range: a declared range on a callee, so facts cross the call.
 * beyond: more than the analysis models (other arithmetic, a case split across
 *   alternatives, facts about unbound or mutable values); staying
 *   conservative is allowed.
 * stuck: a decision on how stuck runs are reported.
 */
type Needs = "none" | "facts" | "join" | "domain" | "range" | "beyond" | "stuck";

interface Row {
  readonly id: string;
  /** Definitions, ending with the function `f` under test. */
  readonly source: string;
  readonly effect: Effect;
  readonly expected: Verdict;
  /** The analysis's verdict (src/infer.ts), which no product view shows. */
  readonly analysis: "pass" | "fail";
  /**
   * Verify's machine mode on the row (docs/verify.md, src/verify.ts):
   * the worst verdict over the program's functions. stuck is its own
   * verdict there. inconclusive is the mode giving up, as it does on a
   * reference or a recursive call with no declared range.
   */
  readonly machine: "pass" | "fail" | "stuck" | "inconclusive";
  readonly needs: Needs;
  /**
   * The authors' verifier on the original test, or on this row written in
   * Verse, as run at d0eabab. It accepts HO13 and HO15, which its own test
   * file expects to fail, and rejects offsets like `x + 1 > x`. "n/a" for
   * rows with references, which the rewriter does not have. "timeout": it
   * does not end on the row as written. The rows where it differs from
   * verify, and what each needed on the Verse side (a recursive row passes or
   * fails there only with a range added), are in docs/verify.md,
   * "Three-way comparison".
   */
  readonly authors: "pass" | "fail" | "timeout" | "n/a";
  /** Arguments to run `f` on; integers from -3 to 7 by default. */
  readonly args?: readonly string[];
  /** A use of `f` analyzed with the definitions, for contracts met at a call. */
  readonly use?: string;
  /** For a row the analysis rejects: part of the diagnostic that rejects it. */
  readonly because?: string;
}

/**
 * Types the rows share. `nat` asks for an integer before it compares, as
 * the authors' prelude does (`nat(x:any) := { isInt$[x]; x >= 0; x }`,
 * which their column was measured with): a type that compares without
 * asking is stuck on a tuple, and a run stuck in a parameter's type is the
 * function's (rows nat-loose and nat-declared).
 */
const prelude = "nat(n: int)<decides> := { n >= 0; n }; three(n: any)<decides> := { n = 3; n }; ";
const pairs = ["(1, 2)", "(0, 0)", "(-1, 5)"];

const rows: readonly Row[] = [
  // ---- the authors' tests
  {
    id: "T3",
    source: "f(x: int)<succeeds> := x + 1",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    // Adding a tuple gets stuck in funl; verify reports it already.
    id: "T4",
    source: "f(x: int)<succeeds> := x + ()",
    effect: "succeeds",
    expected: "stuck",
    analysis: "fail",
    machine: "stuck",
    because: "this function fails",
    needs: "none",
    authors: "fail",
  },
  {
    id: "T15",
    source: "f(x: int, y: int)<decides> := x > 0",
    effect: "decides",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: pairs,
  },
  {
    id: "T16",
    source: "f(x: int, y: int)<succeeds> := if (x > 0) then { 1 } else { 2 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: pairs,
  },
  {
    id: "T39",
    source: "f(x: int)<succeeds> := if (0 <= x) then { 1 } else { 2 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    id: "T43",
    source: "f(x: int)<succeeds> := { exists y { if (x > 1) then { y = 1 } else { y = 2 }; y } }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    id: "T44",
    source: "f(x: int)<succeeds> := { exists y { if (y > 1) then { y = 1 } else { y = 2 }; y } }",
    effect: "succeeds",
    expected: "stuck",
    analysis: "pass",
    machine: "stuck",
    needs: "stuck",
    authors: "fail",
  },
  {
    id: "T49",
    source: "f(x: int)<succeeds> := { x = 3 }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may fail",
    needs: "none",
    authors: "fail",
  },
  {
    // `where x=3` in the original; a user type says the same.
    id: "T50",
    source: "f(x: three)<succeeds> := { x = 3 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: ["3"],
  },
  {
    id: "Rec1",
    source: "f(n: int)<succeeds> := if (n < 1) then { 0 } else { n + f(n - 1) }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "inconclusive",
    needs: "none",
    authors: "pass",
  },
  {
    id: "Rec2",
    source: "f(n: any)<succeeds> := if (0 < n) then { n + f(n - 1) } else { 0 }",
    effect: "succeeds",
    expected: "stuck",
    analysis: "pass",
    machine: "stuck",
    needs: "stuck",
    authors: "fail",
    args: ["0", "2", "(1, 2)"],
  },
  {
    id: "Rec3",
    source: "f(n: int)<succeeds> := if (0 < n) then { n + f(n - 1) } else { n }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "inconclusive",
    needs: "none",
    authors: "pass",
  },
  {
    id: "Dec11",
    source: "g(x: int)<decides> := 2; f(y: int)<succeeds> := g[y]",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    // A tuple where the original passes a character.
    id: "FO20-suc",
    source: "g(x: int)<succeeds> := x; f(u: any)<succeeds> := g[(1, 2)]",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function fails",
    needs: "none",
    authors: "fail",
    args: ["0"],
  },
  {
    id: "FO20-dec",
    source: "g(x: int)<succeeds> := x; f(u: any)<decides> := g[(1, 2)]",
    effect: "decides",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: ["0"],
  },
  {
    // The domain is a type that keeps only 666. `708 - z` is not a term the
    // solver knows: this needs the rule that a value the facts fix to a
    // constant is that constant, so the subtraction can be computed.
    id: "Dec8a",
    source: "g(x: int)<decides> := { x = 666; x }; f(z: g)<succeeds> := { 708 - z = 42 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: ["666"],
  },
  {
    id: "Fin2b",
    source: "f(y: three)<succeeds> := if (y = 3) then { 1 } else { fail }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: ["3"],
  },
  {
    id: "HO1",
    source: "f(g: type{(:int)<succeeds> => :int})<succeeds> := g(3)",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: ["((n: any) => n)", "((n: any) => n + 1)"],
  },
  {
    id: "HO2",
    source: "f(g: type{(:int)<succeeds> => :int})<succeeds> := g(())",
    effect: "succeeds",
    expected: "stuck",
    analysis: "fail",
    // Stuck only with a run that shows it, and none is run of a function type.
    machine: "inconclusive",
    because: "this function fails",
    needs: "none",
    authors: "fail",
    args: ["((n: any) => n)"],
  },
  {
    // Not the original, which passes gg to an unknown function whose
    // parameter demands an int -> int function, and which the rewriter
    // accepts against its own expectation. Here gg meets f's parameter type
    // where f is used, and f may call it on a negative int.
    id: "HO13-arg",
    source:
      "gg(x: nat)<succeeds> := 1; f(h: type{(:int)<succeeds> => :int}, x: int)<succeeds> := h(x)",
    effect: "succeeds",
    expected: "stuck",
    analysis: "fail",
    machine: "fail",
    because: "a function of this type may fail",
    needs: "none",
    authors: "fail",
    args: ["(gg, 3)", "(gg, -1)"],
    use: "f[gg, 3]",
  },
  {
    id: "HO14-arg",
    source:
      "gg(x: any)<succeeds> := 1; f(h: type{(:int)<succeeds> => :int}, x: int)<succeeds> := h(x)",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: ["(gg, 3)", "(gg, -1)"],
    use: "f[gg, 3]",
  },
  {
    // Like HO13-arg: gg does not return an int.
    id: "HO15-arg",
    source:
      "gg(x: int)<succeeds> := (); f(h: type{(:int)<succeeds> => :int}, x: int)<succeeds> := h(x)",
    effect: "succeeds",
    expected: "stuck",
    analysis: "fail",
    machine: "fail",
    because: "a function of this type",
    needs: "none",
    authors: "fail",
    args: ["(gg, 3)"],
    use: "f[gg, 3]",
  },
  // ---- ours: facts on a path
  {
    id: "implied",
    source: "f(x: int)<succeeds> := if (x > 5) then { x > 3; x } else { 0 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    id: "not-implied",
    source: "f(x: int)<succeeds> := if (x > 5) then { x > 6; x } else { 0 }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may fail",
    needs: "none",
    authors: "fail",
  },
  {
    id: "else",
    source: "f(x: int)<succeeds> := if (x > 5) then { 0 } else { 5 >= x; x }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    // The rewriter rejects this and `nat` below, though it accepts
    // `x - 1 < x`: its `+` edges do not take effect, an implementation gap
    // rather than a design verdict.
    id: "offset",
    source: "f(x: int)<succeeds> := { x + 1 > x; x }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "fail",
  },
  {
    id: "equal",
    source: "f(x: int)<succeeds> := if (x = 3) then { x > 2; x } else { 0 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    id: "join",
    source: "f(x: int)<succeeds> := { y := if (x > 0) then { x } else { 1 }; y > 0; y }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  // ---- ours: facts from domains, in the body and at calls
  {
    id: "nat",
    source: "f(x: nat)<succeeds> := { x + 1 > 0; x }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "fail",
    args: ["0", "1", "5"],
  },
  {
    id: "nat-not",
    source: "f(x: nat)<succeeds> := { x > 0; x }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may fail",
    needs: "none",
    authors: "fail",
    args: ["0", "1", "5"],
  },
  {
    id: "call",
    source:
      "half(n: nat)<succeeds> := n; f(x: int)<succeeds> := if (x >= 0) then { half(x) } else { 0 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    id: "call-not",
    source: "half(n: nat)<succeeds> := n; f(x: int)<succeeds> := half(x)",
    effect: "succeeds",
    expected: "stuck",
    analysis: "fail",
    machine: "stuck",
    because: "may get stuck",
    needs: "none",
    authors: "fail",
  },
  {
    id: "down",
    source: "f(n: nat)<succeeds> := if (n < 1) then { 0 } else { f(n - 1) }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "inconclusive",
    needs: "none",
    authors: "pass",
    args: ["0", "1", "4"],
  },
  {
    // The shape of the README's fact. n ≥ 0 and n ≠ 0 give n ≥ 1 by
    // sharpening a bound with a disequality, which the rewriter's solver
    // does not do: here funl goes beyond the authors.
    id: "down-equal",
    source: "f(n: nat)<succeeds> := if (n = 0) then { 0 } else { f(n - 1) }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "inconclusive",
    needs: "none",
    authors: "fail",
    args: ["0", "1", "4"],
  },
  {
    id: "down-not",
    source: "f(n: nat)<succeeds> := if (n < 0) then { 0 } else { f(n - 1) }",
    effect: "succeeds",
    expected: "stuck",
    analysis: "fail",
    machine: "inconclusive",
    because: "this function fails",
    needs: "none",
    authors: "fail",
    args: ["0", "1"],
  },
  // ---- ours: a parameter's type that gets stuck. The type is run where
  // the call is, like a callee with no declaration: on a tuple the call is
  // stuck in `loose`, and f answers for it. The authors: measured as
  // `f(x:any where x >= 0)<closed>` (fail; `x:int where …` passes), and as a
  // named `<closed><decides>` type (fail, and the type is rejected too).
  {
    id: "nat-loose",
    source: "loose(n: any)<decides> := { n >= 0; n }; f(x: loose)<succeeds> := { x >= 0; x }",
    effect: "succeeds",
    expected: "stuck",
    analysis: "pass",
    machine: "stuck",
    needs: "stuck",
    authors: "fail",
    args: ["0", "1", "5", "(1, 2)"],
  },
  {
    // A type that declares its effect and range is taken by its declaration
    // and verified on its own, and f is proved relative to it. Its body
    // asks for an integer first: without int[n], a tuple reaches the range
    // while `>=` waits, which breaks the range's check (it is stuck), and both
    // verifiers reject strict (the authors measured on
    // `strict(n:any)<closed><decides>:nat := { n >= 0; n }`).
    id: "nat-declared",
    source:
      "strict(n: any)<decides>: nat := { int[n]; n >= 0; n }; f(x: strict)<succeeds> := { x >= 0; x }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: ["0", "1", "5"],
  },
  // ---- ours: more facts
  {
    id: "nat-ge",
    source: "f(x: nat)<succeeds> := { x >= 0; x }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: ["0", "1", "5"],
  },
  {
    id: "minus",
    source: "f(x: int)<succeeds> := { x - 1 < x; x }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    id: "sequence",
    source: "f(x: int)<decides> := { x > 5; check<succeeds>{ x > 3 }; x }",
    effect: "decides",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    id: "two-vars",
    source: "f(x: int, y: int)<succeeds> := if (x < y) then { y > x; 0 } else { 0 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
    args: ["(1, 2)", "(2, 1)", "(0, 0)"],
  },
  {
    id: "alias",
    source: "f(x: int)<succeeds> := exists y { y = x; if (y > 5) then { x > 3; x } else { 0 } }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    id: "disequal",
    source:
      "f(x: int)<succeeds> := if (x = 3) then { 0 } else { if (x = 3) then { fail } else { 0 } }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    id: "tuple",
    source: "f(x: int)<succeeds> := { t := (x, 7); if (x > 0) then { t[0] > 0; 0 } else { 0 } }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  {
    id: "down-gt",
    source: "f(n: nat)<succeeds> := if (n > 0) then { f(n - 1) } else { 0 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "inconclusive",
    needs: "none",
    authors: "pass",
    args: ["0", "1", "4"],
  },
  {
    id: "choice-in",
    source: "f(x: int)<succeeds> := if (x > 5) then { one{ (x > 9; 1) | (x > 3; 2) } } else { 0 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "pass",
    machine: "pass",
    needs: "none",
    authors: "pass",
  },
  // ---- ours: traps, where a careless analysis would accept a
  // function that breaks its effect
  {
    // The else of a compound condition is not the negation of each part.
    id: "compound-else",
    source: "f(x: int)<succeeds> := if (x > 5; x < 10) then { 0 } else { x <= 5; x }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may fail",
    needs: "none",
    authors: "fail",
    args: ["3", "7", "12"],
  },
  {
    // Facts inside all{} do not hold after it.
    id: "all-escape",
    source: "f(x: int)<succeeds> := { all{ x > 5 }; x > 3; x }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may fail",
    needs: "none",
    authors: "fail",
  },
  {
    // A fact about a cell's value does not survive a write to it.
    id: "ref-write",
    source:
      "f(x: int)<succeeds> := { var c := x; if (c > 5) then { set c = 0; c > 3; 0 } else { 0 } }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "inconclusive",
    because: "this function may fail",
    needs: "none",
    authors: "n/a",
  },
  {
    // A comparison on an unbound variable waits, and records nothing.
    id: "unbound-bad",
    source: "f(x: int)<succeeds> := exists y { if (x > 5) then { y > 9; y = x; 0 } else { 0 } }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may fail",
    needs: "none",
    authors: "fail",
  },
  {
    // The else of an equation knows only that the sides differ.
    id: "else-equal",
    source: "f(x: int)<succeeds> := if (x = 3) then { 0 } else { x = 3; 0 }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may fail",
    needs: "none",
    authors: "fail",
  },
  {
    // A value joined from two paths is each path's own value there.
    id: "join-identity",
    source: "f(x: int)<succeeds> := { y := if (x > 0) then { x } else { x + 5 }; y = x; 0 }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may fail",
    needs: "none",
    authors: "fail",
  },
  {
    // A declared effect verify has not proved is not a summary: bad may fail.
    id: "unproved",
    source: "bad(a: int)<succeeds> := { a > 2; a }; f(x: int)<succeeds> := { bad[x]; 0 }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may fail",
    needs: "none",
    authors: "fail",
  },
  {
    // Alternatives are not exclusive: both may succeed.
    id: "not-exclusive",
    source: "f(x: int)<decides> := { (x > 5; 1) | (x > 3; 2) }",
    effect: "decides",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "may give several results",
    needs: "none",
    authors: "fail",
  },
  // ---- ours: beyond what the analysis models
  {
    // Counting across alternatives needs a case split, which the authors'
    // forking does and joining facts does not: a known cost of design A.
    id: "one-cover",
    source: "f(x: int)<succeeds> := one{ (x > 5; 1) | (x <= 5; 2) }",
    effect: "succeeds",
    expected: "pass",
    analysis: "fail",
    machine: "pass",
    because: "this function may fail",
    needs: "beyond",
    authors: "pass",
  },
  {
    id: "exclusive",
    source: "f(x: int)<decides> := { (x > 5; 1) | (x < 3; 2) }",
    effect: "decides",
    expected: "pass",
    analysis: "fail",
    machine: "pass",
    because: "may give several results",
    needs: "beyond",
    authors: "pass",
  },
  {
    // y is unbound when y > 3 runs, so its fact is not recorded.
    id: "unbound",
    source: "f(x: int)<succeeds> := exists y { if (x > 5) then { y > 3; y = x; 0 } else { 0 } }",
    effect: "succeeds",
    expected: "pass",
    analysis: "fail",
    // y > 3 waits for y = x, and a world that waited proves nothing.
    machine: "inconclusive",
    because: "this function may fail",
    needs: "beyond",
    authors: "pass",
  },
  {
    // A read gives a fresh value with no facts.
    id: "ref-read",
    source: "f(x: int)<succeeds> := { var c := x; if (c > 5) then { c > 3; 0 } else { 0 } }",
    effect: "succeeds",
    expected: "pass",
    analysis: "fail",
    machine: "inconclusive",
    because: "this function may fail",
    needs: "beyond",
    authors: "n/a",
  },
  {
    id: "call-result",
    source: "g(n: int)<succeeds> := n + 1; f(x: int)<succeeds> := { g(x) > x; 0 }",
    effect: "succeeds",
    expected: "pass",
    analysis: "fail",
    machine: "pass",
    because: "this function may fail",
    needs: "range",
    authors: "fail",
  },
  // Declared ranges: a call that returns satisfies its callee's range.
  // The authors reject range-down for the sharpening down-equal needs, and
  // call-range written as `g(n:int)<closed>:type{ r := :int; r > n; r }`.
  {
    id: "range-down",
    source:
      "down(n: nat)<succeeds>: nat := if (n = 0) then { 0 } else { down(n - 1) }; f(x: nat)<succeeds> := { y := down(x); y >= 0; y }",
    effect: "succeeds",
    expected: "pass",
    // The analysis does not carry what nat's declaration says across the
    // call: nat is <decides>, as a type must be now that a function with no
    // effect is <succeeds>, and a declared range type is one it reads less.
    analysis: "fail",
    machine: "pass",
    because: "this function may fail",
    needs: "range",
    authors: "fail",
    args: ["0", "1", "5"],
  },
  {
    id: "call-range",
    source:
      "g(n: int)<succeeds>: ((r: int)<decides> => { r > n; r }) := n + 1; f(x: int)<succeeds> := { g(x) > x; 0 }",
    // The range is a function term, so it is verified too; the run makes it
    // only inside g, so g is called for its closure to be verified.
    use: "f(1)",
    effect: "succeeds",
    expected: "pass",
    // As range-down: the analysis does not read a range declared <decides>.
    analysis: "fail",
    machine: "pass",
    because: "this function may fail",
    needs: "range",
    authors: "fail",
  },
  {
    id: "range-bad",
    source: "f(n: int)<succeeds>: nat := n - 5",
    effect: "succeeds",
    expected: "stuck",
    analysis: "fail",
    machine: "stuck",
    // The range's check, check<succeeds>{nat[q]}, breaks for n < 5.
    because: "may get stuck",
    needs: "none",
    authors: "fail",
  },
  // Trap: a range that changes the value; its checks are about its input.
  {
    id: "range-shift",
    source:
      "t(k: any) := { k > 0; k - 10 }; g(n: int)<succeeds>: t := 5; f(x: int)<succeeds> := { y := g(x); y > 0; y }",
    effect: "succeeds",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may fail",
    needs: "none",
    authors: "fail",
  },
  // Trap: a range that returns what it captured, not what it checked.
  {
    id: "range-captured",
    source:
      "f(x: int, y: int)<fails> := { g(a: int): ((r: any) => { r > 0; y }) := a; g[x]; y <= 0; 1 }",
    effect: "fails",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may succeed",
    needs: "none",
    authors: "n/a",
    args: pairs.concat(["(1, -5)"]),
  },
  // Trap: a range that gives back its input only for the output's shape.
  {
    id: "range-dispatch",
    source:
      "f(x: int, y: int)<fails> := { g(a: int): ((r: any) => if (int[r]) then { r > 0; r } else { y }) := (a, a); g[x]; y <= 0; 1 }",
    effect: "fails",
    expected: "fail",
    analysis: "fail",
    machine: "fail",
    because: "this function may succeed",
    needs: "none",
    authors: "n/a",
    args: pairs.concat(["(1, -5)"]),
  },
  // A range on a sum: n + f(n - 1) is beyond difference constraints.
  {
    id: "range-sum",
    source: "f(n: nat)<succeeds>: nat := if (n = 0) then { 0 } else { n + f(n - 1) }",
    effect: "succeeds",
    expected: "pass",
    analysis: "fail",
    machine: "pass",
    because: "may get stuck",
    needs: "beyond",
    authors: "fail",
    args: ["0", "1", "5"],
  },
  {
    id: "mult",
    source: "f(x: nat)<succeeds> := { x * 2 >= x; x }",
    effect: "succeeds",
    expected: "pass",
    analysis: "fail",
    machine: "pass",
    because: "this function may fail",
    needs: "beyond",
    authors: "fail",
    args: ["0", "1", "5"],
  },
  // Mutual recursion: the analysis has no proved summary of odd while it
  // verifies even, and reports the call. The machine mode inlines odd and
  // takes the call back to even by even's declaration (induction).
  {
    id: "mutual",
    source:
      "even(n: nat)<succeeds> := if (n = 0) then { 1 } else { odd(n - 1) }; odd(n: nat)<succeeds> := if (n = 0) then { 0 } else { even(n - 1) }; f(x: nat)<succeeds> := even(x)",
    effect: "succeeds",
    expected: "pass",
    analysis: "fail",
    machine: "inconclusive",
    because: "may get stuck",
    needs: "beyond",
    authors: "timeout",
    args: ["0", "1", "4"],
  },
];

/**
 * The finished worlds replay leaves out, by row, each with the reason: all
 * are worlds whose path takes a call by its declaration (a recursive call, a
 * declared range, a function type, a parameter's type that declares its range), which the grid covers instead.
 */
const byDeclaration = "its path takes a call by its declaration";
const unreplayed: Readonly<Record<string, readonly string[]>> = {
  HO1: [byDeclaration],
  "HO13-arg": [byDeclaration],
  "HO14-arg": [byDeclaration],
  "HO15-arg": [byDeclaration],
  "nat-declared": [byDeclaration, byDeclaration],
  "range-down": [byDeclaration],
  "call-range": [byDeclaration],
  "range-shift": [byDeclaration, byDeclaration],
  "range-sum": [byDeclaration],
};

const ints = ["-3", "-2", "-1", "0", "1", "2", "3", "4", "5", "6", "7"];
const allowed: Record<Effect, { min: number; max: number }> = {
  succeeds: { min: 1, max: 1 },
  decides: { min: 0, max: 1 },
  fails: { min: 0, max: 0 },
};

/** How one call of `f` went: kept its effect, broke it, got stuck, or ran out of steps. */
function call(row: Row, argument: string): "kept" | "broke" | "stuck" | "limited" {
  const result = new Machine(parse(`${prelude}${row.source}; all{f[${argument}]}`)).run(20_000);
  if (result.status === "stuck") return "stuck";
  if (result.status === "limited") return "limited";
  // A check that saw the wrong count is stuck. An error is only the
  // machine's nesting limit, a resource limit like the step budget.
  if (result.status === "error") return "limited";
  const results = result.answers[0]?.value;
  const n = results?.kind === "tuple" ? results.items.length : 0;
  const { min, max } = allowed[row.effect];
  return min <= n && n <= max ? "kept" : "broke";
}

/** The analysis's verdict, and its diagnostics: pass when complete and silent. */
function verdict(row: Row): { verdict: "pass" | "fail" | "partial"; messages: string[] } {
  const inference = infer(parse(`${prelude}${row.source}; ${row.use ?? "0"}`));
  const messages = inference.diagnostics.map((diagnostic) => diagnostic.message);
  if (!inference.complete) return { verdict: "partial", messages };
  return { verdict: messages.length === 0 ? "pass" : "fail", messages };
}

/** The machine mode's verdict on a row: the worst over the functions of its program. */
function machineVerdict(row: Row): Row["machine"] {
  const verdicts = verify(parse(`${prelude}${row.source}; ${row.use ?? "0"}`)).functions.map(
    (report) => report.verdict,
  );
  if (verdicts.includes("violated")) return "fail";
  if (verdicts.includes("stuck")) return "stuck";
  return verdicts.includes("inconclusive") ? "inconclusive" : "pass";
}

describe("verdict table", () => {
  it.each(rows.map((row) => [row.id, row] as const))(
    "%s: the Machine agrees with the expected verdict",
    (_, row) => {
      const outcomes = (row.args ?? ints).map((argument) => call(row, argument));
      expect(outcomes).not.toContain("limited");
      if (row.expected === "pass") expect(outcomes.every((o) => o === "kept")).toBe(true);
      if (row.expected === "fail") expect(outcomes).toContain("broke");
      if (row.expected === "stuck") {
        expect(outcomes).toContain("stuck");
        expect(outcomes).not.toContain("broke");
      }
    },
  );

  it.each(rows.map((row) => [row.id, row] as const))(
    "%s: the analysis's verdict is the recorded one",
    (_, row) => {
      const result = verdict(row);
      expect(result.verdict).toBe(row.analysis);
      // A row the analysis rejects is rejected for the recorded reason, so a
      // change that removes the right diagnostic shows even if another stays.
      expect(row.analysis === "fail").toBe(row.because !== undefined);
      if (row.because !== undefined) {
        expect(result.messages.some((message) => message.includes(row.because ?? ""))).toBe(true);
      }
    },
  );

  it.each(rows.map((row) => [row.id, row] as const))(
    "%s: the machine mode's verdict is the recorded one, and its worlds replay",
    (_, row) => {
      expect(machineVerdict(row)).toBe(row.machine);
      // A function that breaks its effect is never accepted; inconclusive accepts nothing.
      if (row.expected === "fail") expect(["fail", "inconclusive"]).toContain(row.machine);
      // A function that keeps its effect is never called stuck or rejected.
      if (row.expected === "pass") expect(["pass", "inconclusive"]).toContain(row.machine);
      const replayed = replay(`${prelude}${row.source}`, "f");
      expect(replayed.mismatches).toEqual([]);
      // Every finished world is replayed, but those listed, for the reason given.
      expect(replayed.skipped.map((skipped) => skipped.reason)).toEqual(unreplayed[row.id] ?? []);
    },
  );

  it.each(rows.map((row) => [row.id, row] as const))(
    "%s: each function the machine mode proves keeps its effect over a grid of arguments",
    (_, row) => {
      const source = `${prelude}${row.source}`;
      for (const name of declaredNames(source)) {
        // The row's own arguments are in f's domain where the row passes;
        // a function type is only kept by those (HO1, HO14-arg).
        const held = grid(source, name, name === "f" && row.machine === "pass" ? row.args : []);
        expect(held.violations).toEqual([]);
        if (name === "f" && row.machine === "pass") {
          expect(held.inapplicable).toBeNull();
          expect(held.finished).toBeGreaterThan(0);
        }
      }
    },
  );

  it("the two oracles cover the table as counted", () => {
    const worlds = { replayed: 0, runs: 0, unreplayed: 0 };
    const held = { functions: 0, runs: 0, finished: 0 };
    for (const row of rows) {
      const source = `${prelude}${row.source}`;
      const replayed = replay(source, "f");
      worlds.replayed += replayed.replayed;
      worlds.runs += replayed.runs;
      worlds.unreplayed += replayed.skipped.length;
      for (const name of declaredNames(source)) {
        const run = grid(source, name, name === "f" && row.machine === "pass" ? row.args : []);
        if (run.inapplicable !== null) continue;
        held.functions++;
        held.runs += run.runs;
        held.finished += run.finished;
      }
    }
    expect(worlds).toEqual({ replayed: 190, runs: 710, unreplayed: 11 });
    // The grid: 46 fixed arguments (8 of them far from zero, one a
    // character and one a string) and the
    // boundaries each program writes. A run that does not finish is one cut
    // short by its step budget or the nesting limit (recursion from far out).
    // The prelude's nat and three are declared (<decides>) in every row, so
    // the grid holds them to runs once per row as well.
    expect(held).toEqual({ functions: 185, runs: 8506, finished: 8497 });
    // Every row's grid and replay: the longest test here.
  }, 20_000);

  it("the machine mode differs from the analysis only on the rows listed", () => {
    const differing = rows
      .filter((row) => row.machine !== "inconclusive" && row.machine !== row.analysis)
      .map((row) => `${row.id}: ${row.analysis} in the analysis, ${row.machine} in verify`);
    expect(differing).toEqual([
      // A stuck run is a verdict of its own in machine mode. The analysis
      // reports T4 as a failure and not the other three
      // (nat-loose is stuck in its parameter's type).
      "T4: fail in the analysis, stuck in verify",
      "T44: pass in the analysis, stuck in verify",
      "Rec2: pass in the analysis, stuck in verify",
      // A check with the wrong count is stuck, as in Essential Verse; the
      // analysis still reports it as an error (call-not, range-bad).
      "call-not: fail in the analysis, stuck in verify",
      "nat-loose: pass in the analysis, stuck in verify",
      // A case split where the analysis joins, and a call followed into its
      // body: false diagnostics of the analysis.
      "one-cover: fail in the analysis, pass in verify",
      "exclusive: fail in the analysis, pass in verify",
      "call-result: fail in the analysis, pass in verify",
      // Ranges declared <decides> (nat, and the range of call-range), which
      // the analysis does not carry across the call.
      "range-down: fail in the analysis, pass in verify",
      "call-range: fail in the analysis, pass in verify",
      "range-bad: fail in the analysis, stuck in verify",
      // Bounds on a sum and a product from their operands' bounds, which the
      // analysis's numbers do not carry.
      "range-sum: fail in the analysis, pass in verify",
      "mult: fail in the analysis, pass in verify",
    ]);
    // Where running has no verdict: references (not modelled), recursion
    // without a declared range, which nothing else stands for (the authors'
    // recursive tests declare one), a world that waited (unbound), and a
    // stuck call no run can show, of a function type (HO2).
    const inconclusive = rows.filter((row) => row.machine === "inconclusive").map((row) => row.id);
    expect(inconclusive).toEqual([
      "Rec1",
      "Rec3",
      "HO2",
      "down",
      "down-equal",
      "down-not",
      "down-gt",
      "ref-write",
      "unbound",
      "ref-read",
      "mutual",
    ]);
  });

  it.each(rows.map((row) => [row.id, row] as const))(
    "%s: names what closes its gap, if any",
    (_, row) => {
      // A function that breaks its effect is never accepted.
      if (row.expected === "fail") expect(row.analysis).toBe("fail");
      if (row.expected === "pass" && row.analysis === "fail") {
        expect(["none", "stuck"]).not.toContain(row.needs);
      } else if (row.expected === "stuck" && row.analysis === "pass") {
        expect(row.needs).toBe("stuck");
      } else {
        expect(row.needs).toBe("none");
      }
    },
  );
});
