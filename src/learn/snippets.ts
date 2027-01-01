import type { ExampleId } from "../ui/catalog.ts";

/**
 * A program the guide shows. The reader may edit it, so what it gives is
 * computed on the page; `answers` and `status` are what the unedited source
 * gives, checked by snippets.test.ts so the prose around it stays true.
 */
export interface Snippet {
  readonly source: string;
  readonly status: "complete" | "stuck" | "error" | "limited";
  readonly answers: readonly string[];
  /** How many diagnostics verify lists for it. */
  readonly diagnostics: number;
  /** The functions whose verdict is unknown, in source order. */
  readonly inconclusive: readonly string[];
  /** The debugger example closest to it, to step through there. */
  readonly debug?: ExampleId;
  /** Verify it unfolding recursion, to show why it doesn't (VerifyLimits.unfoldRecursion). */
  readonly unfoldRecursion?: boolean;
}

const snippet = (
  source: string,
  answers: readonly string[],
  extra: Partial<Omit<Snippet, "source" | "answers">> = {},
): Snippet => ({
  source,
  answers,
  status: "complete",
  diagnostics: 0,
  inconclusive: [],
  ...extra,
});

export const snippets = {
  // 1. Equations
  bind: snippet(`x := 7;\nx + 1`, ["8"], { debug: "binding" }),
  conflict: snippet(`exists x { x = 1; x = 2; x }`, [], { debug: "contradiction" }),
  tupleMatch: snippet(`exists a, b { (a, 2) = (1, b); (a, b) }`, ["(1, 2)"], {
    debug: "tupleMatching",
  }),

  // 2. Choice
  filter: snippet(`x := (1 | 2 | 3);\nx > 1;\nx * 10`, ["20", "30"], { debug: "filteredChoice" }),
  pairs: snippet(
    `x := (1 | 2);\ny := (10 | 20);\n(x, y)`,
    ["(1, 10)", "(1, 20)", "(2, 10)", "(2, 20)"],
    { debug: "independentChoices" },
  ),
  chain: snippet(`x := (5 | 25 | -3 | 20);\n0 < x < 20`, ["0"]),
  tupleChoice: snippet(`((5 | 4), (1 | 2), 7)`, [
    "(5, 1, 7)",
    "(5, 2, 7)",
    "(4, 1, 7)",
    "(4, 2, 7)",
  ]),

  // 3. Unknowns
  forward: snippet(`y := x + 1;\nx := 2;\ny`, ["3"], { debug: "delayedAddition" }),
  forwardChoice: snippet(`y := (z | 2);\nz := (3 | 4);\n(y, z)`, [
    "(3, 3)",
    "(4, 4)",
    "(2, 3)",
    "(2, 4)",
  ]),
  stuck: snippet(`exists x { x + 1 }`, [], { status: "stuck", debug: "missingInput" }),
  constrainedSum: snippet(
    `exists x, y, total {
  total = x + y;
  total = 12;
  (x, y) = ((1, 10) | (2, 10) | (2, 20));
  (x, y, total)
}`,
    ["(2, 10, 12)"],
    { debug: "constrainedSum" },
  ),

  // 4. Functions
  square: snippet(`square(x: int) := x * x;\nsquare[4]`, ["16"], { debug: "functionCall" }),
  add: snippet(`add(x: int, y: int) := x + y;\nadd[2, 3]`, ["5"]),
  wrongArgument: snippet(`square(x: int) := x * x;\nsquare[3] | square[(1, 2)] | square[5]`, [
    "9",
    "25",
  ]),
  positive: snippet(`positive(n: int)<decides> := { n > 0; n };\npositive[5] | positive[-1]`, [
    "5",
  ]),
  around: snippet(`around(n: int)<iterates> := (n - 1 | n | n + 1);\naround[10]`, [
    "9",
    "10",
    "11",
  ]),
  calls: snippet(
    `positive(n: int)<decides> := { n > 0; n };
positive(5) | positive(-1)`,
    ["5"],
    { status: "stuck", debug: "checkedCall" },
  ),
  anonymous: snippet(`((x: int) => x * x)[4]`, ["16"]),
  occurrence: snippet(`x := 3;\nf(x) := x + 1;\nf[3] | f[5]`, ["4"]),
  backwards: snippet(`f(x: any)<decides> := { x = 7; x };\nexists y { f[y]; y }`, ["7"]),
  backwardsChecked: snippet(`f(x: any)<decides> := { x = 7; x };\nexists y { f(y); y }`, [], {
    status: "stuck",
  }),
  tens: snippet(`tens(x := (1 | 2 | 3)) := x * 10;\ntens[2] | tens[5]`, ["20"]),
  tensBackwards: snippet(`tens(x := (1 | 2 | 3)) := x * 10;\nexists y { tens[y] = 20; y }`, ["2"]),
  tensTable: snippet(`tens(x := (1 | 2 | 3)) := x * 10;\nexists y { (y, tens[y]) }`, [
    "(1, 10)",
    "(2, 20)",
    "(3, 30)",
  ]),
  choiceDomain: snippet(`f(1 | 2) := 77;\nexists y { f[y]; y }`, ["1", "2"]),
  indexAll: snippet(`xs := (3, 8, 9);\nexists i { (i, xs[i]) }`, ["(0, 3)", "(1, 8)", "(2, 9)"], {
    debug: "tupleIndex",
  }),
  indexReverse: snippet(`xs := (3, 8, 9);\nexists i { xs[i] = 8; i }`, ["1"], {
    debug: "reverseIndex",
  }),

  // 5. Searches
  all: snippet(`all { x := (1 | 2 | 3); x > 1; x * 10 }`, ["(20, 30)"], {
    debug: "collectResults",
  }),
  one: snippet(`one { x := (1 | 2 | 3); x > 1; x }`, ["2"], { debug: "firstMatching" }),
  oneCommits: snippet(`x := one { 1 | 2 };\nx = 2;\nx`, [], { debug: "firstCommitted" }),
  ifFinds: snippet(
    `xs := (3, 8, 9);\nif (i := (0 | 1 | 2); y := xs[i]; y > 5)\n  then { (i, y) }\n  else { 0 }`,
    ["(1, 8)"],
    { debug: "conditionFinds" },
  ),
  orCondition: snippet(`x := (5 | -1 | 2);\nif ((x > 3) | (x < 0)) then { 1 } else { 0 }`, [
    "1",
    "1",
    "0",
  ]),
  orTrap: snippet(`x := (5 | -1 | 2);\nif (x > 3 | x < 0) then { 1 } else { 0 }`, ["0", "0", "0"]),
  forEach: snippet(
    `xs := (3, 8, 9);\nfor (exists i, x { x = xs[i]; x > 4 }) { (i, x) }`,
    ["((1, 8), (2, 9))"],
    { debug: "forIndex" },
  ),
  forProduct: snippet(
    `for (x := (10 | 20)) { x | x + 1 }`,
    ["(10, 20)", "(10, 21)", "(11, 20)", "(11, 21)"],
    { debug: "forBodyChoice" },
  ),
  rigid: snippet(
    `exists x, answers {
  answers = all { x = 1; 99 };
  x = 2;
  (x, answers)
}`,
    ["(2, ())"],
    { debug: "collectCheckOuter" },
  ),

  // 6. Recursion
  fact: snippet(
    `fact(n: int): int :=
  if (n = 0) then { 1 } else { n * fact(n - 1) };
fact(5)`,
    ["120"],
    { debug: "recursiveFactorial" },
  ),
  range: snippet(
    `range(lo: int, hi: int)<iterates> :=
  (lo <= hi; lo | range[lo + 1, hi]);
all { range[1, 3] }`,
    ["(1, 2, 3)"],
    { inconclusive: ["range"], debug: "recursiveRange" },
  ),
  from: snippet(
    `from(n: int)<iterates> := (n | from[n + 1]);
one { x := from[1]; x * x > 50; x }`,
    ["8"],
    { inconclusive: ["from"], debug: "infiniteFirst" },
  ),
  append: snippet(
    `append(xs: any, ys: any)<iterates> :=
  (xs = (); ys) |
  (exists h, t { xs = (h, t); (h, append[t, ys]) });
w := (1, (2, ()));
exists a, b { w = append[a, b]; (a, b) }`,
    ["((), (1, (2, ())))", "((1, ()), (2, ()))", "((1, (2, ())), ())"],
    { inconclusive: ["append"], debug: "appendBackwards" },
  ),

  // 7. Arrays
  arrayIndex: snippet(`a := (4, 2, 7);\na[0] | a[5]`, ["4"]),
  colon: snippet(`a := (4, 2, 7);\n:a`, ["4", "2", "7"]),
  forMap: snippet(`a := (4, 2, 7);\nfor (x: a) { x + 7 }`, ["(11, 9, 14)"], { debug: "forMap" }),
  forAll: snippet(
    `even(n: int)<decides>: int :=
  if (n < 2) then { n = 0 } else { even[n - 2]; n };
a := (4, 1, 2);
for (x: a) { even[x] }`,
    [],
    { debug: "forBodyFails" },
  ),
  forVacuous: snippet(
    `even(n: int)<decides>: int :=
  if (n < 2) then { n = 0 } else { even[n - 2]; n };
a := (4, 1, 2);
for (x: a; x > 100) { even[x] }`,
    ["()"],
  ),
  boundsTest: snippet(`a := (5, 2, 99);\nif (x := a[1]) then { x + 1 } else { 0 }`, ["3"]),
  arrayFunctions: snippet(
    `head(xs: tuple)<decides> := xs[0];
tail(xs: tuple)<decides> :=
  { xs[0]; all { i: int; i > 0; xs[i] } };
cons(x: any, xs: tuple) := all { x | (:xs) };
snoc(xs: tuple, x: any) := all { (:xs) | x };
xs := (1, 2, 3);
(head[xs], tail[xs], cons[0, xs], snoc[xs, 4], xs + xs)`,
    ["(1, (2, 3), (0, 1, 2, 3), (1, 2, 3, 4), (1, 2, 3, 1, 2, 3))"],
    { inconclusive: ["head", "tail", "cons", "snoc"] },
  ),

  // 8. Types
  typeFilter: snippet(`x := (1 | (2, 3) | 4);\nint[x]`, ["1", "4"], { debug: "typeFilters" }),
  typeWaits: snippet(`xs := (8, 4, 7);\nexists i { int[i]; i > 0; xs[i] }`, ["4", "7"], {
    debug: "typeWaits",
  }),
  keep: snippet(
    `nat(n: int)<decides> := { n >= 0; n };
keep(t: type, xs: tuple) :=
  for (exists i, x { x = xs[i]; t[x] }) { x };
mixed := (3, (1, 2), -1, 5);
keep(int, mixed) | keep(nat, mixed)`,
    ["(3, -1, 5)", "(3, 5)"],
    { inconclusive: ["keep"], debug: "typeAsArgument" },
  ),
  annotation: snippet(`xs := (3, 7, 4);\ni: int;\ni > 0;\nxs[i]`, ["7", "4"], {
    debug: "annotDeclare",
  }),
  userType: snippet(
    `nat(n: int)<decides> := { n >= 0; n };
double(k: nat) := k * 2;
double[4] | double[-1] | double[(1, 2)]`,
    ["8"],
    { debug: "annotUserType" },
  ),
  abs: snippet(
    `abs(n: int) := if (n < 0) then { 0 - n } else { n };
f(x: abs) := x + 1;
f[-5] | f[5]`,
    ["6", "6"],
  ),
  oneOrTwo: snippet(`oneOrTwo(x := (1 | 2)) := x;\n:oneOrTwo`, ["1", "2"]),
  grPair: snippet(
    `grPair(p: int, q: int)<decides> := { p > q; (p, q) };
gap(x: grPair) := x[0] - x[1];
gap[5, 3] | gap[3, 5]`,
    ["2"],
  ),
  swap: snippet(
    `swap(t: type, x: t, y: t) := (y, x);\nswap[int, 3, 7] | swap[int, 3, (1, 2)]`,
    ["(7, 3)"],
    { inconclusive: ["swap"] },
  ),
  contract: snippet(
    `twice(f: type{(:int) => :int}, x: int) := f[f[x]];
twice[((n: int) => n + 1), 3] | twice[((n: int) => (n, n)), 3]`,
    ["5"],
    { diagnostics: 1, inconclusive: ["function at line 2"], debug: "annotFunction" },
  ),
  arrayType: snippet(
    `array(t: type) := ((a: tuple)<decides> =>
  for (x: a) { t[x] });
nat(n: int)<decides> := { n >= 0; n };
array[nat][(1, 2)] | array[nat][(1, -2)] | array[int][5]`,
    ["(1, 2)"],
    { inconclusive: ["function at line 1"] },
  ),
  arrayMap: snippet(
    `array(t: type) := ((a: tuple)<decides> =>
  for (x: a) { t[x] });
abs(n: int) := if (n < 0) then { 0 - n } else { n };
array[abs][(-1, 2, -3)]`,
    ["(1, 2, 3)"],
    { inconclusive: ["function at line 1"] },
  ),

  // 9. Patterns
  matchValue: snippet(`f(x := 3) := x + 1;\nf[3] | f[4]`, ["4"]),
  matchChoice: snippet(`f(x := (3 | 4)) := x + 1;\nall { y := f[n: int]; (n, y) }`, [
    "((3, 4), (4, 5))",
  ]),
  matchSequence: snippet(`f(x > 7; x: int) := x + 1;\nf[10] | f[5]`, ["11"], {
    inconclusive: ["f"],
  }),
  matchCall: snippet(`double(n: int) := n * 2;\nf(double[3]) := 1;\nf[6] | f[7]`, ["1"]),
  matchWhere: snippet(`f(x: int, y: int where x > y) := x - y;\nf[5, 3] | f[3, 5]`, ["2"]),
  matchIf: snippet(
    `f(x: int, if (x > 0) then { :int } else { :tuple }) := x;
f[1, 5] | f[1, (2,)] | f[-1, (2,)] | f[-1, 5]`,
    ["1", "-1"],
  ),
  matchFor: snippet(
    `f(for (1 | 2 | 3) { :int }) := 1;\nf[1, 2, 3] | f[1, 2] | f[1, (2,), 3]`,
    ["1"],
    {
      inconclusive: ["f"],
    },
  ),
  matchFunctionCall: snippet(
    `f(g := ((1) => 3)) := g[1];
f[(n: int) => n + 2] | f[(n: int) => n * 2] | f[5]`,
    ["3"],
    { status: "stuck", diagnostics: 1, inconclusive: ["function at line 2"] },
  ),

  // 10. Effects and verify
  effects: snippet(
    `positive(n: int)<decides> := { n > 0; n };
safe(n: int)<succeeds> := { n > 0; n };
positive[-1] | safe[3]`,
    ["3"],
    { diagnostics: 1, debug: "effectDeclared" },
  ),
  facts: snippet(`g(x: int)<succeeds> :=\n  if (x > 5) then { x > 3; x } else { 0 };\ng[7]`, ["7"]),
  ranges: snippet(
    `nat(n: int)<decides> := { n >= 0; n };
down(n: nat)<succeeds>: nat :=
  if (n = 0) then { 0 } else { down(n - 1) };
down(3)`,
    ["0"],
  ),
  heapEffects: snippet(
    `var total := 0;
count(n: int)<succeeds><computes> :=
  { var t := 0; set t = t + n; t };
add(n: int)<succeeds><writes> :=
  { set total = total + n; total };
a := count(2);
b := add(3);
a + b`,
    ["5"],
    { inconclusive: ["count", "add"], debug: "effectHeap" },
  ),

  // 11. State
  vars: snippet(`var x := 0;\nset x = x + 1;\nset x = x * 10;\nx`, ["10"], {
    debug: "varCounter",
  }),
  rollback: snippet(
    `r := alloc(0);\nif (write(r, 1); fail) then { 1 } else { 2 };\nread(r)`,
    ["0"],
    { debug: "refIfRollback" },
  ),
  turns: snippet(`var n := 0;\nx := (1 | 2 | 3);\nset n = n + x;\nn`, ["1", "3", "6"], {
    debug: "refBranches",
  }),
  oneKeeps: snippet(
    `var hits := 0;\none {\n  (set hits = hits + 1; fail) |\n  (set hits = hits + 10; hits)\n}`,
    ["10"],
    { debug: "refOneCommits" },
  ),

  // The machine: the rewrite slides' examples.
  rewriteTrace: snippet(`x := 6;\ny: int;\nr := (y, 77);\ny > 5;\ny = x + 3;\nr`, ["(9, 77)"], {
    debug: "rewriteTrace",
  }),
  tupleNarrowing: snippet(`exists x { (4, 1, 7)[x] }`, ["4", "1", "7"], {
    debug: "tupleNarrowing",
  }),

  // The verifier chapters: each is a verdict the prose states.
  verifyJoin: snippet(
    `h(x: int)<succeeds> := {
  y := if (x > 0) then { x } else { 1 };
  y >= 1;
  y
};
h[3]`,
    ["3"],
  ),
  verifyEscape: snippet(
    `k(x: int)<succeeds> := {
  all { x > 5; x };
  x > 3;
  x
};
k[9]`,
    ["9"],
    { diagnostics: 1 },
  ),
  verifyCover: snippet(`h(x: int)<succeeds> := one { (x > 5; 1) | (x <= 5; 2) };\nh[1]`, ["2"], {
    debug: "verifyCover",
  }),
  verifySplit: snippet(
    `sign(x: int)<succeeds> :=\n  if (x > 0) then { 1 } else { 0 - 1 };\nsign[3]`,
    ["1"],
    { debug: "verifySplit" },
  ),
  verifyStuck: snippet(`f(x: any)<succeeds> := x + 1;\nf[2]`, ["3"], {
    diagnostics: 1,
    debug: "verifyStuck",
  }),
  verifyDeclared: snippet(
    `g(n: int)<succeeds>: ((r: int)<decides> => { r > n; r }) :=
  n + 1;
f(x: int)<succeeds> := { g[x] > x; 0 };
f[4]`,
    ["0"],
    { debug: "verifyDeclared" },
  ),
  verifyDischarged: snippet(
    `g(n: int)<succeeds>: ((r: int)<decides> => { n > 0; r }) :=
  n;
f(x: int)<succeeds> := g[x];
f[1]`,
    ["1"],
    { diagnostics: 1, inconclusive: ["f"], debug: "verifyDischarged" },
  ),
  verifyInline: snippet(`g(n: int) := n + 1;\nf(x: int)<succeeds> := { g(x) > x; x };\nf[1]`, [
    "1",
  ]),
  verifyOpacity: snippet(
    `inc5(x: int): int := x + 1;
f5(x: int)<succeeds> := inc5(x) > x;
inc7(x: int) := x + 1;
f7(x: int)<succeeds> := inc7(x) > x;
f5[1] | f7[1]`,
    ["2", "2"],
    { diagnostics: 1 },
  ),
  verifyUnfold: snippet(
    `f(n: int)<succeeds> :=\n  if (n < 1) then { 0 } else { n + f[n - 1] };\nf[2]`,
    ["3"],
    { inconclusive: ["f"], unfoldRecursion: true },
  ),
  verifyRecursion: snippet(
    `f(n: int)<succeeds>: int :=\n  if (n < 1) then { 0 } else { n + f[n - 1] };\nf[2]`,
    ["3"],
    { debug: "verifyRecursion" },
  ),
  verifyNoRange: snippet(
    `nat(n: int)<decides> := { n >= 0; n };
f(n: int)<succeeds> :=
  if (n < 1) then { 0 } else { f[n - 1] >= 0; 1 };
f[2]`,
    ["1"],
    { inconclusive: ["f"] },
  ),
  verifyNoExample: snippet(
    `f(x: int)<succeeds> := {
  y := x * x;
  if (y < 0) then { fail } else { 1 }
};
f[2]`,
    ["1"],
    { diagnostics: 1 },
  ),
  verifyLate: snippet(
    `exists c {
  g(u: int)<succeeds> := (1, c);
  f(x: int)<succeeds> := {
    r := g[x];
    ((r = (1, 2)) | (r = (1, 3)));
    1
  };
  f[0]
}`,
    ["1", "1"],
    { inconclusive: ["g", "f"] },
  ),
  // A known false proof (docs/verify-forks.md): no diagnostic and nothing
  // inconclusive means both functions are proved, though f[0] gives nothing.
  verifySkippedFork: snippet(
    `empty(r: any)<fails> := fail;
f(x: int)<succeeds>: empty := { (f[x] | 1); x = 0; x = 1 };
all{ f[0] }`,
    ["()"],
  ),
  verifyReference: snippet(`var c := 5;\nf(x: int)<succeeds> := { c > 3; x };\nf[1]`, ["1"], {
    inconclusive: ["f"],
  }),
  verifyTypeStuck: snippet(
    `nat(n: any)<decides> := { n >= 0; n };\nf(x: nat)<succeeds> := x + 1;\nf[(1, 2)]`,
    [],
    { status: "stuck", diagnostics: 2 },
  ),
  verifyCapture: snippet(`k := 3;\nf(x: int)<succeeds> := { k > 0; x };\nf[5]`, ["5"]),
  verifyNeverMade: snippet(
    `if (0 > 1) then {
  f(x: int)<succeeds> := { x > 0; x };
  0
} else { 1 }`,
    ["1"],
    { inconclusive: ["f"] },
  ),
  verifyNested: snippet(
    `g(u: int)<succeeds> := {
  h(v: int)<succeeds> := v;
  h[u]
};
0`,
    ["0"],
    { inconclusive: ["h"] },
  ),
  verifyWaits: snippet(
    `f(x: int)<succeeds> := {
  z := y + 1;
  y := x;
  z
};
f[2]`,
    ["3"],
    { inconclusive: ["f"] },
  ),
  verifyRigid: snippet(`f(x: int)<succeeds> := { x = 3 };\nf[3]`, ["3"], { diagnostics: 1 }),
  verifyDomain: snippet(
    `three(n: any)<decides> := { n = 3; n };\nf(x: three)<succeeds> := { x = 3 };\nf[3]`,
    ["3"],
  ),
  verifyContext: snippet(
    `safe(n: int)<succeeds> :=
  if (n > 0) then { n } else { 0 };
first(n: int)<succeeds> := one { n > 0; n };
safe[3] | first[3]`,
    ["3", "3"],
    { diagnostics: 1 },
  ),
  verifyGround: snippet(`f(i: int)<decides> := (3, 7)[i];\nexists i { f[i] }`, ["3", "7"]),
  verifyInduction: snippet(
    `nat(n: int)<decides> := { n >= 0; n };
f(n: nat)<succeeds>: nat :=
  if (n < 1) then { 0 } else { f(n - 1) };
f(4)`,
    ["0"],
  ),
  verifyHigherOrder: snippet(
    `apply(f: type{(:int)<succeeds> => :int}, x: int)<succeeds> :=
  f[f[x]];
nat(n: int)<decides> := { n >= 0; n };
gg(x: nat) := 1;
apply[gg, 2]`,
    ["1"],
    { diagnostics: 1 },
  ),
  verifyMult: snippet(
    `nat(n: int)<decides> := { n >= 0; n };
f(x: nat)<succeeds> := { x * 2 >= 0; x };
f[1]`,
    ["1"],
  ),
} satisfies Record<string, Snippet>;

export type SnippetId = keyof typeof snippets;
