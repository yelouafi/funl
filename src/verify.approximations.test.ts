import { describe, expect, it } from "vite-plus/test";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";

/*
 * Verify's own approximations are never evidence (docs/verify.md): a world
 * that ends while work verify stands in for is unresolved says nothing. Each
 * program defines f; it is held to both oracles, and its runs on the named
 * arguments are those of the Machine. Most are the reviewers' repros: a
 * later loop whose one{…} holds the last (fail | fail) back makes a run
 * stuck where verify, ending the approximated work its own way, would let
 * the choice fire and fail.
 */
function verified(source: string) {
  const { report, mismatches } = replay(source, "f");
  expect(mismatches).toEqual([]);
  expect(grid(source, "f").violations).toEqual([]);
  return report;
}

function reasons(report: ReturnType<typeof verified>) {
  return report.inconclusive.map((reason) =>
    reason.kind === "abandoned" ? reason.message : reason.kind,
  );
}

/** How f ends on an argument, as the program runs it. */
function run(source: string, argument: string) {
  const result = new Machine(parse(`${source}; f[${argument}]`)).run(50_000);
  return [result.status, result.answers.map((answer) => answer.text)];
}

// A later loop whose round holds: its one{…} waits, and (fail | fail) behind it.
const holding = "for (v: q) { one{ () + 1 } }; (fail | fail)";
const d = "d(n: int)<decides>: int := n; ";
const ranged = "g(n: int)<succeeds>: t := (0,); f(n: int)<fails> := g[n]";
// b's last choice binds z, which its first for waits on; on () a run's r is
// () at once, and the second for's one{…} holds the choice: stuck.
// b2's u comes from a for whose rounds run a for of their own, whose rounds
// fork; on ("a", "") a run's r is () at once, the one{…} holds that fork,
// and u never comes: stuck.
const nested =
  "b(x: tuple) := { t := x[1]; tuple[t]; z: any; r := for (c: t) { z > 0; c }; for (v: (1,); r = ()) { one{ z > 0 } }; u := for (n: x) { a := for (m: x) { 1 | fail }; 1 }; if (int[u[0]]) then { z = 1 } else { z = 1 }; 1 }; ";
const early =
  "b(x: tuple) := { z: any; r := for (c: x) { z > 0; c }; for (v: (1,); r = ()) { one{ z > 0 } }; ({ z = 1; 1 } | { z = 1; fail }); 1 }; ";

/** Programs verify says nothing of, with how the Machine runs them. */
const saysNothing: readonly {
  readonly name: string;
  readonly source: string;
  readonly runs: readonly (readonly [string, string, readonly string[]])[];
}[] = [
  {
    name: "a filtered for that waits, inside an all",
    source: `f(x: tuple)<decides> := { x[1] = 0; q := all{ (for (c: x; 1 | (c = 1; () + 1)) { c = 1; (1 | 2) }) | 1 }; ${holding} }`,
    runs: [
      ["(0, 0)", "stuck", []],
      ["(1, 0)", "complete", []],
    ],
  },
  {
    name: "a for that waits, inside an all",
    source: `f(x: tuple)<decides> := { x[1] = 0; q := all{ (for (c: x) { if (c = 1) then { 1 | one{ () + 1 } } else { fail | fail } }) | 1 }; ${holding} }`,
    runs: [
      ["(0, 0)", "stuck", []],
      ["(1, 0)", "complete", []],
    ],
  },
  {
    name: "a for stuck only where a call fails, in a filter",
    source: `${d}f(x: tuple)<decides> := { s := for (c: x; if (c = 1) then { q := for (n: x) { d(n) }; ${holding} } else { 1 }) { fail }; s }`,
    runs: [
      ["(1, 0)", "stuck", []],
      ["(0, 1)", "complete", []],
    ],
  },
  {
    name: "a for stuck only where a call fails",
    source: `${d}f(x: tuple)<decides> := { q := for (n: x) { d(n) }; ${holding} }`,
    runs: [["(1,)", "stuck", []]],
  },
  {
    name: "a round stuck only inside such a for",
    source: `${d}f(x: tuple)<decides> := { x[0] = 0; r := for (c: x) { p := for (n: x) { d(n) }; p }; q := r + (1,); ${holding} }`,
    runs: [["(0,)", "stuck", []]],
  },
  {
    name: "a for that waits on what is never bound, which a run over () ends",
    source: `f(x: tuple)<decides> := exists y { r := for (c: x) { y > 0; c }; q := r + (1,); ${holding} }`,
    runs: [
      ["()", "stuck", []],
      ["(1,)", "complete", []],
    ],
  },
  {
    name: "a choice of work before a for that waits, which a binding wakes",
    source:
      "f(x: tuple)<decides> := { q: any; h: any; y: any; for (v: q) { one{ () + 1 } }; for (v: h) { fail | fail }; r := for (c: x; y > 0) { 1 }; q = r + (1,); h = (1,); 1 }",
    runs: [
      ["()", "stuck", []],
      ["(1,)", "complete", []],
    ],
  },
  {
    name: "a choice released while the for's filter is half done",
    source:
      "f(x: tuple)<decides> := { q: any; h: any; y: any; z: any; for (v: q) { one{ () + 1 } }; for (v: h) { fail | fail }; r := for (c: x; y > 0; z > 0) { 1 }; q = r + (1,); h = (1,); y = 1; 1 }",
    runs: [["()", "stuck", []]],
  },
  {
    name: "a call waiting to be taken by its declaration, inside an all",
    source: `g(n: any)<fails>: int := fail; f(x: tuple)<decides> := { q := all{ (one{ () + 1 }; g[x]) | 1 }; ${holding} }`,
    runs: [["()", "stuck", []]],
  },
  {
    name: "a call waiting on its parameter's matches for good, whose body fails",
    source: `nat(n: any) := { n >= 0; n }; g(n: nat)<decides>: int := if (int[n]) then { 1 } else { fail }; f(x: tuple)<decides> := { q := all{ (g[x]; 1) | 1 }; ${holding} }`,
    runs: [["()", "stuck", []]],
  },
  {
    name: "a call waiting to be taken by its declaration, before a failure held by effect order",
    source:
      "g(n: any)<fails>: int := { h: any; h[0]; (fail | fail) }; f(x: int)<decides> := { one{ () + 1 }; g[x]; if (1) then { fail } else { var z := 0; z } }",
    runs: [["0", "stuck", []]],
  },
  {
    name: "an ascription inside a callee, waiting to be skolemised",
    source: `${d}k(n: any)<fails> := { () + 1; :int = fail }; f(x: tuple)<decides> := { x[0] = 0; q := all{ (for (c: x) { if (c = 0) then { k[c] } else { d(c) } }) | 1 }; ${holding} }`,
    runs: [["(0,)", "stuck", []]],
  },
  {
    name: "an ascription of the function's own, waiting to be skolemised",
    source: `t(n: any) := n; f(x: int)<decides> := { q := all{ (one{ () + 1 }; a: t := 1; a > 2) | 1 }; ${holding} }`,
    runs: [["0", "stuck", []]],
  },
  {
    name: "a range discharged on a for that waits (one W loop)",
    source:
      "g(n: int)<succeeds>: ((r: tuple)<decides> => { for (c: r) { if (int[c]) then { () + 1 } else { y: any; y > 0 } }; r }) := (); f(n: int)<fails> := g[n]",
    runs: [["0", "complete", ["()"]]],
  },
  {
    name: "a range discharged on a for whose stuck rounds differ, one inside a for that waits",
    source: `t(r: tuple)<decides> := { r[0] = 0; for (a: r) { a = 0 }; y: any; for (c: r) { if (c = 0) then { for (n: r) { if (n = 0) then { 1 } else { (y > 0) | check<succeeds>{fail} } } } else { one{ check<fails>{1} } } }; r }; ${ranged}`,
    runs: [["0", "complete", ["(0,)"]]],
  },
  {
    name: "that range's guard on its own",
    source:
      "f(r: tuple)<decides> := { r[0] = 0; for (a: r) { a = 0 }; y: any; for (c: r) { if (c = 0) then { for (n: r) { if (n = 0) then { 1 } else { (y > 0) | check<succeeds>{fail} } } } else { one{ check<fails>{1} } } }; r }",
    runs: [["(0,)", "complete", ["(0,)"]]],
  },
  {
    name: "a range discharged on a stuck branch beside a for that waits",
    source: `t(r: tuple)<decides> := { r[0] = 0; all{ () + 1; for (c: r; if (c = 1) then { () + 1 } else { 1 }) { fail } }; r }; ${ranged}`,
    runs: [["0", "complete", ["(0,)"]]],
  },
  {
    name: "a choice that fires beside a for that waits, and binds what it waits on",
    source: `${early}f(x: tuple)<succeeds> := b[x]`,
    runs: [["()", "stuck", []]],
  },
  {
    name: "that choice, where f is declared <fails>",
    source: `${early}f(x: tuple)<fails> := b[x]`,
    runs: [["()", "stuck", []]],
  },
  {
    name: "a range discharged on that choice",
    source: `${early}t(x: tuple)<decides> := { all{ q := all{ b[x] }; ${holding} }; x }; g(n: int)<succeeds>: t := (); f(n: int)<fails> := g[n]`,
    runs: [["0", "complete", ["()"]]],
  },
  {
    name: "a match that fails after the call's body could have bound what it waits on",
    source:
      "t(n: any) := { y: any; for (i: y) { one{ () + 1 } }; (fail | fail); y }; g(v: t)<fails>: int := { v = (1,); 1 }; f(x: int)<decides> := { z: any; one{ z > 0 }; g[x]; z = 1; 1 }",
    runs: [["0", "stuck", []]],
  },
  {
    name: "a body failure beside an ascription that would bind what it waits on",
    source:
      "k(n: any)<fails> := { y: any; for (i: y) { one{ () + 1 } }; (fail | fail); :int = { y = (1,); 1 } }; f(x: int)<decides> := { z: any; one{ z > 0 }; k[x]; z = 1; 1 }",
    runs: [["0", "stuck", []]],
  },
  {
    name: "a round stuck beside an alternative that failed with an approximation unresolved",
    source: `g(n: any)<fails>: int := fail; f(x: tuple)<decides> := { x[0]; r := for (c: x) { { q := all{ (one{ () + 1 }; g[c]) | 1 }; ${holding} } | () + 1 }; (fail | fail) }`,
    runs: [["(0,)", "stuck", []]],
  },
  {
    name: "a call taken by declaration whose body would wait its turn with references",
    source:
      "g(n: any)<fails>: int := if (1) then { fail } else { var z := 0; z }; f(x: int)<fails> := { h: any; h[0]; g[x] }",
    runs: [["0", "stuck", []]],
  },
  {
    name: "a step with references that a declared call's body would hold back",
    source:
      "g(n: any)<fails>: int := { h: any; h[0]; (fail | fail) }; f(x: int)<fails> := { y: any; one{ y > 0 }; g[x]; if (1) then { y = 1 } else { var z := 0; z }; 1 }",
    runs: [["0", "stuck", []]],
  },
  {
    name: "a call taken by declaration whose body may fork, deciding beside a for that waits",
    source:
      "g(n: any)<succeeds>: any := 1 | fail; f(x: tuple)<succeeds> := { z: any; r := for (c: x) { z > 0; c }; for (v: (1,); r = ()) { one{ z > 0 } }; h := g[0]; if (int[h]) then { z = 1 } else { z = 1 }; 1 }",
    runs: [["()", "stuck", []]],
  },
  {
    name: "a fork in a round of a for nested in a round, beside a for that waits",
    source: `${nested}f(x: tuple)<decides> := b[x]`,
    runs: [['("a", "")', "stuck", []]],
  },
  {
    name: "a range discharged on that nested fork",
    source: `${nested}t(x: tuple)<decides> := { tuple[x[1]]; all{ q := all{ b[x] }; ${holding} }; x }; k(n: int)<succeeds>: t := (1, ()); f(n: int)<fails> := k[n]`,
    runs: [["0", "complete", ["(1, ())"]]],
  },
  {
    name: "a for stuck for good beside a cell whose round failed with an approximation unresolved",
    source: `g(n: any)<fails>: int := fail; b(c: any) := { q := all{ (one{ () + 1 }; g[c]) | 1 }; ${holding} }; f(x: tuple)<decides> := { x[0] = 0; r := for (c: x) { if (c = 0) then { () + 1 } else { b[c] | 1 } }; (fail | fail) }`,
    runs: [
      ["(0, 1)", "stuck", []],
      ["(0,)", "complete", []],
    ],
  },
  {
    name: "a for that moves past a choice which binds what it waits on, inside a for's condition",
    // A run over () gives r = () at once, and both alternatives finish:
    // this one costs a proof (docs/verify.md, "What it costs").
    source:
      "f(x: tuple)<succeeds> := { q := for (exists z { r := for (c: x) { z > 0; c }; ({ z = 1; 1 } | { z = 2; 2 }) }) { 1 }; q }",
    runs: [
      ["()", "complete", ["(1, 1)"]],
      ["(0,)", "complete", ["(1, 1)"]],
    ],
  },
];

describe("verify's own approximations are never evidence", () => {
  for (const { name, source, runs } of saysNothing) {
    it(`says nothing of ${name}`, () => {
      const report = verified(source);
      expect([report.verdict, reasons(report)]).toEqual(["inconclusive", ["unresolved"]]);
      for (const [argument, status, answers] of runs) {
        expect(run(source, argument)).toEqual([status, answers]);
      }
    });
  }

  it("keeps a finding of a world that ends before the approximation", () => {
    // Where x[1] is not 0 the world fails before the for: f may fail.
    const source = `f(x: tuple)<succeeds> := { x[1] = 0; q := all{ (for (c: x; 1 | (c = 1; () + 1)) { c = 1; (1 | 2) }) | 1 }; ${holding} }`;
    const report = verified(source);
    expect([report.verdict, reasons(report)]).toEqual(["violated", ["unresolved"]]);
    expect(report.findings.map((finding) => [finding.message, finding.witness])).toEqual([
      ["declared <succeeds>, but this function may fail", "('a', -50)"],
    ]);
    expect(run(source, "('a', -50)")).toEqual(["complete", []]);
  });

  it("keeps a proof where a known item is of a kind stuck in every case", () => {
    // x[0] is a character, on which d(n) is stuck whatever d does, and the
    // integers either give a result or are stuck: q never comes, and
    // (fail | fail) fires, as in a run.
    const source = `${d}f(x: tuple)<decides> := { x[0] = 'a'; q := for (n: x) { d(n) }; ${holding} }`;
    expect(verified(source).verdict).toBe("proved");
    expect(run(source, "('a',)")).toEqual(["complete", []]);
    expect(run(source, "('a', 1)")).toEqual(["complete", []]);
  });

  it("keeps a finding where no item is of a kind whose round waits on an approximation", () => {
    // Every item is 'a': the other cells' g[c] never runs.
    const source =
      "g(n: any)<succeeds>: int := 1; f(x: tuple)<decides> := { for (v: x) { v = 'a' }; x[0]; r := for (c: x) { if (c = 'a') then { one{ ord(0) } } else { one{ () + 1 }; g[c] } }; r }";
    const report = verified(source);
    expect(report.verdict).toBe("stuck");
    expect(report.findings.map((finding) => finding.witness)).toEqual(['"a"']);
    expect(run(source, '"a"')).toEqual(["stuck", []]);
  });

  it("gives up on a for whose rounds may use references, which a run orders", () => {
    // On (1, 0) the 1's h[0] holds the 0's if back: stuck. On (0, 0) it fails.
    const source =
      "f(x: tuple)<decides> := { x[1] = 0; for (c: x) { if (c = 0) then { if (1) then { fail } else { var z := 0; z } } else { h: any; h[0] } } }";
    const report = verified(source);
    expect([report.verdict, reasons(report)]).toEqual([
      "inconclusive",
      [
        "Verify does not model this for over x, a tuple of unknown length: its body may use references, which a run orders across its rounds.",
      ],
    ]);
    expect(run(source, "(1, 0)")).toEqual(["stuck", []]);
    expect(run(source, "(0, 0)")).toEqual(["complete", []]);
  });

  it("confirms a for's stuck finding only by a run stuck inside that for", () => {
    // On (0,) d[1] returns, the for never starts, and the run is stuck at
    // the last addition only.
    const source =
      "d(n: int)<decides>: int := n; f(x: tuple)<decides> := { for (a: x) { int[a] }; x[0]; if (d[1]) then { 1 } else { q := for (c: x) { if (c = 0) then { ord(0) } else { () + 2 } }; q }; () + 1 }";
    const report = verified(source);
    expect(report.findings.map((finding) => [finding.message, finding.witness])).toEqual([
      [
        "declared <decides>, but this function may get stuck: + adds two integers or appends two tuples, not one of each.",
        "(0,)",
      ],
      [
        "declared <decides>, but this function may get stuck (no example found): for is stuck: some item of x is an integer, on which its body is stuck. + adds two integers or appends two tuples, not one of each.",
        null,
      ],
    ]);
    expect(run(source, "(0,)")).toEqual(["stuck", []]);
  });

  it("confirms a for's stuck finding only by its rounds' own work", () => {
    // On (0,) d[1] returns: q stays unbound, no round starts, and the run
    // waits on the generator and in the last one{…}, beside the for.
    const generator =
      "h(n: any) := n + 1; d(n: int)<decides>: int := n; f(x: tuple)<decides> := { x[0] = 0; q: any; if (d[1]) then { 1 } else { q = x }; r := for (c: q) { if (c = 0) then { h[()] } else { ord(0) } }; one{ h[()] } }";
    expect(
      verified(generator).findings.map((finding) => [finding.message, finding.witness]),
    ).toEqual([
      [
        "declared <decides>, but this function may get stuck: Application waits for its function or tuple. + adds two integers or appends two tuples, not one of each.",
        "(0,)",
      ],
      [
        "declared <decides>, but this function may get stuck (no example found): for is stuck: some item of x is an integer, a character, a tuple, a function or a reference, on which its body is stuck. + adds two integers or appends two tuples, not one of each.",
        null,
      ],
    ]);
    expect(run(generator, "(0,)")).toEqual(["stuck", []]);
    // Rounds that agree: ord(0) still stands for the for, which a run on
    // (0,) never starts.
    const agreeing =
      "d(n: int)<decides>: int := n; f(x: tuple)<decides> := { x[0]; if (d[1]) then { 1 } else { r := for (c: x) { ord(0) }; r }; () + 1 }";
    expect(
      verified(agreeing).findings.map((finding) => [finding.message, finding.witness]),
    ).toEqual([
      [
        "declared <decides>, but this function may get stuck: + adds two integers or appends two tuples, not one of each.",
        "(0,)",
      ],
      [
        "declared <decides>, but this function may get stuck (no example found): ord only accepts characters, not integers. + adds two integers or appends two tuples, not one of each.",
        null,
      ],
    ]);
    expect(run(agreeing, "(0,)")).toEqual(["stuck", []]);
  });

  it("confirms a finding by a run that waits both beside and inside a search", () => {
    // On (0,) the run waits at () + 1 in r's round and at () + 2 inside s's one{…}.
    const source =
      "f(x: tuple)<decides> := { for (a: x) { a = 0 }; x[0]; r := for (c: x) { if (c = 0) then { () + 1 } else { ord(1) } }; s := for (c: x) { if (c = 0) then { one{ () + 2 } } else { one{ ord(3) } } }; 1 }";
    expect(verified(source).findings.map((finding) => [finding.message, finding.witness])).toEqual([
      [
        "declared <decides>, but this function may get stuck: for is stuck: some item of x is an integer, on which its body is stuck.",
        "(0,)",
      ],
    ]);
    expect(run(source, "(0,)")).toEqual(["stuck", []]);
  });

  it("marks no reference step before it is reached", () => {
    // z = 1 ends the for before the if, the step with references, starts.
    const source =
      "f(x: tuple)<succeeds> := { z: any; r := for (c: x) { z > 0; c }; z = 1; if (1) then { r } else { var h := 0; h } }";
    expect(verified(source).verdict).toBe("proved");
    expect(run(source, "()")).toEqual(["complete", ["()"]]);
    expect(run(source, "(0,)")).toEqual(["complete", ["(0,)"]]);
  });

  it("takes no mark from a fork in a round of a cell no item lies in", () => {
    const source =
      "f(x: tuple)<decides> := { for (a: x) { a = 0 }; z: any; r := for (c: x) { z > 0; c }; q := for (c: x) { if (c = 0) then { 1 } else { 1 | fail } }; z = 1; r }";
    expect(verified(source).verdict).toBe("proved");
    expect(run(source, "(0,)")).toEqual(["complete", ["(0,)"]]);
    expect(run(source, "(1,)")).toEqual(["complete", []]);
  });

  it("takes no taint into a discharge from a round of a cell no item lies in", () => {
    const source =
      "d(n: int)<decides>: int := n; g(n: any)<succeeds>: int := 1; f(x: tuple)<decides> := { for (a: x) { a = 0 }; x[0]; r := for (c: x) { if (c = 0) then { c } else { d[c]; one{ ord(0) }; g[c] } }; r }";
    expect(verified(source).verdict).toBe("proved");
    expect(run(source, "(0,)")).toEqual(["complete", ["(0,)"]]);
    expect(run(source, "(1,)")).toEqual(["complete", []]);
    expect(run(source, "()")).toEqual(["complete", []]);
  });

  it("takes no taint from a round of a cell no item lies in", () => {
    // Every item is 0: the other cells' g[c] never runs.
    const source =
      "g(n: any)<succeeds>: int := 1; f(x: tuple)<decides> := { for (a: x) { a = 0 }; x[0]; r := for (c: x) { if (c = 0) then { c } else { one{ ord(0) }; g[c] } }; r }";
    expect(verified(source).verdict).toBe("proved");
    expect(run(source, "(0,)")).toEqual(["complete", ["(0,)"]]);
    expect(run(source, "(1,)")).toEqual(["complete", []]);
    expect(run(source, "()")).toEqual(["complete", []]);
  });

  it("lets two fors waiting on the same unknown go on once it is bound", () => {
    const source =
      "f(x: tuple)<succeeds> := { y: any; r := for (a: x) { one{ y > 0 }; a }; for (b: x) { one{ y > 0 }; b }; y = 1; r }";
    expect(verified(source).verdict).toBe("proved");
    expect(run(source, "(1, 0)")).toEqual(["complete", ["(1, 0)"]]);
  });
});
