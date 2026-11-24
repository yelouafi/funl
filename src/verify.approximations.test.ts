import { describe, expect, it } from "vite-plus/test";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";
import { d, holding, saysNothing } from "./testing/approximations.corpus.ts";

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
  const { report, mismatches, cut } = replay(source, "f");
  expect(mismatches).toEqual([]);
  expect(cut).toEqual([]);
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

  it("says nothing past a binding that releases a for verify stands in for (rule D)", () => {
    // z = 1 ends the for before the if, the step with references, starts;
    // but z = 1 is itself a step taken while the for waits, which is in
    // doubt: a cost of rule D.
    const source =
      "f(x: tuple)<succeeds> := { z: any; r := for (c: x) { z > 0; c }; z = 1; if (1) then { r } else { var h := 0; h } }";
    expect(reasons(verified(source))).toEqual(["unresolved"]);
    expect(run(source, "()")).toEqual(["complete", ["()"]]);
    expect(run(source, "(0,)")).toEqual(["complete", ["(0,)"]]);
  });

  it("says nothing past a for that waits, even where its forks lie in no item's cell", () => {
    // The second for steps while the first waits on z (rule D), whatever
    // cell its fork is in.
    const source =
      "f(x: tuple)<decides> := { for (a: x) { a = 0 }; z: any; r := for (c: x) { z > 0; c }; q := for (c: x) { if (c = 0) then { 1 } else { 1 | fail } }; z = 1; r }";
    expect(reasons(verified(source))).toEqual(["unresolved"]);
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

  it("says nothing of two fors waiting on the same unknown once it is bound (rule D)", () => {
    const source =
      "f(x: tuple)<succeeds> := { y: any; r := for (a: x) { one{ y > 0 }; a }; for (b: x) { one{ y > 0 }; b }; y = 1; r }";
    expect(reasons(verified(source))).toEqual(["unresolved"]);
    expect(run(source, "(1, 0)")).toEqual(["complete", ["(1, 0)"]]);
  });
});
