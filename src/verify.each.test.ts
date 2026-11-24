import { describe, expect, it } from "vite-plus/test";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";
import { verifyingMachine } from "./verify.ts";

/*
 * A for over a tuple of unknown length, checked once per item kind
 * (docs/verify.md, "A for over a tuple of unknown length"; src/each.ts).
 * Each program defines f; `checked` verifies it and holds it to both
 * oracles: every finished world is replayed on its witnesses, and a proved
 * function keeps its effect over the grid.
 *
 * A for in a function's tail is matched against the function's result
 * (MFor); most fors here are bound to a name first, and the tail form is
 * tested on its own.
 */
function checked(definitions: string, unreplayed: readonly string[] = []) {
  const { report, mismatches, skipped, cut } = replay(definitions, "f");
  expect(mismatches).toEqual([]);
  expect(cut).toEqual([]);
  expect(skipped.map((world) => world.reason)).toEqual(unreplayed);
  expect(grid(definitions, "f").violations).toEqual([]);
  return report;
}

/** Replay's reason for a world that ends with verify's own approximation unresolved. */
const UNRESOLVED = "it ends with an approximation of verify's own unresolved";

/** The finding's condition and example, for each finding. */
function shown(report: ReturnType<typeof checked>) {
  return report.findings.map((finding) => [finding.message, finding.condition, finding.witness]);
}

function reasons(report: ReturnType<typeof checked>) {
  return report.inconclusive.map((reason) =>
    reason.kind === "abandoned" ? reason.message : reason.kind,
  );
}

/** The answers of a program that runs to completion. */
function answers(source: string): readonly string[] {
  const result = new Machine(parse(source)).run(20_000);
  expect(result.status).toBe("complete");
  return result.answers.map((answer) => answer.text);
}

describe("verify of a for over a tuple of unknown length", () => {
  it("proves a for that checks every item, and keeps the tuple as it is", () => {
    const report = checked("f(x: tuple)<decides> := { for (c: x) { int[c] }; x }");
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a tuple", "every item of x is an integer"],
      ["x is a tuple", "some item of x is not an integer"],
      ["x is not a tuple"],
    ]);
  });

  it("finds an item the body fails on", () => {
    const report = checked("f(x: tuple)<succeeds> := { r := for (c: x) { int[c] }; r }");
    expect(shown(report)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "some item of x is not an integer"],
        "((),)",
      ],
    ]);
    expect(answers("f(x: tuple) := { r := for (c: x) { int[c] }; r }; all{f[((),)]}")).toEqual([
      "()",
    ]);
  });

  it("proves a for over a string that checks characters", () => {
    const report = checked("f(s: string)<succeeds> := { r := for (c: s) { char[c] }; r }");
    expect(report.verdict).toBe("proved");
    // Every item is a character already: one round, and no question.
    expect(report.worlds[0]?.assumptions).toEqual([
      "s is a tuple",
      "every item of s is a character",
    ]);
  });

  it("gives a tuple as long as x where each body computes a value", () => {
    const report = checked(
      "f(x: tuple)<decides> := { for (c: x) { int[c] }; r := for (c: x) { c + 1 }; r }",
    );
    expect(report.verdict).toBe("proved");
    // The result shares x's length: indexing it asks about that length.
    const read = checked(
      "f(x: tuple)<decides>: int := { for (c: x) { int[c] }; r := for (c: x) { c + 1 }; r[0] }",
    );
    expect(read.verdict).toBe("proved");
    expect(read.worlds[0]?.assumptions).toEqual([
      "x is a tuple",
      "every item of x is an integer",
      "0 < length(x)",
    ]);
    const succeeds = checked(
      "f(x: tuple)<succeeds> := { for (c: x) { int[c] }; r := for (c: x) { c + 1 }; r[0] }",
    );
    expect(shown(succeeds)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "every item of x is an integer", "length(x) <= 0"],
        "()",
      ],
    ]);
  });

  it("matches the result against a tuple through the shared length", () => {
    const report = checked(
      "f(x: tuple)<decides> := { for (c: x) { int[c] }; r := for (c: x) { c + 1 }; a: any; b: any; r = (a, b); a }",
    );
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => [world.assumptions.at(-1), world.witness])).toEqual([
      ["for(x) is a tuple of 2", "(0, 0)"],
      ["for(x) is not a tuple of 2", "()"],
      ["some item of x is not an integer", "((),)"],
      ["x is not a tuple", "0"],
    ]);
  });

  it("fails on every item where the body always fails: succeeds only on ()", () => {
    const report = checked("f(x: tuple)<succeeds> := { r := for (c: x) { fail }; r }");
    expect(report.worlds.map((world) => [world.assumptions, world.status])).toEqual([
      [["x is a tuple", "x is empty"], "succeeded"],
      [["x is a tuple", "x is not empty"], "error"],
      [["x is not a tuple"], "failed"],
    ]);
    expect(shown(report)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "x is not empty"],
        "(0,)",
      ],
    ]);
    expect(checked("f(x: tuple)<decides> := { r := for (c: x) { fail }; r }").verdict).toBe(
      "proved",
    );
  });

  it("gives x itself where each round gives its item, and a tuple summary otherwise", () => {
    expect(checked("f(x: tuple)<decides> := { r := for (c: x) { c }; r = x; 1 }").verdict).toBe(
      "proved",
    );
    expect(checked("f(x: tuple)<decides> := { r := for (c: x) { (c, 1) }; r }").verdict).toBe(
      "proved",
    );
    expect(checked("f(x: tuple, y: int)<decides> := { r := for (c: x) { y }; r }").verdict).toBe(
      "proved",
    );
  });

  it("reads the items read before the for kind by kind", () => {
    const report = checked(
      "f(x: tuple)<decides> := { a := x[0]; int[a]; r := for (c: x) { int[c] }; r }",
    );
    expect(report.verdict).toBe("proved");
    expect(report.worlds[0]?.assumptions).toEqual([
      "x is a tuple",
      "0 < length(x)",
      "x.0 is an integer",
      "every item of x is an integer",
    ]);
    // A known item of a kind whose round fails fails the for, with no every-item question.
    const failing = checked(
      "f(x: tuple)<succeeds> := { a := x[0]; tuple[a]; r := for (c: x) { int[c] }; r }",
    );
    expect(failing.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a tuple", "0 < length(x)", "x.0 is a tuple"],
      ["x is a tuple", "0 < length(x)", "x.0 is not a tuple"],
      ["x is a tuple", "length(x) <= 0"],
      ["x is not a tuple"],
    ]);
  });

  it("splits the world on a question about the world outside the body", () => {
    const report = checked("f(x: tuple, y: int)<decides> := { r := for (c: x) { y > 0 }; r }");
    expect(report.verdict).toBe("proved");
    expect(report.worlds.slice(0, 3).map((world) => world.assumptions.slice(3))).toEqual([
      ["0 < y"],
      ["y <= 0", "x is empty"],
      ["y <= 0", "x is not empty"],
    ]);
  });

  it("waits for an outer variable the program binds later", () => {
    // Binding y is a step taken while the for waits on it, which verify
    // stands in for: the world says nothing (rule D, docs/verify.md). A
    // run over () and one over (1,) both give 1.
    const bound = "f(x: tuple)<decides> := { exists y { for (c: x) { y > 0 }; y = 1; 1 } }";
    expect(reasons(checked(bound, [UNRESOLVED]))).toEqual(["unresolved"]);
    expect(answers(`${bound}; f[()]`)).toEqual(["1"]);
    expect(answers(`${bound}; f[(1,)]`)).toEqual(["1"]);
    // Never bound: a run over () is not stuck, one over items is.
    const report = checked("f(x: tuple)<decides> := { exists y { for (c: x) { y > 0 }; 1 } }", [
      "it waits on a for checked per item kind",
    ]);
    expect(report.verdict).toBe("inconclusive");
    expect(reasons(report)).toEqual(["for-waits"]);
  });

  it("keeps the order of choices around the for", () => {
    expect(
      checked(
        "f(x: tuple)<decides> := { exists y { z := if (y > 0) then { 1 } else { 2 }; for (c: x) { int[c] }; y = 1; z } }",
      ).verdict,
    ).toBe("proved");
    const twice = checked(
      "f(x: tuple)<decides> := { exists y { z := (y | 2); for (c: x) { int[c] }; y = 1; z } }",
    );
    expect(shown(twice)).toEqual([
      [
        "declared <decides>, but this function may give several results",
        ["x is a tuple", "every item of x is an integer"],
        "()",
      ],
    ]);
  });
});

describe("verify of a for over a tuple of unknown length: one value per item", () => {
  it("keeps a constant result exactly, for a finding with an example", () => {
    const report = checked(
      "f(x: tuple, y: int)<succeeds> := { r := for (c: x) { 1 }; if (r[0] > y) then { fail } else { 1 } }",
    );
    expect(shown(report)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "0 < length(x)", "y < 1"],
        '("a", 0)',
      ],
    ]);
    // Never 2: no world asks it, every item is 1.
    expect(
      checked(
        "f(x: tuple)<succeeds> := { r := for (c: x) { 1 }; if (r[0] = 2) then { fail } else { 1 } }",
      ).verdict,
    ).toBe("proved");
  });

  it("matches a tuple of one character against strings", () => {
    expect(
      checked(
        "f(s: string)<succeeds> := { r := for (c: s) { 'x' }; if (r = \"xy\") then { fail } else { 1 } }",
      ).verdict,
    ).toBe("proved");
    // "xx" means s has two items.
    const two = checked(
      "f(s: string)<decides> := { r := for (c: s) { 'x' }; r = \"xx\"; s = (); 1 }",
    );
    expect(two.verdict).toBe("proved");
    expect(two.worlds.every((world) => world.status !== "succeeded")).toBe(true);
  });

  it("asks string of a tuple of one value: its kind, unless it is empty", () => {
    expect(checked("f(x: tuple)<succeeds> := { r := for (c: x) { 'x' }; string[r] }").verdict).toBe(
      "proved",
    );
    const ints = checked("f(x: tuple)<succeeds> := { r := for (c: x) { 1 }; string[r] }");
    expect(shown(ints)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "for(x) is not a tuple of 0"],
        '"a"',
      ],
    ]);
  });

  it("reads an append of a tuple of one value on both sides of its boundary", () => {
    expect(
      checked("f(x: tuple)<decides> := { r := for (c: x) { 1 }; q := r + x; q[0] }").verdict,
    ).toBe("proved");
    expect(
      checked(
        "f(x: tuple)<decides>: int := { r := for (c: x) { 1 }; q := r + x; a := q[1]; int[a] }",
      ).verdict,
    ).toBe("proved");
  });

  it("keeps a value from outside the for, or one computed from it", () => {
    for (const source of [
      "f(x: tuple, y: int)<decides> := { r := for (c: x) { y }; a := r[0]; a = y; a }",
      "f(x: tuple, y: int)<decides> := { r := for (c: x) { y + 1 }; a := r[0]; a > y; a }",
      "f(x: tuple, y: int)<decides> := { r := for (c: x) { (y, 1) }; a := r[0]; a = (y, 1); 1 }",
    ]) {
      expect(checked(source).verdict).toBe("proved");
    }
    const after = checked(
      "f(x: tuple, y: int)<succeeds> := { r := for (c: x) { y + 1 }; if (r[0] > y) then { 1 } else { fail } }",
    );
    expect(shown(after)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "length(x) <= 0"],
        "((), 0)",
      ],
    ]);
  });

  it("summarises different values per kind as before", () => {
    // An integer round gives (1,), any other (): a summary.
    const report = checked(
      "f(x: tuple)<succeeds> := { r := for (c: x) { all{ int[c]; 1 } }; if (r[0] = (1,)) then { fail } else { 1 } }",
      Array.from(
        { length: 4 },
        () => "its path asks about an item of a for's tuple, of which only the kinds are kept",
      ),
    );
    expect(shown(report).map(([, , example]) => example)).toEqual(["(0,)"]);
  });

  it("gives a tail for's one value to a caller reading it", () => {
    expect(
      checked(
        "g(x: tuple)<decides> := { for (c: x) { int[c]; 1 } }; f(x: tuple)<decides> := { r := g[x]; r[0] }",
      ).verdict,
    ).toBe("proved");
  });
});

describe("verify of an all over a tuple of unknown length (a tail for of a name)", () => {
  it("gives the tuple itself for its items in order", () => {
    expect(checked("f(x: tuple)<succeeds> := { for (c: x) { c } }").verdict).toBe("proved");
    expect(checked("f(s: string)<succeeds>: string := { for (c: s) { c } }").verdict).toBe(
      "proved",
    );
    expect(checked("f(x: tuple)<decides> := { r := all{ c: x; c }; r = x; 1 }").verdict).toBe(
      "proved",
    );
    expect(
      checked("f(p: tuple, q: tuple)<succeeds> := { x := p + q; r := all{ c: x; c }; r = x; 1 }")
        .verdict,
    ).toBe("proved");
  });

  it("gives one value per item for a name known before", () => {
    expect(checked("f(x: tuple, y: int)<decides> := { for (c: x) { y } }").verdict).toBe("proved");
    expect(
      checked(
        "f(x: tuple, y: int)<succeeds> := { r := all{ c: x; y }; if (r[0] > y) then { fail } else { 1 } }",
      ).verdict,
    ).toBe("proved");
  });

  it("is stuck over a value that is neither a tuple nor a function", () => {
    const report = checked("f(x: any)<decides> := { for (c: x) { c } }");
    expect(report.verdict).toBe("stuck");
    expect(shown(report).map(([, condition, example]) => [condition, example])).toEqual([
      [["x is not a tuple", "x is not a function"], "0"],
    ]);
  });

  it("runs as before for a name unknown when the all starts", () => {
    expect(
      checked("f(x: tuple)<decides> := { exists y { r := all{ c: x; y }; y = 1; r } }").verdict,
    ).toBe("inconclusive");
    expect(checked("f(x: tuple)<decides> := { exists y { for (c: x) { y } } }").verdict).toBe(
      "inconclusive",
    );
  });
});

describe("verify of a for over a tuple of unknown length: a body that may choose", () => {
  it("checks a body with an if, a call or a choice per item kind", () => {
    expect(
      checked(
        "f(x: tuple)<decides> := { r := for (c: x) { if (int[c]) then { c } else { 0 } }; r }",
      ).verdict,
    ).toBe("proved");
    const isInt = "isInt(v: any)<decides> := int[v]; ";
    expect(
      checked(`${isInt}f(x: tuple)<decides> := { r := for (c: x) { isInt[c] }; r }`).verdict,
    ).toBe("proved");
    const succeeds = checked(
      `${isInt}f(x: tuple)<succeeds> := { r := for (c: x) { isInt[c] }; r }`,
    );
    expect(shown(succeeds)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "some item of x is not an integer"],
        "((),)",
      ],
    ]);
    const either = checked("f(x: tuple)<decides> := { r := for (c: x) { (int[c] | char[c]) }; r }");
    expect(either.verdict).toBe("proved");
    expect(either.worlds.map((world) => world.assumptions.at(-1))).toEqual([
      "every item of x is an integer or a character",
      "some item of x is neither an integer nor a character",
      "x is not a tuple",
    ]);
  });

  it("checks a choosing body inside all, one and if, and in a function's tail", () => {
    for (const source of [
      "f(x: tuple)<decides> := { r := for (c: x) { one{ (int[c] | 0) } }; r }",
      "f(x: tuple)<decides> := { r := for (c: x) { all{ (c | 0) } }; r }",
      "f(x: tuple)<decides> := { for (c: x) { if (int[c]) then { c } else { 0 } } }",
      "f(x: tuple)<decides> := { for (c: x) { (int[c] | char[c]) } }",
    ]) {
      expect(checked(source).verdict).toBe("proved");
    }
    // A round's if waits for an outer unknown the program binds later: the
    // binding is a step taken while the for waits, and says nothing (rule D).
    const later =
      "f(x: tuple)<decides> := { exists y { r := for (c: x) { if (y > 0) then { c } else { 0 } }; y = 1; r } }";
    expect(reasons(checked(later, [UNRESOLVED]))).toEqual(["unresolved"]);
    expect(answers(`${later}; f[(1, 'a')]`)).toEqual(["(1, 'a')"]);
  });

  it("keeps the order of choices: a choice around the for counts", () => {
    for (const source of [
      "f(x: tuple)<decides> := { z := (1 | 2); r := for (c: x) { (int[c] | char[c]) }; z }",
      "f(x: tuple)<decides> := { r := for (c: x) { (int[c] | char[c]) }; z := (1 | 2); z }",
    ]) {
      expect(shown(checked(source)).map(([message]) => message)).toEqual([
        "declared <decides>, but this function may give several results",
      ]);
    }
  });

  const waits = "it waits on a for checked per item kind";
  const saysNothing = (source: string) => {
    const report = checked(source, [waits]);
    expect(report.verdict).toBe("inconclusive");
    expect(report.inconclusive.map((reason) => reason.kind)).toEqual(["for-waits"]);
    expect(report.findings).toEqual([]);
  };

  it("starts its rounds only where a choice could fire (rule 1)", () => {
    // The for waits behind the if, which waits for y, which waits for the
    // for: a run over () is not stuck, so the world says nothing.
    saysNothing(
      "f(x: tuple)<decides> := { exists y { if (y > 0) then { 1 } else { 2 }; r := for (c: x) { (c | c) }; y = r[0]; r } }",
    );
  });

  it("holds later choices back until it ends (rule 2)", () => {
    // A round waits for y, and the choice binding it waits for the for.
    saysNothing(
      "f(x: tuple)<decides> := { exists y { r := for (c: x) { if (y > 0) then { c } else { 0 } }; y = (1 | 2); r } }",
    );
  });

  it("lets later choices fire once it is stuck, unless a stuck round may still choose", () => {
    // `c + 'a'` is stuck, choice-free: in a run (1 | 2) fires, and y = 3 fails.
    expect(
      checked(
        "f(x: tuple)<decides> := { r := for (c: x) { if (int[c]) then { 1 } else { 2 }; c + 'a' }; y := (1 | 2); y = 3; 1 }",
      ).verdict,
    ).toBe("proved");
    // A one{…} left waiting may still choose: (1 | 2) waits behind it, stuck.
    const one = checked(
      "f(x: tuple)<decides> := { r := for (c: x) { one{ c + 1 } }; y := (1 | 2); y = 3; 1 }",
    );
    expect(one.verdict).toBe("stuck");
    expect(shown(one).map(([, condition, example]) => [condition, example])).toEqual([
      [["x is a tuple", "some item of x is not an integer"], "((),)"],
    ]);
  });

  it("says nothing where the stuck kinds differ in whether they may still choose", () => {
    // f[('a',)] fails in a run: c + 1 is stuck, choice-free, and y = 3 fails.
    // With an integer item the one{…} waits, holding (1 | 2) back: stuck.
    saysNothing(
      "f(x: tuple)<decides> := { r := for (c: x) { if (int[c]) then { one{ c + 'a' } } else { c + 1 } }; y := (1 | 2); y = 3; 1 }",
    );
  });

  it("does not let a failing item beat a stuck one that may still choose", () => {
    // On (1, f) the int round's one{…} waits, and holds back the choice in
    // the function's round, which would fail: the run is stuck. On (f, 1) it
    // fails. The world says nothing.
    const report = checked(
      "f(x: tuple)<decides> := { r := for (c: x) { (int[c]; one{ c + 'a' }) | (tuple[c]; 0) }; 1 }",
      [waits],
    );
    expect(report.inconclusive.map((reason) => reason.kind)).toEqual(["for-waits"]);
  });

  it("gives up on a kind whose body gives several results, in that world only", () => {
    const several =
      "Verify does not model this for over x, a tuple of unknown length: its body gives several results, or a result beside a stuck alternative, on an item of x that is a character.";
    // A result beside a stuck alternative: a one{…} or an if around the for takes the result.
    for (const source of [
      "f(x: tuple)<decides> := { r := for (c: x) { ((char[c]; c + 1) | 0) }; r }",
      "f(x: tuple)<decides> := { r := one{ for (c: x) { ((char[c]; c + 1) | 0) } }; r }",
      "f(x: tuple)<decides> := { r := all{ for (c: x) { ((char[c]; c + 1) | 0) } }; r }",
      "f(x: tuple)<decides> := { if (r := for (c: x) { ((char[c]; c + 1) | 0) }) then { 1 } else { 2 } }",
    ]) {
      const report = checked(source);
      expect(report.verdict).toBe("inconclusive");
      expect(reasons(report)).toEqual([several]);
      expect(report.findings).toEqual([]);
      // The other worlds keep their witnesses.
      expect(report.worlds[0]?.witness).toBe("()");
    }
    const twice = checked("f(x: tuple)<decides> := { r := for (c: x) { (c | 0) }; r }");
    expect(twice.worlds.map((world) => [world.assumptions.at(-1), world.status])).toEqual([
      ["x is empty", "succeeded"],
      ["x is not empty", "pruned"],
      ["x is not a tuple", "failed"],
    ]);
  });

  it("takes a call by declaration in a round (cases of the round)", () => {
    expect(
      checked(
        "g(n: int)<decides>: int := n; f(x: tuple)<decides> := { r := for (c: x) { g[c] }; r }",
        Array.from({ length: 3 }, () => "its path takes a call by its declaration"),
      ).verdict,
    ).toBe("proved");
  });
});

describe("verify of a for over a tuple of unknown length: calls taken by declaration", () => {
  const byDeclaration = "its path takes a call by its declaration";
  const d = "d(c: char)<decides>: char := ((c = '0') | (c = '1')); ";

  it("proves a for whose rounds take a <decides> call, relative to it", () => {
    const source = `${d}f(s: string)<decides> := { r := for (c: s) { d[c] }; r }`;
    const report = checked(source, [byDeclaration, byDeclaration]);
    expect(report.verdict).toBe("proved");
    expect(report.relies.map((lambda) => lambda === report.lambda)).toEqual([false]);
    expect(report.worlds.map((world) => [world.assumptions.slice(2), world.status])).toEqual([
      [["the calls d[c] fail the body on no item of s"], "succeeded"],
      // "Some call fails" is not the empty string: that world is discharged.
      [["the calls d[c] fail the body on some item of s", "s is empty"], "pruned"],
      [["the calls d[c] fail the body on some item of s", "s is not empty"], "failed"],
      [[], "failed"],
      [[], "failed"],
    ]);
    expect(answers(`${d}f(s: string) := { r := for (c: s) { d[c] }; r }; all{ f["01"] }`)).toEqual([
      '("01",)',
    ]);
    expect(answers(`${d}f(s: string) := { r := for (c: s) { d[c] }; r }; all{ f["0a"] }`)).toEqual([
      "()",
    ]);
    expect(
      grid(source, "f", ['""', '"0"', '"01"', '"0a"', "('0', 1)", "(1, '0')"]).violations,
    ).toEqual([]);
  });

  it("finds a for that may fail where a call may", () => {
    const report = checked(`${d}f(s: string)<succeeds> := { r := for (c: s) { d[c] }; r }`, [
      byDeclaration,
      byDeclaration,
    ]);
    expect(shown(report).map(([message, condition]) => [message, condition])).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["the calls d[c] fail the body on some item of s", "s is not empty"],
      ],
    ]);
  });

  it("splits a tuple's items on their kind, then on whether the calls fail the body", () => {
    const report = checked(`${d}f(x: tuple)<decides> := { r := for (c: x) { d[c] }; r }`, [
      byDeclaration,
      byDeclaration,
      byDeclaration,
    ]);
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => [world.assumptions.slice(1), world.status])).toEqual([
      [
        ["every item of x is a character", "the calls d[c] fail the body on no item of x"],
        "succeeded",
      ],
      [
        [
          "every item of x is a character",
          "the calls d[c] fail the body on some item of x",
          "x is empty",
        ],
        "pruned",
      ],
      [
        [
          "every item of x is a character",
          "the calls d[c] fail the body on some item of x",
          "x is not empty",
        ],
        "failed",
      ],
      [["some item of x is not a character"], "failed"],
      [[], "failed"],
    ]);
  });

  it("takes a <succeeds> call with a built-in range as one result of that kind", () => {
    const source =
      "g(n: int)<succeeds>: int := n + 1; f(x: tuple)<succeeds> := { for (c: x) { int[c] }; r := for (c: x) { g[c] }; a := for (e: r) { int[e] }; 1 }";
    expect(
      checked(source.replace("<succeeds> := { for", "<decides> := { for"), [byDeclaration]).verdict,
    ).toBe("proved");
    expect(grid(source, "f", ["()", "(1, 2)"]).violations).toEqual([]);
  });

  it("reads a string range's result afterwards, and a tail for", () => {
    expect(
      checked(
        'w(c: char)<decides>: string := "ab"; f(s: string)<decides> := { r := for (c: s) { w[c] }; r[0] }',
        [byDeclaration, byDeclaration, byDeclaration],
      ).verdict,
    ).toBe("proved");
    expect(
      checked(`${d}f(s: string)<decides> := { for (c: s) { d[c] } }`, [
        byDeclaration,
        byDeclaration,
      ]).verdict,
    ).toBe("proved");
  });

  it("takes two calls in one body, a recursive one, and one beside a choice around the for", () => {
    expect(
      checked(`${d}f(s: string)<decides> := { r := for (c: s) { (d[c], d[c]) }; r }`, [
        byDeclaration,
        byDeclaration,
      ]).verdict,
    ).toBe("proved");
    expect(
      checked(
        "f(x: tuple)<decides>: tuple := { for (c: x) { int[c] }; r := for (c: x) { (c, f[()]) }; r }",
        [byDeclaration, byDeclaration],
      ).verdict,
    ).toBe("proved");
    const twice = checked(
      `${d}f(x: tuple)<decides> := { r := for (c: x) { d[c] }; z := (1 | 2); r }`,
      [byDeclaration, byDeclaration, byDeclaration],
    );
    expect(shown(twice).map(([message]) => message)).toEqual([
      "declared <decides>, but this function may give several results",
    ]);
  });

  it("stays relative to a callee that breaks its declaration", () => {
    const broken = "d(c: char)<succeeds>: char := ((c = '0') | (c = '1')); ";
    const report = checked(`${broken}f(s: string)<succeeds> := { r := for (c: s) { d[c] }; r }`, [
      byDeclaration,
    ]);
    expect(report.verdict).toBe("proved");
    expect(report.relies.length).toBe(1);
  });

  it("gives up where a round asks about the result, or the range is a user's type", () => {
    const made = (question: string) =>
      `Verify does not model this for over a tuple of unknown length: its body asks about a value made inside the for (${question}).`;
    expect(
      reasons(
        checked(`${d}f(s: string)<decides> := { r := for (c: s) { e := d[c]; e = '0' }; r }`),
      ),
    ).toEqual([made("d[c] = '0'")]);
    expect(
      reasons(
        checked(
          "n(k: any) := { k >= 0; k }; g(c: int)<decides>: n := { c >= 0; c }; f(x: tuple)<decides> := { for (c: x) { int[c] }; r := for (c: x) { g[c] }; r }",
        ),
      ),
    ).toEqual([made("g[c] is an integer")]);
  });

  it("narrows a string range's result to a tuple of characters", () => {
    expect(
      checked(
        "w(c: char)<succeeds>: string := (c, c); f(s: string)<succeeds> := { r := for (c: s) { p := w(c); string[p] }; 1 }",
        [byDeclaration],
      ).verdict,
    ).toBe("proved");
  });

  it("classes a round over every way its calls may go, splitting only the call's branch", () => {
    const e = "e(c: char)<decides>: char := (c = 'a'); ";
    // Both alternatives may return on one item: several results, not modelled.
    const both = checked(
      `${d}${e}f(s: string)<decides> := { r := for (c: s) { (d[c] | e[c]) }; r }`,
      [byDeclaration, byDeclaration],
    );
    expect(reasons(both)).toEqual([
      "Verify does not model this for over s, a tuple of unknown length: its body gives several results, or a result beside a stuck alternative, on an item of s that is a character.",
    ]);
    expect(
      checked(`${d}${e}f(s: string)<decides> := { r := for (c: s) { one{ d[c] | e[c] } }; r }`, [
        byDeclaration,
        byDeclaration,
      ]).verdict,
    ).toBe("proved");
  });

  it("takes no answer an enclosing round split on for a case of a nested for's round", () => {
    // The inner for's rounds inherit the outer round's answer to d[c]: it is
    // the same in each of them, so no case of theirs, and none of them fails.
    expect(
      checked(
        `${d}f(s: string)<succeeds> := { r := for (c: s) { one{ d[c] | 0 }; for (g: s) { 0 } }; 1 }`,
        [byDeclaration],
      ).verdict,
    ).toBe("proved");
  });

  it("gives up on a round that takes too many calls", () => {
    const report = checked(
      `${d}f(s: string)<decides> := { r := for (c: s) { (d[c], d[c], d[c], d[c], d[c], d[c], d[c]) }; r }`,
    );
    expect(reasons(report)).toEqual([
      "Verify does not model this for over a tuple of unknown length: a round of it takes more than 6 calls that may fail by their declaration, each of which doubles its cases.",
    ]);
  });

  it("says nothing where a call's round may fail beside one that holds", () => {
    const report = checked(
      `${d}f(s: string)<decides> := { r := for (c: s) { d[c]; one{ c + 1 } }; r }`,
      [byDeclaration, byDeclaration],
    );
    expect(report.verdict).toBe("inconclusive");
    expect(report.inconclusive.map((reason) => reason.kind)).toEqual(["for-waits"]);
  });
});

describe("verify of a for over a tuple of unknown length: a body stuck on some kinds", () => {
  it("is stuck where a round both waits and is stuck for good, and fails where the wait fails", () => {
    // y is never bound: the round gives no result whatever comes.
    const unbound = checked(
      "f(x: tuple)<decides> := { y: any; r := for (c: x) { y > 0; c + 'a' }; r }",
    );
    expect(shown(unbound)).toEqual([
      [
        "declared <decides>, but this function may get stuck: > needs two known integer operands. + only accepts integers, not characters.",
        ["x is a tuple", "x is not empty"],
        "(0,)",
      ],
    ]);
    // Bound later: the round runs again, stuck where y > 0, failing where not.
    expect(
      checked("f(x: tuple)<decides> := { y: any; r := for (c: x) { y > 0; c + 'a' }; y = 1; r }")
        .verdict,
    ).toBe("stuck");
    expect(
      checked("f(x: tuple)<decides> := { y: any; r := for (c: x) { y > 0; c + 'a' }; y = -1; r }")
        .verdict,
    ).toBe("proved");
  });

  // The rounds are stuck in different words, and which one a run reaches
  // first is the items' order: the finding names the for, inside which a
  // run on such an item is stuck.
  const stuckOn = (kinds: string) =>
    `declared <decides>, but this function may get stuck: for is stuck: some item of x is ${kinds}, on which its body is stuck.`;

  it("is stuck where some item is of a kind its body is stuck on, as a run is", () => {
    const report = checked("f(x: tuple)<decides> := { r := for (c: x) { c + 1 }; r }");
    expect(report.verdict).toBe("stuck");
    expect(report.worlds.map((world) => [world.assumptions, world.status])).toEqual([
      [["x is a tuple", "every item of x is an integer"], "succeeded"],
      [["x is a tuple", "some item of x is not an integer"], "stuck"],
      [["x is not a tuple"], "failed"],
    ]);
    expect(shown(report)).toEqual([
      [
        stuckOn("a character, a tuple, a function or a reference"),
        ["x is a tuple", "some item of x is not an integer"],
        "((),)",
      ],
    ]);
    // Every item an integer first: the same for is proved.
    expect(
      checked("f(x: tuple)<decides> := { for (c: x) { int[c] }; r := for (c: x) { c + 1 }; r }")
        .verdict,
    ).toBe("proved");
  });

  it("fails where some item's round fails, stuck where none does and some is stuck", () => {
    // A tuple item fails, an integer holds, any other is stuck.
    const report = checked(
      "f(x: tuple)<decides> := { r := for (c: x) { all{ tuple[c] } = (); c + 1 }; r }",
    );
    expect(report.worlds.map((world) => [world.assumptions.slice(1), world.status])).toEqual([
      [
        [
          "every item of x is an integer, a character, a function or a reference",
          "every item of x is an integer",
        ],
        "succeeded",
      ],
      [
        [
          "every item of x is an integer, a character, a function or a reference",
          "some item of x is not an integer",
        ],
        "stuck",
      ],
      [["some item of x is neither an integer, a character, a function nor a reference"], "failed"],
      [[], "failed"],
    ]);
    expect(shown(report).map(([message]) => message)).toEqual([
      stuckOn("a character, a function or a reference"),
    ]);
  });

  it("reads the items read before the for, of a kind that fails or is stuck", () => {
    const body = "r := for (c: x) { all{ tuple[c] } = (); c + 1 }; r";
    // A tuple item fails the for, whatever other item is stuck.
    expect(
      checked(`f(x: tuple)<decides> := { a := x[0]; b := x[1]; tuple[a]; char[b]; ${body} }`)
        .verdict,
    ).toBe("proved");
    // A character item is stuck, unless another item fails.
    const char = checked(`f(x: tuple)<decides> := { a := x[0]; char[a]; ${body} }`);
    expect(
      char.worlds.slice(0, 2).map((world) => [world.assumptions.at(-1), world.status]),
    ).toEqual([
      ["every item of x is an integer, a character, a function or a reference", "stuck"],
      ["some item of x is neither an integer, a character, a function nor a reference", "failed"],
    ]);
  });

  it("fails where the function fails after the for, as the run does", () => {
    expect(checked("f(x: tuple)<decides> := { r := for (c: x) { c + 1 }; fail }").verdict).toBe(
      "proved",
    );
  });

  it("shows a check broken in the rounds with an example, as outside a for", () => {
    const report = checked(
      "g(n: any)<succeeds> := int[n]; f(x: tuple)<decides> := { r := for (c: x) { all{ g(c) } }; r }",
    );
    expect(shown(report)).toEqual([
      [
        "declared <decides>, but this function may get stuck: g(c) gave no result, but its results must be exactly one: the check is stuck.",
        ["x is a tuple", "some item of x is not an integer"],
        "((),)",
      ],
    ]);
  });

  it("reads a stuck for under each effect", () => {
    const fails = checked("f(x: tuple)<fails> := { r := for (c: x) { c + 1 }; r }");
    expect(fails.findings.map((finding) => finding.kind)).toEqual(["violation", "stuck"]);
    const succeeds = checked("f(x: tuple)<succeeds> := { r := for (c: x) { c + 1 }; r }");
    expect(succeeds.verdict).toBe("stuck");
  });
});

describe("verify of a for over a tuple of unknown length, in a function's tail (MFor)", () => {
  it("checks a tail for per item kind, matching the function's result", () => {
    const violated = checked("f(x: tuple)<succeeds> := { for (c: x) { int[c] } }");
    expect(shown(violated)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "some item of x is not an integer"],
        "((),)",
      ],
    ]);
    expect(checked("f(x: tuple)<decides> := { for (c: x) { int[c] } }").verdict).toBe("proved");
    expect(checked("f(s: string)<succeeds> := { for (c: s) { char[c] } }").verdict).toBe("proved");
    expect(
      checked("f(x: tuple)<decides>: tuple := { for (c: x) { int[c]; (c, 1) } }").verdict,
    ).toBe("proved");
  });

  it("succeeds only on () where every round fails", () => {
    const report = checked("f(x: tuple)<succeeds> := { for (c: x) { fail } }");
    expect(shown(report)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "x is not empty"],
        "(0,)",
      ],
    ]);
    expect(checked("f(x: tuple)<decides> := { for (c: x) { fail } }").verdict).toBe("proved");
  });

  it("waits where a round leaves its input waiting", () => {
    const report = checked("f(x: tuple)<decides> := { for (c: x) { :int } }", [
      "it waits on a for checked per item kind",
    ]);
    expect(reasons(report)).toEqual(["for-waits"]);
  });
});

describe("verify of a for over a tuple of unknown length: summarised tuples", () => {
  // The for's tuple keeps only its items' kinds: a path that asks about an
  // item has no witness, and its finding needs a concrete run.
  const noWitness =
    "its path asks about an item of a for's tuple, of which only the kinds are kept";

  it("gives no witness to a path that asks about an item of the for's tuple", () => {
    for (const [source, skipped] of [
      [
        "f(x: tuple)<succeeds> := { for (c: x) { int[c] }; r := for (c: x) { c + 1 }; if (r[0] = 2) then { fail } else { 1 } }",
        2,
      ],
      [
        'f(s: string)<succeeds> := { r := for (c: s) { (c,) }; if (r = ("x", "y")) then { fail } else { 1 } }',
        7,
      ],
      [
        "f(x: tuple)<succeeds> := { r := for (c: x) { (c, c) }; if (p := r[0]) then { p = (a: any, b: any); 1 } else { 1 } }",
        2,
      ],
      [
        'f(s: string)<succeeds> := { r := for (c: s) { (c,) }; if (p := r[0]) then { string[p]; 1 } else { s = ""; 1 } }',
        2,
      ],
    ] as const) {
      const report = checked(
        source,
        Array.from({ length: skipped }, () => noWitness),
      );
      // The first fails on an item that is no integer, with an example.
      expect(report.verdict).toBe(source.includes("int[c]") ? "violated" : "inconclusive");
      expect(report.findings.every((finding) => !finding.condition.join().includes("for("))).toBe(
        true,
      );
    }
  });

  it("gives no witness to a path that asks about what was derived from an item", () => {
    for (const source of [
      // A sum and a product of items: computed integers.
      `f(x: tuple)<succeeds> := { ${"for (c: x) { int[c] }; r := for (c: x) { c + 1 };"} if (a := r[0]; b := r[1]; a + b > 5) then { fail } else { 1 } }`,
      `f(x: tuple)<succeeds> := { ${"for (c: x) { int[c] }; r := for (c: x) { c + 1 };"} if (a := r[0]; a * a > 5) then { fail } else { 1 } }`,
      // The length of an item that is a tuple.
      "f(x: tuple)<succeeds> := { r := for (c: x) { (c,) }; if (p := r[0]; p[0]) then { 1 } else { x = (); 1 } }",
      "f(x: tuple)<succeeds> := { r := for (c: x) { (c,) }; if (p := r[0]; p[1]) then { fail } else { 1 } }",
    ]) {
      const report = checked(source, [noWitness, noWitness]);
      // Only the run on an item that is no integer fails, with an example.
      expect(report.findings.every((finding) => !finding.condition.join().includes("for("))).toBe(
        true,
      );
      expect(report.verdict).not.toBe("proved");
    }
    // A for over an item: its tuple's length is the item's, derived too.
    for (const asked of ["p[1]", "q[1]", "q = ()"]) {
      const report = checked(
        `f(x: tuple)<succeeds> := { r := for (c: x) { (c,) }; if (p := r[0]; q := for (d: p) { 1 }; ${asked}) then { fail } else { 1 } }`,
        [noWitness, noWitness],
      );
      expect(report.verdict).toBe("inconclusive");
      expect(report.inconclusive.map((reason) => reason.kind)).toEqual(["summarised"]);
    }
    // An item plus a constant, appended: a skolem the facts tie to the item.
    const tied = checked(
      "f(x: tuple)<succeeds> := { for (c: x) { int[c] }; r := for (c: x) { c + 1 }; y := (r[0] + 1,) + x; if (y[0] = 3) then { fail } else { 1 } }",
      [noWitness, noWitness],
    );
    // The runs on () and on an item that is no integer fail, as they do:
    // one finding, shown by the first world with an example.
    expect(shown(tied)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "every item of x is an integer", "length(x) <= 0"],
        "()",
      ],
    ]);
  });
});

describe("verify of a for over a tuple of unknown length: what it does not model", () => {
  const unmodelled = (source: string) => {
    const report = checked(source);
    expect(report.verdict).toBe("inconclusive");
    return reasons(report);
  };

  it("gives up where the body binds a variable from outside the for", () => {
    const binds =
      "Verify does not model this for over x, a tuple of unknown length: its body binds a variable from outside the for.";
    expect(unmodelled("f(x: tuple)<decides> := { exists y { for (c: x) { y = c }; y } }")).toEqual([
      binds,
    ]);
    expect(
      unmodelled("f(x: tuple)<decides> := { y: any; for (c: x) { y = c }; y = 1; 1 }"),
    ).toEqual([binds]);
  });

  it("gives up where the body asks about a value made inside the for", () => {
    const asks = (question: string) =>
      `Verify does not model this for over a tuple of unknown length: its body asks about a value made inside the for (${question}).`;
    // A comparison with a constant splits the round's cell instead (src/cells.ts);
    // one with an outer value, or not at a fixed distance, does not.
    expect(
      unmodelled(
        "f(x: tuple, n: int)<decides> := { for (c: x) { int[c] }; r := for (c: x) { c > n }; r }",
      ),
    ).toEqual([asks("n < c")]);
    expect(
      unmodelled(
        "f(x: tuple)<decides> := { for (c: x) { int[c] }; r := for (c: x) { c * c > 9 }; r }",
      ),
    ).toEqual([asks("9 < (c * c)")]);
    expect(
      unmodelled("f(x: tuple)<decides> := { r := for (c: x) { tuple[c]; c = () }; r }"),
    ).toEqual([asks("c is a tuple of 0")]);
    // An ascription's value is a skolem the round made.
    expect(unmodelled("f(x: tuple)<decides> := { r := for (c: x) { y: int := c; y }; r }")).toEqual(
      [asks(":int is an integer")],
    );
  });

  it("gives up on a nested for over an item", () => {
    expect(
      checked("f(x: tuple)<decides> := { r := for (c: x) { s := for (d: c) { int[d] }; s }; r }")
        .verdict,
    ).toBe("inconclusive");
  });

  it("gives up where a tail for's body is stuck for good on an item of some kind", () => {
    // A matched for matches its argument once its condition is done, even
    // while a body is stuck: what a run does then is not read.
    expect(unmodelled("f(x: tuple)<decides> := { for (c: x) { c + 1 } }")).toEqual([
      "Verify does not model this for over x, a tuple of unknown length: its body is stuck on an item of x that is a character (+ only accepts integers, not characters.), and the for is matched against a value.",
    ]);
  });

  it("says nothing of a check broken on a call taken by declaration, stuck only as a may", () => {
    // g(c) is stuck where g fails: on any item that is no integer, and,
    // relative to g's <decides>, on some integer (g[0] fails). But on an
    // integer g may return, and the for go on: stuck only as a "may", one
    // of verify's own approximations, so the world says nothing, though a
    // run on (0,) is stuck (docs/verify.md, "Verify's own approximations").
    const source =
      "g(n: int)<decides>: int := { n > 0; n }; f(x: tuple)<decides> := { r := for (c: x) { all{ g(c) } }; r }";
    const report = checked(
      source,
      Array.from({ length: 2 }, () => "its path takes a call by its declaration"),
    );
    expect([report.verdict, reasons(report)]).toEqual(["inconclusive", ["unresolved"]]);
    expect(new Machine(parse(`${source}; f[(0,)]`)).run(20_000).status).toBe("stuck");
  });

  it("runs a body that may choose as before", () => {
    // all{…} makes no choice of the for's: it is checked per kind.
    expect(
      checked("f(x: tuple)<decides> := { r := for (c: x) { all{ int[c] } }; r }").verdict,
    ).toBe("proved");
    // So is a call, inlined in the round as anywhere else.
    expect(
      checked("g(n: any) := n; f(x: tuple)<decides> := { r := for (c: x) { g(c) }; r }").verdict,
    ).toBe("proved");
    // A choice too: each round keeps the alternatives it takes.
    expect(
      checked("f(x: tuple)<decides> := { r := for (c: x) { (int[c] | char[c]) }; r }").verdict,
    ).toBe("proved");
  });

  it("runs a for over a value that is not a tuple as before: stuck, as in a run", () => {
    // `for (c: 5)` is stuck in a run; one over an unknown function is not modelled.
    const report = checked("f(x: any)<decides> := { for (c: x) { int[c] }; x }");
    expect(report.verdict).toBe("stuck");
    expect(report.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a tuple", "every item of x is an integer"],
      ["x is a tuple", "some item of x is not an integer"],
      ["x is not a tuple", "x is a function"],
      ["x is not a tuple", "x is not a function"],
    ]);
    expect(shown(report)).toEqual([
      [
        "declared <decides>, but this function may get stuck: x is neither a function nor a tuple, and cannot be applied.",
        ["x is not a tuple", "x is not a function"],
        "0",
      ],
    ]);
  });

  it("names the search in the debugger", () => {
    const machine = verifyingMachine(
      parse("f(x: tuple)<decides> := { for (c: x) { int[c] }; x }; 0"),
    );
    const events = machine.run(20_000).events;
    const messages: string[] = [];
    for (const event of events) {
      for (let inner = event.searchEvent; inner !== undefined; inner = inner.searchEvent) {
        messages.push(inner.message);
      }
    }
    expect(messages).toContain(
      "for over ⟨x⟩, a tuple of unknown length: run int[c] once on an item of each kind (an integer, a character, a tuple, a function, a reference).",
    );
  });
});
