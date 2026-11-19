import { describe, expect, it } from "vite-plus/test";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";
import { inconclusiveText } from "./verify.ts";
import { ARGUMENT, computedInteger, newWorld } from "./world.state.ts";
import type { World } from "./world.state.ts";
import { withLength } from "./world.tuples.ts";
import { witnesses } from "./world.witnesses.ts";
import { assume } from "./world.ts";

/*
 * Skolem tuples of unknown length (docs/verify.md, "Tuples of unknown
 * length"): a parameter `x: string`, or `tuple[x]`. Each program defines f;
 * `checked` verifies it and holds it to both oracles: every finished world
 * is replayed on its witnesses, and a proved function keeps its effect over
 * the grid.
 */
function checked(definitions: string, unreplayed: readonly string[] = []) {
  const { report, mismatches, skipped, cut } = replay(definitions, "f");
  expect(mismatches).toEqual([]);
  expect(cut).toEqual([]);
  expect(skipped.map((world) => world.reason)).toEqual(unreplayed);
  expect(grid(definitions, "f").violations).toEqual([]);
  return report;
}

/** The finding's condition and example, for each finding. */
function shown(report: ReturnType<typeof checked>) {
  return report.findings.map((finding) => [finding.message, finding.condition, finding.witness]);
}

/** The answers of a program that runs to completion. */
function answers(source: string): readonly string[] {
  const result = new Machine(parse(source)).run(20_000);
  expect(result.status).toBe("complete");
  return result.answers.map((answer) => answer.text);
}

describe("verify on tuples of unknown length: strings", () => {
  it("proves a string parameter returned as it is", () => {
    const report = checked("f(x: string)<succeeds> := x");
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a tuple", "every item of x is a character"],
      // Not a string: the parameter's match fails, no call.
      ["x is a tuple", "some item of x is not a character"],
      ["x is not a tuple"],
    ]);
  });

  it("reads an item in bounds, and fails out of bounds", () => {
    expect(checked("f(x: string)<decides> := x[0]").verdict).toBe("proved");
    const first = checked("f(x: string)<succeeds> := x[0]");
    expect(shown(first)).toEqual([
      // The parameter's string is left out of the condition.
      ["declared <succeeds>, but this function may fail", ["length(x) <= 0"], '""'],
    ]);
    const second = checked("f(x: string)<succeeds> := x[1]");
    expect(shown(second)).toEqual([
      ["declared <succeeds>, but this function may fail", ["length(x) <= 1"], '""'],
    ]);
    // A length-1 string fails too: replay ran the world's other witnesses.
    expect(answers('f(x: string) := x[1]; all{f["a"]}')).toEqual(["()"]);
  });

  it("gives the items of a matched string the kind every item has", () => {
    expect(checked("f(x: string)<decides> := { a: any; b: any; x = (a, b); a }").verdict).toBe(
      "proved",
    );
    // a is a character: the range's check holds without asking.
    const ranged = checked("f(x: string)<decides>: char := { a: any; b: any; x = (a, b); a }");
    expect(ranged.verdict).toBe("proved");
    expect(ranged.worlds.map((world) => world.assumptions.slice(2))).toEqual([
      ["x is a tuple of 2"],
      ["x is not a tuple of 2"],
      [],
      [],
    ]);
  });

  it("matches a string against () and against a string literal", () => {
    const empty = checked("f(x: string)<succeeds> := { x = (); 1 }");
    expect(shown(empty)).toEqual([
      ["declared <succeeds>, but this function may fail", ["x is not a tuple of 0"], '"a"'],
    ]);
    const ab = checked('f(x: string)<decides> := { x = "ab"; 1 }');
    expect(ab.verdict).toBe("proved");
    expect(ab.worlds[0]?.assumptions.slice(2)).toEqual([
      "x is a tuple of 2",
      "x.0 = 'a'",
      "x.1 = 'b'",
    ]);
    expect(ab.worlds[0]?.witness).toBe('"ab"');
  });

  it("finds an item that is not a character, at an index of its own", () => {
    const report = checked("f(x: any)<succeeds> := string[x]");
    expect(shown(report)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["x is a tuple", "some item of x is not a character"],
        "(0,)",
      ],
    ]);
    // A known item is asked first; the every-item question covers the rest.
    const known = checked("f(x: any)<succeeds> := { tuple[x]; char[x[0]]; string[x]; 1 }");
    expect(shown(known)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        [
          "x is a tuple",
          "0 < length(x)",
          "x.0 is a character",
          "some item of x is not a character",
        ],
        "('a', 0)",
      ],
    ]);
    expect(checked("f(x: any)<decides> := { tuple[x]; int[x[0]]; string[x] }").verdict).toBe(
      "proved",
    );
  });

  it("reads a string of tuples", () => {
    // An item of x is itself a tuple of unknown length.
    expect(checked("f(x: any)<decides> := { tuple[x]; y := x[0]; string[y] }").verdict).toBe(
      "proved",
    );
    // An item of a string is a character, never a string.
    const report = checked("f(x: string)<decides> := { y := x[0]; string[y] }");
    expect(report.worlds.every((world) => world.check?.results !== 1)).toBe(true);
  });
});

describe("verify on tuples of unknown length: indices", () => {
  it("fails tuple[x]; x[0] on (), which Verse's VSkolApply accepts", () => {
    // Approved departure: x[i] on a skolem tuple splits on its bounds.
    const succeeds = checked("f(x: any)<succeeds> := { tuple[x]; x[0] }");
    expect(succeeds.verdict).toBe("violated");
    expect(shown(succeeds)).toEqual([
      ["declared <succeeds>, but this function may fail", ["x is a tuple", "length(x) <= 0"], "()"],
    ]);
    expect(checked("f(x: any)<decides> := { tuple[x]; x[0] }").verdict).toBe("proved");
  });

  it("fails a negative index, and one past a tuple of known length", () => {
    expect(shown(checked("f(x: any)<succeeds> := { tuple[x]; x[-1] }"))).toEqual([
      ["declared <succeeds>, but this function fails", ["x is a tuple"], "()"],
    ]);
    expect(shown(checked("f(x: any)<succeeds> := { x = (_, _); x[2] }"))).toEqual([
      ["declared <succeeds>, but this function fails", ["x is a tuple of 2"], "(0, 0)"],
    ]);
    // An index read before another: the later one bounds the length again.
    expect(shown(checked("f(x: string)<succeeds> := { x[2]; x[0] }"))).toEqual([
      ["declared <succeeds>, but this function may fail", ["length(x) <= 2"], '""'],
    ]);
  });

  it("indexes by a skolem integer", () => {
    const report = checked("f(x: any, i: int)<decides> := { tuple[x]; x[i] }");
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => world.assumptions.slice(3))).toEqual([
      ["0 <= i", "i < length(x)"],
      ["0 <= i", "length(x) <= i"],
      ["i < 0"],
      [],
      [],
      [],
    ]);
  });

  it("reads the same item at the same unknown index", () => {
    expect(
      checked("f(x: string, i: int)<decides> := { a := x[i]; b := x[i]; a = b }").verdict,
    ).toBe("proved");
    // At two indices, the items are equal where the indices are.
    const two = checked(
      "f(x: string, i: int, j: int)<succeeds> := { a := x[i]; b := x[j]; i = j; a = b }",
    );
    expect(two.findings.every((finding) => !finding.condition.includes("j = i"))).toBe(true);
  });

  it("finds three different indices below a length of 2 impossible", () => {
    const definition =
      "f(x: any, i: int, j: int, k: int)<decides> := { tuple[x]; a := x[i]; b := x[j]; c := x[k]; if (i = j) then { 1 } else { if (j = k) then { 1 } else { if (i = k) then { 1 } else { x = (_, _); fail } } } }";
    const report = checked(definition);
    expect(report.verdict).toBe("proved");
    // In 1..2 under a length of 3, three different indices do not fit:
    // the world splits each index on its position and is discharged.
    const shifted = checked(
      "f(x: any, i: int, j: int, k: int)<fails> := { tuple[x]; i > 0; j > 0; k > 0; a := x[i]; b := x[j]; c := x[k]; i <> j; j <> k; i <> k; x = (_, _, _) }".replace(
        /(\w) <> (\w)/g,
        "if ($1 = $2) then { fail } else { 1 }",
      ),
    );
    expect(shifted.verdict).toBe("proved");
    expect(shifted.worlds.some((world) => world.dropped === "discharged")).toBe(true);
  });

  it("splits symbolic indices on their positions once the length is fixed", () => {
    const report = checked(
      "f(x: any, i: int, j: int)<decides> := { tuple[x]; a := x[i]; b := x[j]; if (i = j) then { 0 } else { x = (_, 7); int[a]; int[b]; a + b } }",
    );
    expect(report.verdict).toBe("proved");
    // Fixed to 2 by x = (_, 7), the length places i at 0 or not; j ≠ i then fixes j.
    expect(report.worlds.some((world) => world.assumptions.includes("i = 0"))).toBe(true);
  });
});

describe("verify on tuples of unknown length: appends", () => {
  it("appends two strings into a string", () => {
    expect(checked("f(x: string, y: string)<succeeds>: string := x + y").verdict).toBe("proved");
    expect(
      checked("f(p: string, q: string, r: string)<succeeds>: string := (p + q) + r").verdict,
    ).toBe("proved");
    expect(checked("f(p: string, q: string)<decides> := string[p + q]").verdict).toBe("proved");
    expect(checked('f(x: string)<decides>: string := x + "!"').verdict).toBe("proved");
  });

  it("appends two skolem tuples, where Verse's rewriter is stuck", () => {
    expect(checked("f(p: any, q: any)<decides> := (tuple[p]; tuple[q]; p + q)").verdict).toBe(
      "proved",
    );
    expect(checked("f(x: any)<decides> := { string[x]; x + x }").verdict).toBe("proved");
  });

  it("finds an append that is not a string", () => {
    const report = checked("f(p: string, q: any)<succeeds>: string := { tuple[q]; p + q }");
    expect(report.verdict).toBe("violated");
    expect(shown(report)).toContainEqual([
      "declared <succeeds>, but this function may get stuck: string(…) gave no result, but its results must be exactly one: the check is stuck.",
      ["q is a tuple", "some item of q is not a character"],
      '("", (0,))',
    ]);
  });

  it("appends a long literal without spending the solver's variables", () => {
    // Each character reads as itself: 36 of them would pass the 32-variable cap as facts.
    const definition =
      'f(x: string)<succeeds>: string := x + "abcdefghijklmnopqrstuvwxyzabcdefghij"';
    expect(checked(definition).verdict).toBe("proved");
    const read = checked(
      'f(x: string)<decides>: char := (x + "abcdefghijklmnopqrstuvwxyzabcdefghij")[3]',
    );
    expect(read.verdict).toBe("proved");
  });

  it("indexes an append by the first part's length", () => {
    expect(
      checked("f(p: any, q: any)<decides> := { tuple[p]; tuple[q]; r := p + q; r[0] }").verdict,
    ).toBe("proved");
    expect(
      shown(checked("f(p: any, q: any)<succeeds> := { tuple[p]; tuple[q]; r := p + q; r[0] }")),
    ).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["p is a tuple", "q is a tuple", "length(p) <= 0", "length(q) <= 0"],
        "((), ())",
      ],
    ]);
    // Past the first part, the index is read in the second at i - length(p).
    const past = checked(
      "f(p: any, q: any, i: int)<succeeds> := { tuple[p]; tuple[q]; q[0]; i >= 0; (p + q)[i] }",
    );
    expect(shown(past)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        [
          "p is a tuple",
          "q is a tuple",
          "0 < length(q)",
          "0 <= i",
          "length(p) <= i",
          "length(q) <= (i - length(p))",
        ],
        "((), (0,), 1)",
      ],
    ]);
    expect(
      checked("f(p: any, q: any, i: int)<decides> := { tuple[p]; tuple[q]; (p + q)[i] }").verdict,
    ).toBe("proved");
  });

  it("matches an append against a tuple by the first part's length", () => {
    const decides = checked(
      "f(p: any, q: any)<decides> := { tuple[p]; tuple[q]; r := p + q; r = (1, 2); 1 }",
    );
    expect(decides.verdict).toBe("proved");
    const lengths = decides.worlds
      .filter((world) => world.check?.results === 1)
      .map((world) => world.witness);
    expect(lengths).toEqual(["((), (1, 2))", "((1,), (2,))", "((1, 2), ())"]);
    expect(checked('f(p: string, q: string)<decides> := { (p + q) = "ab"; 1 }').verdict).toBe(
      "proved",
    );
  });
});

describe("verify on tuples of unknown length: what stays out", () => {
  it("leaves a for over a tuple of unknown length whose body gives several results unmodelled", () => {
    // A tail `for (c: x) { c }` is all{…}, which gives x itself (src/each.ts).
    expect(checked("f(x: string)<succeeds> := for (c: x) { c }").verdict).toBe("proved");
    const report = checked("f(x: string)<succeeds> := for (c: x) { (c | c) }");
    expect(report.verdict).toBe("inconclusive");
    expect(report.inconclusive.map(inconclusiveText)).toEqual([
      "Verify does not model this for over x, a tuple of unknown length: its body gives several results, or a result beside a stuck alternative, on an item of x that is a character.",
    ]);
  });

  it("reports a finding only shown by a summarised world as inconclusive", () => {
    // g's wrapper is stuck where h[j] is no integer. Those worlds read h at
    // two different unknown indices, which the solver keeps apart without
    // counting them, and no example confirms them (g's function type makes
    // f's arguments ones no grid argument keeps). tuple[h] leaves out the
    // h that is neither a tuple nor a function, on which f is stuck.
    const g = "g(h: type{(:int)<succeeds> => :int}, n: int)<succeeds>: int := h[n]; ";
    const report = checked(
      `${g}f(h: any, i: int, j: int)<decides> := { tuple[h]; a := h[i]; b := h[j]; if (i = j) then { 1 } else { g(h, j) } }`,
      ["its path forgets the value of an ascription"],
    );
    expect(report.verdict).toBe("inconclusive");
    expect(report.findings).toEqual([]);
    expect(report.inconclusive.map(inconclusiveText)).toContain(
      "A world where it may get stuck summarises a tuple of unknown length, and may describe no argument: no concrete run shows it.",
    );
    // One unknown index, or a string parameter alone, summarises nothing.
    const one = checked(`${g}f(h: any, x: int)<decides> := g(h, x)`, [
      "its path forgets the value of an ascription",
    ]);
    expect(one.verdict).toBe("stuck");
    const unused = checked("g(n: int)<decides>: int := n; f(x: string, n: int)<succeeds> := g[n]", [
      "its path takes a call by its declaration",
      "its path takes a call by its declaration",
    ]);
    expect(unused.verdict).toBe("violated");
  });

  it("summarises a world that reads at an index the program computed", () => {
    // (i * 2) = 1 is a split no integer takes: i * 2 is related to i by
    // bounds only. Every call succeeds (a = x[0] holds), and no example
    // shows the world's failure.
    const none = "no integers satisfying its facts were found";
    for (const [definition, unreplayed] of [
      [
        "f(x: string, i: int)<succeeds> := { if (b := x[1]; a := x[i * 2]; x = (_, _)) then { a = x[0]; 1 } else { 2 } }",
        3,
      ],
      [
        "f(x: string, i: int)<succeeds> := { if (x = (_, _); a := x[i * 2]) then { a = x[0]; 1 } else { 2 } }",
        2,
      ],
    ] as const) {
      // The worlds no integer takes have no witness, and replay says so.
      const report = checked(
        definition,
        Array.from({ length: unreplayed }, () => none),
      );
      expect(report.verdict).toBe("inconclusive");
      expect(report.findings).toEqual([]);
      expect(report.inconclusive.map(inconclusiveText)).toEqual([
        "A world where it may fail summarises a tuple of unknown length, and may describe no argument: no concrete run shows it.",
      ]);
    }
  });

  it("says why a world needing a very long tuple is not replayed", () => {
    const { report, skipped } = replay(
      "f(x: tuple)<succeeds> := { if (x[1000000000000]) then { fail } else { 1 } }",
      "f",
    );
    expect(report.verdict).toBe("violated");
    expect(skipped.map((world) => world.reason)).toEqual([
      "its tuple is longer than a witness writes (over 1,000 items)",
    ]);
  });

  it("abandons a world whose length the solver cannot hold", () => {
    // 32 integers already fill the solver: a length is one too many.
    let world: World = newWorld("x");
    for (let index = 0; index < 32; index++) {
      [world] = computedInteger(world, `c${index}`, {
        operator: "+",
        left: { variable: null, offset: 0n },
        right: { variable: null, offset: BigInt(index) },
      });
    }
    const tuple = assume(world, { kind: "is", skolem: ARGUMENT, is: "tuple" }, true);
    if (tuple === "unsat") throw new Error("A new skolem may be a tuple.");
    const made = withLength(tuple, ARGUMENT);
    if (made === "unsat") throw new Error("A length may be at least 0.");
    expect(made[0].lost).toBe("The solver cannot hold 0 <= length(x).");
  });

  it("draws witnesses of several lengths from a world that allows them", () => {
    const report = checked("f(x: any)<decides> := { tuple[x]; x[0] }");
    const world = report.worlds[0]?.world;
    if (world === null || world === undefined) throw new Error("The first world has a state.");
    expect(witnesses(world)).toEqual({
      kind: "found",
      // x.0 was read, and nothing asked of it: any kind, as a value never asked about.
      arguments: [
        "(0,)",
        "((), ())",
        "(((q: any) => q), ((q: any) => q), 'e')",
        "((((q: any) => q),), 'e', 1, ())",
      ],
    });
  });
});
