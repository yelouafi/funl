import { describe, expect, it } from "vite-plus/test";
import { infer } from "./infer.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { countText, shapeText } from "./shape.ts";
import { grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";
import { verdicts } from "./verdicts.ts";
import { newWorld } from "./world.state.ts";
import { witnesses } from "./world.witnesses.ts";
import { assume, codePointOf } from "./world.ts";

/*
 * `ord`, a character's code point (docs/language.md; an approved departure,
 * docs/departures.md). On the Machine, in the analysis, and in verify,
 * where it is an integer equal to the character's code point in the facts.
 */

/** How a program ends, and its answers. */
function run(source: string): { readonly status: string; readonly answers: readonly string[] } {
  const result = new Machine(parse(source)).run(20_000);
  return { status: result.status, answers: result.answers.map((answer) => answer.text) };
}

/** Verify `name` and hold it to replay (every finished world) and to the grid. */
function checked(
  definitions: string,
  name = "f",
  unreplayed: readonly string[] = [],
  extra: readonly string[] = [],
) {
  const { report, mismatches, skipped, cut } = replay(definitions, name);
  expect(mismatches).toEqual([]);
  expect(cut).toEqual([]);
  expect(skipped.map((world) => world.reason)).toEqual(unreplayed);
  expect(grid(definitions, name, extra).violations).toEqual([]);
  return report;
}

const isDigit = "isDigit(c: char)<decides>: char := { ord(c) >= ord('0'); ord(c) <= ord('9'); c }";
const strings = ['""', '"0"', '"09"', '"0a"', '"a"'];

describe("ord on the Machine", () => {
  it("gives a character's code point, ord[c] and ord(c) alike", () => {
    expect(run("ord['a']")).toEqual({ status: "complete", answers: ["97"] });
    expect(run("ord('0')")).toEqual({ status: "complete", answers: ["48"] });
    expect(run("(ord('é'), ord('\\n'))").answers).toEqual(["(233, 10)"]);
  });

  it("is stuck on anything but a character", () => {
    for (const argument of ["5", "()", "(x: any) => x", "int", '"ab"']) {
      expect(run(`ord[${argument}]`).status).toBe("stuck");
    }
  });

  it("waits for an unknown argument, and does not run backwards", () => {
    expect(run("c: any; r := ord[c]; c = 'a'; r")).toEqual({
      status: "complete",
      answers: ["97"],
    });
    expect(run("c: any; ord[c] = 97; c").status).toBe("stuck");
  });

  it("is a reserved name", () => {
    for (const source of ["ord := 1; ord", "ord(c: char) := 1; 0", "f(ord: int) := 1; 0"]) {
      expect(() => parse(source)).toThrow();
    }
  });

  it("runs ahead of a fork, as a comparison does", () => {
    // The later check fails in every alternative: the fork is skipped.
    const result = new Machine(parse("x := (1 | 2); ord['a'] = 98; x")).run(1000);
    expect(result.status).toBe("complete");
    expect(result.answers).toEqual([]);
    expect(result.events.some((event) => event.message.startsWith("Fork skipped"))).toBe(true);
  });

  it("uses no reference: a program with ord keeps no heap order", () => {
    expect(run("(ord['a'] | ord['b'])").answers).toEqual(["97", "98"]);
  });
});

describe("ord in the analysis", () => {
  it("gives an integer from a character, one result", () => {
    const parsed = parse("ord['a']");
    const info = infer(parsed).info(parsed);
    expect(
      info === undefined
        ? null
        : [shapeText(info.shape), info.count === null ? null : countText(info.count)],
    ).toEqual(["int", "succeeds"]);
  });
});

describe("ord in verify", () => {
  it("proves isDigit, with a character at each end of its bounds as a witness", () => {
    const report = checked(isDigit, "isDigit");
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => [world.assumptions, world.witness])).toEqual([
      [["c is a character", "48 <= ord(c)", "ord(c) <= 57"], "'0'"],
      [["c is a character", "48 <= ord(c)", "57 < ord(c)"], "':'"],
      [["c is a character", "ord(c) < 48"], "'/'"],
      [["c is not a character"], "0"],
    ]);
  });

  it("proves a for over a string of digits, relative to isDigit", () => {
    const byDeclaration = "its path takes a call by its declaration";
    const decides = checked(
      `${isDigit}; f(s: string)<decides> := { r := for (c: s) { isDigit[c] }; r }`,
      "f",
      [byDeclaration, byDeclaration],
      strings,
    );
    expect(decides.verdict).toBe("proved");
    const succeeds = checked(
      `${isDigit}; f(s: string)<succeeds> := { r := for (c: s) { isDigit[c] }; r }`,
      "f",
      [byDeclaration, byDeclaration],
    );
    expect(succeeds.findings.map((finding) => [finding.message, finding.witness])).toEqual([
      ["declared <succeeds>, but this function may fail", '"ab"'],
    ]);
  });

  it("is stuck on what is not a character, with an example", () => {
    const report = checked("f(x: any)<decides> := ord[x]");
    expect(
      report.findings.map((finding) => [finding.message, finding.condition, finding.witness]),
    ).toEqual([
      [
        "declared <decides>, but this function may get stuck: ord only accepts characters, and x is not one.",
        ["x is not a character"],
        "0",
      ],
    ]);
  });

  it("relates two characters and their code points both ways", () => {
    expect(
      checked(
        "f(c: char, d: char)<succeeds> := { if (c = d) then { ord(c) = ord(d); 1 } else { 1 } }",
      ).verdict,
    ).toBe("proved");
    expect(
      checked(
        "f(c: char, d: char)<succeeds> := { if (ord(c) = ord(d)) then { c = d; 1 } else { 1 } }",
      ).verdict,
    ).toBe("proved");
  });

  it("keeps a code point between 0 and 1114111", () => {
    expect(checked("f(c: char)<fails> := { ord(c) < 0; 1 }").verdict).toBe("proved");
    expect(checked("f(c: char)<fails> := { ord(c) > 1114111; 1 }").verdict).toBe("proved");
  });

  it("gives no witness where every character the world allows is unprintable", () => {
    const report = checked("f(c: char)<decides> := { ord(c) < 32; c }", "f", [
      "no integers satisfying its facts were found",
    ]);
    expect(report.worlds[0]?.witness).toBeNull();
    // A pinned code point that reads back is written; one that does not, never.
    const world = newWorld("c");
    const asChar = assume(world, { kind: "is", skolem: 0, is: "char" }, true);
    if (asChar === "unsat") throw new Error("A character is possible.");
    const made = codePointOf(asChar, 0);
    if (made === "unsat") throw new Error("A code point is possible.");
    const [withPoint, point] = made;
    const surrogate = assume(
      withPoint,
      {
        kind: "compare",
        comparison: {
          left: { variable: point, offset: 0n },
          relation: "=",
          right: { variable: null, offset: 0xd800n },
        },
      },
      true,
    );
    if (surrogate === "unsat") throw new Error("The solver holds a surrogate's code point.");
    expect(witnesses(surrogate).kind).toBe("none");
  });

  it("finds no example for a control character, which no literal holds", () => {
    for (const source of [
      "f(c: char)<succeeds> := { if (ord(c) = 1) then { fail } else { 1 } }",
      "f(c: char)<succeeds> := { if (ord(c) > 0) then { 1 } else { fail } }",
    ]) {
      const result = verdicts(parse(`${source}; 0`), { source });
      expect(result.functions.map((row) => row.findings.map((finding) => finding.message))).toEqual(
        [["declared <succeeds>, but this function may fail (no example found)"]],
      );
    }
  });

  it("writes a character past ASCII where the facts put one there", () => {
    for (const [bound, example] of [
      ["126", "f['é']"],
      ["200", "f['É']"],
    ] as const) {
      const source = `f(c: char)<succeeds> := { if (ord(c) > ${bound}) then { fail } else { 1 } }`;
      const result = verdicts(parse(`${source}; 0`), { source });
      expect(result.functions.map((row) => row.findings.map((finding) => finding.witness))).toEqual(
        [[example]],
      );
    }
  });

  it("gives one character one code point, however many times ord is applied", () => {
    const reads = Array.from({ length: 40 }, () => "ord(c) >= 0").join("; ");
    expect(checked(`f(c: char)<succeeds> := { ${reads}; 1 }`).verdict).toBe("proved");
  });

  it("puts ord(c) - ord('0') in 0..9 exactly where c is a digit", () => {
    expect(
      checked(
        "f(c: char)<succeeds> := { d := ord(c) - ord('0'); if (d >= 0; d <= 9) then { ord(c) >= 48; ord(c) <= 57; 1 } else { 1 } }",
      ).verdict,
    ).toBe("proved");
    expect(
      checked(
        "f(c: char)<succeeds> := { d := ord(c) - ord('0'); if (ord(c) >= 48; ord(c) <= 57) then { d >= 0; d <= 9; 1 } else { if (d >= 0; d <= 9) then { fail } else { 1 } } }",
      ).verdict,
    ).toBe("proved");
  });

  it("gives a tuple of integers over a string, and is stuck on an item that is no character", () => {
    expect(
      checked("f(s: string)<decides> := { r := for (c: s) { ord(c) }; for (e: r) { int[e] }; r }")
        .verdict,
    ).toBe("proved");
    const tuple = checked("f(x: tuple)<decides> := { r := for (c: x) { ord(c) }; r }");
    expect(tuple.findings.map((finding) => [finding.condition, finding.witness])).toEqual([
      [["x is a tuple", "some item of x is not a character"], "(0,)"],
    ]);
  });

  it("compares a round's code point with a constant by splitting its cells", () => {
    // ord(c) >= 48 is a condition on c: the round is split in two cells.
    const report = checked("f(s: string)<decides> := { r := for (c: s) { ord(c) >= 48 }; r }");
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => [world.assumptions.at(-1), world.witness])).toEqual([
      ["some item of s is a character with code point in ..47", '"/"'],
      ["no item of s is a character with code point in ..47", '""'],
      ["some item of s is not a character", "(0,)"],
      ["s is not a tuple", "0"],
    ]);
  });

  it("gives up cleanly past what the solver holds", () => {
    const reads = Array.from({ length: 20 }, (_, index) => `ord(s[${index}]) >= 0`).join("; ");
    const report = checked(`f(s: string)<decides> := { ${reads}; 1 }`);
    expect(report.verdict).toBe("inconclusive");
    expect(
      report.inconclusive.map((reason) =>
        reason.kind === "abandoned" ? reason.cause : reason.kind,
      ),
    ).toEqual(["unmodelled"]);
  });
});
