import { describe, expect, it } from "vite-plus/test";
import { splitCell, subtract, wholeLine } from "./cells.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";
import { verifyingMachine } from "./verify.ts";

/*
 * Value cells of a for checked per item kind (docs/verify.md, "A for over a
 * tuple of unknown length"; src/cells.ts). A round that compares its item
 * with a constant is split in two rounds, one per side, each on an item that
 * lies in its own cell; the for then asks, per cell left out, whether some
 * item lies there. Each program defines f, held to replay and the grid.
 */
function checked(
  definitions: string,
  unreplayed: readonly string[] = [],
  extra: readonly string[] = [],
) {
  const { report, mismatches, skipped, cut } = replay(definitions, "f");
  expect(mismatches).toEqual([]);
  expect(cut).toEqual([]);
  expect(skipped.map((world) => world.reason)).toEqual(unreplayed);
  expect(grid(definitions, "f", extra).violations).toEqual([]);
  return report;
}

function shown(report: ReturnType<typeof checked>) {
  return report.findings.map((finding) => [finding.message, finding.condition, finding.witness]);
}

function reasons(report: ReturnType<typeof checked>) {
  return report.inconclusive.map((reason) =>
    reason.kind === "abandoned" ? reason.message : reason.kind,
  );
}

const digits = "ord(c) >= ord('0'); ord(c) <= ord('9')";
const strings = ['""', '"0"', '"09"', '"0a"', '"a"', '"/"', '":"'];
const ints = "for (c: x) { int[c] }; ";

describe("cells", () => {
  it("splits a cell by a condition, an empty part being null", () => {
    expect(splitCell(wholeLine, { relation: "<", value: 48n })).toEqual([
      { low: null, high: 47n, excluded: [] },
      { low: 48n, high: null, excluded: [] },
    ]);
    expect(splitCell({ low: 5n, high: 9n, excluded: [] }, { relation: "=", value: 5n })).toEqual([
      { low: 5n, high: 5n, excluded: [] },
      { low: 5n, high: 9n, excluded: [5n] },
    ]);
    expect(splitCell({ low: 6n, high: null, excluded: [] }, { relation: "<", value: 3n })).toEqual([
      null,
      { low: 6n, high: null, excluded: [] },
    ]);
    expect(subtract([{ low: null, high: null }], { low: 48n, high: 57n, excluded: [] })).toEqual([
      { low: null, high: 47n },
      { low: 58n, high: null },
    ]);
  });
});

describe("verify of a for over a tuple of unknown length: value cells", () => {
  it("proves a for keeping digits, and finds a real example under <succeeds>", () => {
    const decides = checked(
      `f(s: string)<decides> := { r := for (c: s) { ${digits}; c }; r }`,
      [],
      strings,
    );
    expect(decides.verdict).toBe("proved");
    expect(decides.worlds.map((world) => world.assumptions.slice(2))).toEqual([
      ["some item of s is a character with code point in ..47"],
      [
        "no item of s is a character with code point in ..47",
        "some item of s is a character with code point in 58..",
      ],
      [
        "no item of s is a character with code point in ..47",
        "no item of s is a character with code point in 58..",
      ],
      [],
      [],
    ]);
    const succeeds = checked(`f(s: string)<succeeds> := { r := for (c: s) { ${digits}; c }; r }`);
    expect(shown(succeeds)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        ["some item of s is a character with code point in ..47"],
        '"/"',
      ],
    ]);
  });

  it("proves a for that compares each character with one", () => {
    expect(
      checked(
        "f(s: string)<succeeds> := { r := for (c: s) { if (c = 'a') then { 1 } else { 0 } }; r }",
      ).verdict,
    ).toBe("proved");
  });

  it("proves abs over integers, and is stuck on an item that is no integer", () => {
    const abs = "r := for (c: x) { if (c > 0) then { c } else { 0 - c } }; r";
    expect(checked(`f(x: tuple)<decides> := { ${ints}${abs} }`).verdict).toBe("proved");
    const any = checked(`f(x: tuple)<decides> := { ${abs} }`);
    expect(shown(any).map(([, condition, example]) => [condition, example])).toEqual([
      [["x is a tuple", "some item of x is not an integer"], "((),)"],
    ]);
  });

  it("gives an inlined isDigit the verdicts of the ranged one, with exact examples", () => {
    const inlined = `isDigit(c: char)<decides> := { ${digits}; c }; `;
    expect(
      checked(
        `${inlined}f(s: string)<decides> := { r := for (c: s) { isDigit[c] }; r }`,
        [],
        strings,
      ).verdict,
    ).toBe("proved");
    const succeeds = checked(
      `${inlined}f(s: string)<succeeds> := { r := for (c: s) { isDigit[c] }; r }`,
    );
    expect(shown(succeeds).map(([message, , example]) => [message, example])).toEqual([
      ["declared <succeeds>, but this function may fail", '"/"'],
    ]);
    const ranged = `isDigit(c: char)<decides>: char := { ${digits}; c }; `;
    const byDeclaration = "its path takes a call by its declaration";
    const rangedSucceeds = checked(
      `${ranged}f(s: string)<succeeds> := { r := for (c: s) { isDigit[c] }; r }`,
      [byDeclaration, byDeclaration],
    );
    expect(rangedSucceeds.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function may fail",
    ]);
  });

  it("finds a gap at one point, with an example holding it", () => {
    const report = checked(
      `f(x: tuple)<succeeds> := { ${ints}r := for (c: x) { if (c = 5) then { fail } else { c } }; r }`,
    );
    expect(shown(report)).toEqual([
      [
        "declared <succeeds>, but this function may fail",
        [
          "x is a tuple",
          "every item of x is an integer",
          "some item of x is an integer equal to 5",
        ],
        "(5,)",
      ],
    ]);
  });

  it("words a cell with points left out as it reads", () => {
    const last = (report: ReturnType<typeof checked>) =>
      report.worlds.map((world) => world.assumptions.at(-1));
    expect(
      last(
        checked(
          `f(x: tuple)<decides> := { ${ints}r := for (c: x) { if (c = 5) then { 1 } else { if (c = 7) then { 1 } else { fail } } }; r }`,
        ),
      ).slice(0, 2),
    ).toEqual([
      "some item of x is an integer other than 5 and 7",
      "no item of x is an integer other than 5 and 7",
    ]);
    expect(
      last(
        checked(
          "f(s: string)<decides> := { r := for (c: s) { if (c = '0') then { 1 } else { if (c = '9') then { 1 } else { fail } } }; r }",
        ),
      ).slice(0, 1),
    ).toEqual(["some item of s is a character with any code point but 48 and 57"]);
    expect(
      last(
        checked(
          `f(s: string)<decides> := { r := for (c: s) { ${digits}; if (c = '2') then { 0 } else { fail } }; r }`,
        ),
      ).slice(2, 3),
    ).toEqual(["some item of s is a character with code point in 48..57 but not 50"]);
  });

  it("does not tell a world split in the trace of a question that splits a cell", () => {
    const source = `f(s: string)<decides> := { r := for (c: s) { if (${digits}) then { c } else { 0 } }; r }`;
    const messages: string[] = [];
    for (const event of verifyingMachine(parse(`${source}; 0`)).run(20_000).events) {
      for (
        let inner: typeof event | undefined = event;
        inner !== undefined;
        inner = inner.searchEvent
      ) {
        messages.push(inner.message);
      }
    }
    expect(
      messages.filter(
        (message) => message.includes("ord(c)") && message.includes("the verification splits"),
      ),
    ).toEqual([]);
    expect(messages.some((message) => message.includes("splits the round in two cells"))).toBe(
      true,
    );
  });

  it("runs no round on an empty cell", () => {
    expect(
      checked(
        `f(x: tuple)<decides> := { ${ints}r := for (c: x) { if (c > 5) then { if (c < 3) then { fail } else { 1 } } else { 1 } }; r }`,
      ).verdict,
    ).toBe("proved");
  });

  it("places an item read before the for, in a failing or a holding cell", () => {
    const body = `r := for (c: s) { ${digits}; c }; r`;
    const failing = checked(`f(s: string)<fails> := { a := s[0]; ord(a) < 48; ${body} }`);
    expect(failing.verdict).toBe("proved");
    const holding = checked(`f(s: string)<decides> := { a := s[0]; ord(a) = 50; ${body} }`);
    expect(holding.verdict).toBe("proved");
    expect(holding.worlds.some((world) => world.status === "succeeded")).toBe(true);
  });

  it("keeps an item read after the for to what the for found", () => {
    // Every item is a digit after the for: s[0] below '0' is no argument.
    expect(
      checked(
        `f(s: string)<fails> := { r := for (c: s) { ${digits}; c }; a := s[0]; ord(a) < 48; 1 }`,
      ).verdict,
    ).toBe("proved");
    // No item is 5 after the for: a hole of a single point.
    expect(
      checked(
        `f(x: tuple)<fails> := { ${ints}r := for (c: x) { if (c = 5) then { fail } else { c } }; a := x[0]; a = 5; 1 }`,
      ).verdict,
    ).toBe("proved");
  });

  it("gives up on a condition against an outer value, or not at a fixed distance", () => {
    expect(
      checked(`f(x: tuple, n: int)<decides> := { ${ints}r := for (c: x) { c > n }; r }`).verdict,
    ).toBe("inconclusive");
    expect(
      checked(`f(x: tuple)<decides> := { ${ints}r := for (c: x) { c * c > 9 }; r }`).verdict,
    ).toBe("inconclusive");
    expect(
      checked(`f(x: tuple)<decides> := { ${ints}r := for (c: x) { 0 - c > 5 }; r }`).verdict,
    ).toBe("inconclusive");
  });

  it("splits no cell on a term only bounded against the item", () => {
    // c + k is between c and c + 1, not at a fixed distance from c: the
    // round abandons the world, and is never split in cells, which could
    // not settle the question (a cell c <= 5 leaves c + k > 5 open).
    const source =
      "f(x: tuple, k: int)<decides> := { k >= 0; k <= 1; for (c: x) { int[c] }; r := for (c: x) { c + k > 5 }; r }";
    expect(reasons(checked(source))).toEqual([
      "Verify does not model this for over a tuple of unknown length: its body asks about a value made inside the for (5 < (c + k)).",
    ]);
    const splits: string[] = [];
    for (const event of verifyingMachine(parse(`${source}; 0`)).run(20_000).events) {
      for (let inner = event.searchEvent; inner !== undefined; inner = inner.searchEvent) {
        if (inner.message.includes("splits the round in two cells")) splits.push(inner.message);
      }
    }
    expect(splits).toEqual([]);
  });

  it("reads a stuck cell beside a failing one, and a stuck cell that may still choose", () => {
    const stuck = checked(
      `f(x: tuple)<decides> := { ${ints}r := for (c: x) { if (c > 0) then { c + 'a' } else { fail } }; r }`,
    );
    expect(stuck.findings.map((finding) => [finding.condition.at(-1), finding.witness])).toEqual([
      ["x is not empty", "(1,)"],
    ]);
    const holds = checked(
      `f(x: tuple)<decides> := { ${ints}r := for (c: x) { if (c > 0) then { one{ c + 'a' } } else { 1 } }; r }`,
    );
    expect(holds.verdict).toBe("stuck");
  });

  it("takes a value condition and a call by declaration in one body", () => {
    const d = "d(c: char)<decides>: char := ((c = '0') | (c = '1')); ";
    const report = checked(
      `${d}f(s: string)<decides> := { r := for (c: s) { ord(c) >= 48; d[c] }; r }`,
      [
        "its path takes a call by its declaration",
        "its path takes a call by its declaration",
        "its path takes a call by its declaration",
      ],
    );
    expect(report.verdict).toBe("proved");
  });

  it("gives up past 16 cells of one kind", () => {
    let body = "1";
    for (let value = 18; value >= 1; value--)
      body = `if (c = ${value}) then { ${value} } else { ${body} }`;
    expect(
      reasons(checked(`f(x: tuple)<decides> := { ${ints}r := for (c: x) { ${body} }; r }`)),
    ).toEqual([
      "Verify does not model this for over a tuple of unknown length: its body splits the integer items in more than 16 cells.",
    ]);
  });

  it("frees the solver of each for's items, over many fors", () => {
    const fors = Array.from({ length: 12 }, () => `for (c: s) { ${digits}; c }`).join("; ");
    expect(checked(`f(s: string)<decides> := { ${fors}; 1 }`).verdict).toBe("proved");
  });

  it("changes no run outside a verification", () => {
    const result = new Machine(
      parse(`f(s: string) := for (c: s) { ${digits}; c }; all{ f["09"] | f["0a"] }`),
    ).run(50_000);
    expect(result.answers.map((answer) => answer.text)).toEqual(['("09",)']);
  });
});
