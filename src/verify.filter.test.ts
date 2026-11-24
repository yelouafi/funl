import { describe, expect, it } from "vite-plus/test";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";

/*
 * A for with a filter over a tuple of unknown length (docs/verify.md, "A
 * for over a tuple of unknown length"; src/each.ts): each round runs the
 * filter and the body as a for of its own, and gives its item's segment of
 * the result, the results kept for it. Each program defines f, held to
 * replay and the grid.
 */
function checked(definitions: string, unreplayed: readonly string[] = []) {
  const { report, mismatches, skipped, cut } = replay(definitions, "f");
  expect(mismatches).toEqual([]);
  expect(cut).toEqual([]);
  expect(skipped.map((world) => world.reason)).toEqual(unreplayed);
  expect(grid(definitions, "f").violations).toEqual([]);
  return report;
}

function shown(report: ReturnType<typeof checked>) {
  return report.findings.map((finding) => [finding.message, finding.condition, finding.witness]);
}

function kinds(report: ReturnType<typeof checked>) {
  return report.inconclusive.map((reason) =>
    reason.kind === "abandoned" ? reason.message : reason.kind,
  );
}

const ints = "for (c: x) { int[c] }; ";
const noWitness = "its path asks about an item of a for's tuple, of which only the kinds are kept";
const waits = "it waits on a for checked per item kind";

describe("verify of a for with a filter over a tuple of unknown length", () => {
  it("drops what the filter rejects: stuck on an item that is no integer, proved on integers", () => {
    const any = checked("f(x: tuple)<decides> := { r := for (c: x; c > 0) { c }; r }");
    expect(shown(any).map(([, condition, example]) => [condition, example])).toEqual([
      [["x is a tuple", "some item of x is not an integer"], "((),)"],
    ]);
    expect(
      checked(`f(x: tuple)<decides> := { ${ints}r := for (c: x; c > 0) { c }; r }`).verdict,
    ).toBe("proved");
  });

  it("takes a filter by a call's declaration, which returns or fails on an item", () => {
    const isD = "isD(c: char)<decides>: char := { ord(c) >= ord('0'); ord(c) <= ord('9'); c }; ";
    const report = checked(
      `${isD}f(s: string)<succeeds> := { r := for (c: s; isD[c]) { ord(c) - ord('0') }; r }`,
      ["its path takes a call by its declaration"],
    );
    expect(report.verdict).toBe("proved");
  });

  it("keeps what the filter keeps: no kept item is a space", () => {
    const keep = "r := for (c: s; if (c = ' ') then { fail } else { c }) { c }";
    expect(checked(`f(s: string)<succeeds> := { ${keep}; r }`).verdict).toBe("proved");
    expect(
      checked(
        `f(s: string)<succeeds> := { ${keep}; for (d: r) { if (d = ' ') then { fail } else { 1 } }; 1 }`,
      ).verdict,
    ).toBe("proved");
  });

  it("gives () where every item is dropped, and the tuple itself where none is", () => {
    expect(
      checked(`f(x: tuple)<decides> := { ${ints}r := for (c: x; c > 0; c < 0) { c }; r = (); 1 }`)
        .verdict,
    ).toBe("proved");
    expect(
      checked(
        `f(x: tuple)<decides> := { ${ints}r := for (c: x; ((c > 0) | (c <= 0))) { c }; r = x; 1 }`,
      ).verdict,
    ).toBe("proved");
  });

  it("gives a tuple no longer than x, whose length no argument fixes", () => {
    // An item of the result means x has one.
    expect(
      checked(
        `f(x: tuple)<fails> := { ${ints}r := for (c: x; c > 0) { c }; a := r[0]; x = (); 1 }`,
        [noWitness, noWitness],
      ).verdict,
    ).toBe("proved");
    // How many items it has is no fact of the argument: no example.
    const pair = checked(
      `f(x: tuple)<decides> := { ${ints}r := for (c: x; c > 0) { c }; a: any; b: any; r = (a, b); a }`,
      [noWitness, noWitness],
    );
    expect(pair.verdict).toBe("proved");
  });

  it("says nothing where a filter stuck on some kind is beside a failing item", () => {
    // On ((), 1) the filter is stuck first, on (1, ()) the body fails first.
    const report = checked("f(x: tuple)<decides> := { r := for (c: x; c > 0) { fail }; r }", [
      waits,
    ]);
    expect(kinds(report)).toEqual(["for-waits"]);
    expect(report.findings.every((finding) => finding.kind === "stuck")).toBe(true);
    expect(new Machine(parse("for (c: ((), 1); c > 0) { fail }")).run(5_000).status).toBe("stuck");
    const failing = new Machine(parse("for (c: (1, ()); c > 0) { fail }")).run(5_000);
    expect([failing.status, failing.answers]).toEqual(["complete", []]);
  });

  it("says nothing where a filter stuck beside a result is beside a failing item", () => {
    // On 1 the filter gives a result and is stuck in its other alternative,
    // which holds back the item after it: (1, 0) is stuck, (0, 1) fails.
    const source =
      "f(x: tuple)<decides> := { x[1] = 0; r := for (c: x; 1 | (c = 1; () + 1)) { c = 1; (1 | 2) }; r }";
    expect(kinds(checked(source, [waits]))).toEqual(["for-waits"]);
    const loop = "for (c: X; 1 | (c = 1; () + 1)) { c = 1; (1 | 2) }";
    const run = (items: string) => new Machine(parse(loop.replace("X", items))).run(5_000);
    expect([run("(1, 0)").status, run("(1, 0)").answers]).toEqual(["stuck", []]);
    expect([run("(0, 1)").status, run("(0, 1)").answers]).toEqual(["complete", []]);
  });

  it("names the for, not a round's blocker, where the stuck rounds differ", () => {
    // On (1,) the filter is stuck on () + 1 and no body starts: the broken
    // check in the body is not what the run waits on.
    const report = checked(
      "f(x: tuple)<decides> := { x[0] = 1; r := for (c: x; if (c = 1) then { () + 1 } else { 1 }) { check<succeeds>{fail} }; r }",
    );
    expect(shown(report)).toEqual([
      [
        "declared <decides>, but this function may get stuck: for is stuck: some item of x is an integer, a character, a tuple, a function or a reference, on which its body is stuck.",
        ["x is a tuple", "0 < length(x)", "x.0 is an integer", "x.0 = 1"],
        "(1,)",
      ],
    ]);
  });

  it("names the for where the stuck rounds differ in any of their blockers", () => {
    // The rounds agree in their first blocker, an addition, but the body's
    // round also breaks a check, which a run on (1,) never reaches.
    const report = checked(
      "f(x: tuple)<decides> := { x[0] = 1; r := for (c: x; if (c = 1) then { () + 1 } else { 1 }) { () + 1; check<succeeds>{fail} }; r }",
    );
    expect(shown(report).map(([message, , example]) => [message, example])).toEqual([
      [
        "declared <decides>, but this function may get stuck: for is stuck: some item of x is an integer, a character, a tuple, a function or a reference, on which its body is stuck.",
        "(1,)",
      ],
    ]);
  });

  it("finds an example stuck in a helper the filter calls", () => {
    const report = checked(
      "g(n: any) := n + 1; f(x: tuple)<decides> := { r := for (c: x; g[c]) { 1 }; r }",
    );
    expect(shown(report).map(([, , example]) => example)).toEqual(["((),)"]);
    expect(
      new Machine(parse("g(n: any) := n + 1; for (c: ((),); g[c]) { 1 }")).run(5_000).status,
    ).toBe("stuck");
  });

  it("is stuck where a filter is stuck on an item and nothing fails", () => {
    const report = checked("f(x: tuple)<decides> := { r := for (c: x; c + 1 > 0) { c }; r }");
    expect(shown(report).map(([, , example]) => example)).toEqual(["((),)"]);
  });

  it("takes one success of a filter that chooses, and gives up on two", () => {
    expect(
      checked(
        `f(x: tuple)<decides> := { ${ints}r := for (c: x; one{ (c > 0) | (c > 1) }) { c }; r }`,
      ).verdict,
    ).toBe("proved");
    expect(
      kinds(
        checked(`f(x: tuple)<decides> := { ${ints}r := for (c: x; ((c > 0) | (c > 1))) { c }; r }`),
      ),
    ).toEqual([
      "Verify does not model this for over x, a tuple of unknown length: its filter keeps an item 2 times.",
    ]);
  });

  it("scopes a filter's names over the body, and waits on outer values as a run does", () => {
    expect(
      checked(`f(x: tuple)<decides> := { ${ints}r := for (c: x; d := c + 1; d > 0) { d }; r }`)
        .verdict,
    ).toBe("proved");
    // A filter may not bind an outer variable: the for waits, and says nothing.
    expect(
      kinds(
        checked(`f(x: tuple)<decides> := { exists y { ${ints}r := for (c: x; y = c) { c }; r } }`, [
          waits,
        ]),
      ),
    ).toEqual(["for-waits"]);
    // One the program binds later wakes it, but binding it is a step taken
    // while the for waits on it: the world says nothing (rule D).
    expect(
      kinds(
        checked(
          `f(x: tuple)<decides> := { exists y { ${ints}r := for (c: x; c > y) { c }; y = 0; r } }`,
          ["it ends with an approximation of verify's own unresolved"],
        ),
      ),
    ).toEqual(["unresolved"]);
  });

  it("splits cells on the filter's and the body's conditions alike, and runs a for in the filter", () => {
    expect(
      checked(
        `f(x: tuple)<decides> := { ${ints}r := for (c: x; c > 0) { if (c > 5) then { c } else { 0 } }; r }`,
      ).verdict,
    ).toBe("proved");
    expect(
      checked(`f(x: tuple)<decides> := { ${ints}r := for (c: x; for (d: x) { int[d] }) { c }; r }`)
        .verdict,
    ).toBe("proved");
  });

  it("checks the tail forms: matched against the result, and all{…}", () => {
    expect(checked(`f(x: tuple)<decides> := { ${ints}for (c: x; c > 0) { c + 1 } }`).verdict).toBe(
      "proved",
    );
    expect(checked(`f(x: tuple)<decides> := { ${ints}for (c: x; c > 0) { c } }`).verdict).toBe(
      "proved",
    );
    expect(
      checked(`f(x: tuple)<decides> := { ${ints}r := all{ c: x; c > 0; c }; r }`).verdict,
    ).toBe("proved");
    const any = checked("f(x: tuple)<decides> := { for (c: x; c > 0) { c } }");
    expect(shown(any).map(([, , example]) => example)).toEqual(["((),)"]);
  });
});
