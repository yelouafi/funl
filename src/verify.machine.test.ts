import { describe, expect, it } from "vite-plus/test";
import { infer } from "./infer.ts";
import { DEFAULT_VERIFY_LIMITS, Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { ARGUMENT, ask, assume, newWorld, witness } from "./world.ts";
import type { Question } from "./world.ts";
import { replay } from "./verify.replay.ts";
import { verify } from "./verify.ts";

/*
 * Verify as a mode of the machine (docs/verify-machine.md), stage 1: skolems
 * and worlds. Each program defines `f`; `checked` verifies it and replays a
 * witness of every finished world on the ordinary machine, so a verdict here
 * is also a statement about real runs.
 */

function checked(definitions: string) {
  const { report, replayed, mismatches } = replay(definitions, "f");
  expect(mismatches).toEqual([]);
  // Every function here has at least one world a witness can stand for.
  expect(replayed).toBeGreaterThan(0);
  return report;
}

/** infer's diagnostics for the same definitions, to show where the two differ. */
function inferred(definitions: string): string[] {
  return infer(parse(`${definitions}; 0`)).diagnostics.map((diagnostic) => diagnostic.message);
}

describe("verify, machine mode: a case split where the analysis joins", () => {
  it("counts across alternatives that cover every argument (one-cover)", () => {
    const source = "f := (x: int)<succeeds> => one{ (x > 5; 1) | (x <= 5; 2) }";
    expect(checked(source).verdict).toBe("proved");
    expect(inferred(source)).toEqual(["declared <succeeds>, but this function may fail"]);
  });

  it("sees that alternatives exclude each other (exclusive)", () => {
    const source = "f := (x: int)<decides> => { (x > 5; 1) | (x < 3; 2) }";
    expect(checked(source).verdict).toBe("proved");
    expect(inferred(source)).toEqual([
      "declared <decides>, but this function may give several results",
    ]);
  });

  it("still rejects alternatives that overlap", () => {
    const report = checked("f := (x: int)<decides> => { (x > 5; 1) | (x > 3; 2) }");
    expect(report.verdict).toBe("violated");
    expect(report.findings.map((finding) => finding.message)).toEqual([
      "declared <decides>, but this function may give several results",
    ]);
  });

  it("runs both sides of an if: the assumption splits the world, not the condition's search", () => {
    const report = checked("f := (x: int)<succeeds> => if (x > 0) then { 1 } else { 2 }");
    expect(report.verdict).toBe("proved");
    const calls = report.worlds.filter((world) => world.check !== null);
    expect(calls.map((world) => world.assumptions.at(-1))).toEqual(["0 < x", "x <= 0"]);
  });

  it("knows a constant: x := (1 | 5); x = 3 has no result", () => {
    const body = "{ x := (1 | 5); x = 3 }";
    expect(checked(`f := (u: int)<fails> => ${body}`).verdict).toBe("proved");
    expect(inferred(`f := (u: int)<fails> => ${body}`)).toEqual([
      "declared <fails>, but this function may succeed",
    ]);
    expect(checked(`f := (u: int)<decides> => ${body}`).verdict).toBe("proved");
    const succeeds = checked(`f := (u: int)<succeeds> => ${body}`);
    // Not "may fail": every call fails.
    expect(succeeds.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function fails",
    ]);
  });

  it("wakes a comparison that waited for a variable, once it is bound to the argument (unbound)", () => {
    const source =
      "f := (x: int)<succeeds> => exists y { if (x > 5) then { y > 3; y = x; 0 } else { 0 } }";
    expect(checked(source).verdict).toBe("proved");
    expect(inferred(source)).toEqual(["declared <succeeds>, but this function may fail"]);
  });

  it("follows a call into its body (call-result)", () => {
    const source = "g := (n: int)<succeeds> => n + 1; f := (x: int)<succeeds> => { g(x) > x; 0 }";
    expect(checked(source).verdict).toBe("proved");
    expect(inferred(source)).toEqual(["declared <succeeds>, but this function may fail"]);
  });
});

describe("verify, machine mode: assumptions", () => {
  it("does not split on what the path condition implies", () => {
    const implied = checked("f := (x: int)<succeeds> => if (x > 5) then { x > 3; x } else { 0 }");
    expect(implied.verdict).toBe("proved");
    // x > 3 under x > 5: the copy assuming x <= 3 is discharged before it exists.
    expect(implied.worlds.map((world) => world.assumptions)).toEqual([
      ["x is an integer", "5 < x"],
      ["x is an integer", "x <= 5"],
      ["x is not an integer"],
    ]);
    const not = checked("f := (x: int)<succeeds> => if (x > 5) then { x > 6; x } else { 0 }");
    expect(not.verdict).toBe("violated");
    const [finding] = not.findings;
    expect(finding?.assumptions).toEqual(["x is an integer", "5 < x", "x <= 6"]);
    expect(finding?.witness).toBe("6");
  });

  it("does not bind the argument: x = 3 holds only where it is assumed", () => {
    const report = checked("f := (x: int)<succeeds> => { x = 3 }");
    expect(report.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function may fail",
    ]);
    expect(report.findings[0]?.assumptions).toEqual(["x is an integer", "x ≠ 3"]);
  });

  it("computes with a value the assumptions fix (Dec8a)", () => {
    const source =
      "g := (x: int)<decides> => { x = 666; x }; f := (z: g)<succeeds> => { 708 - z = 42 }";
    expect(checked(source).verdict).toBe("proved");
  });

  it("keeps x + 1 a term the facts understand", () => {
    expect(checked("f := (x: int)<succeeds> => { x + 1 > x; x }").verdict).toBe("proved");
    expect(checked("f := (x: int)<succeeds> => { y := x - 2; y + 2 = x; x }").verdict).toBe(
      "proved",
    );
  });

  it("matches a tuple parameter against a tuple of skolems named by the pattern", () => {
    const report = checked(
      "f := (x: int, y: int)<succeeds> => if (x < y) then { y > x; 0 } else { 0 }",
    );
    expect(report.verdict).toBe("proved");
    expect(report.worlds[0]?.assumptions).toEqual([
      "argument is a tuple of 2",
      "x is an integer",
      "y is an integer",
      "x < y",
    ]);
  });

  it("indexes a tuple by the argument, one world per item", () => {
    const decides = checked("f := (i: int)<decides> => { t := (10, 20); t[i] }");
    expect(decides.verdict).toBe("proved");
    const succeeds = checked("f := (i: int)<succeeds> => { t := (10, 20); t[i] }");
    expect(succeeds.verdict).toBe("violated");
    expect(succeeds.findings[0]?.assumptions).toEqual(["i is an integer", "i ≠ 0", "i ≠ 1"]);
  });

  it("does not let facts inside all escape as facts about every argument (all-escape)", () => {
    const report = checked("f := (x: int)<succeeds> => { all{ x > 5 }; x > 3; x }");
    expect(report.verdict).toBe("violated");
    expect(report.findings[0]?.assumptions).toEqual(["x is an integer", "x <= 5", "x <= 3"]);
  });
});

describe("verify, machine mode: stuck worlds", () => {
  it("reports a comparison on a variable nothing binds (T44)", () => {
    const report = checked(
      "f := (x: int)<succeeds> => { exists y { if (y > 1) then { y = 1 } else { y = 2 }; y } }",
    );
    expect(report.verdict).toBe("stuck");
    expect(report.findings.map((finding) => finding.kind)).toEqual(["stuck"]);
    expect(
      inferred(
        "f := (x: int)<succeeds> => { exists y { if (y > 1) then { y = 1 } else { y = 2 }; y } }",
      ),
    ).toEqual([]);
  });

  it("reports a comparison on an argument that need not be an integer (Rec2)", () => {
    const report = checked("f := (n)<succeeds> => if (0 < n) then { n + f(n - 1) } else { 0 }");
    expect(report.verdict).toBe("stuck");
    const [finding] = report.findings;
    expect(finding?.message).toBe(
      "declared <succeeds>, but this function may get stuck: < only accepts integers.",
    );
    expect(finding?.assumptions).toEqual(["n is not an integer"]);
  });

  it("reports arithmetic on a tuple (T4)", () => {
    const report = checked("f := (x: int)<succeeds> => x + ()");
    expect(report.verdict).toBe("stuck");
    expect(report.findings[0]?.message).toContain("+ only accepts integers.");
  });

  it("does not blame the body for a parameter type that gets stuck", () => {
    // nat compares its argument without asking that it is an integer.
    const report = checked(
      "nat := (n => { n >= 0; n }); f := (x: nat)<succeeds> => { x + 1 > 0; x }",
    );
    expect(report.verdict).toBe("proved");
    expect(report.notes).toEqual([
      "The parameter's matches may get stuck: >= only accepts integers. + only accepts integers. > needs two known integer operands.",
    ]);
  });
});

describe("verify, machine mode: unknown is not a verdict", () => {
  it("runs out of assumptions on recursion, which stage 1 does not summarize", () => {
    const report = checked(
      "f := (n: int)<succeeds> => if (n < 1) then { 0 } else { n + f(n - 1) }",
    );
    expect(report.verdict).toBe("unknown");
    expect(report.findings).toEqual([]);
    expect(report.unknown).toEqual([
      `Budget: more than ${DEFAULT_VERIFY_LIMITS.assumptions} assumptions on one path.`,
    ]);
  });

  it.each([
    [
      "steps",
      { ...DEFAULT_VERIFY_LIMITS, steps: 10 },
      "Budget: more than 10 steps in one verification.",
    ],
    [
      "worlds",
      { ...DEFAULT_VERIFY_LIMITS, worlds: 2 },
      "Budget: more than 2 worlds in one verification.",
    ],
    [
      "assumptions",
      { ...DEFAULT_VERIFY_LIMITS, assumptions: 1 },
      "Budget: more than 1 assumptions on one path.",
    ],
  ] as const)("gives unknown past its budget of %s", (_, limits, reason) => {
    const program = parse("f := (x: int)<succeeds> => if (x > 5) then { x > 6; x } else { 0 }; 0");
    const [report] = verify(program, { limits }).functions;
    expect(report?.verdict).toBe("unknown");
    expect(report?.unknown).toEqual([reason]);
  });

  it("gives unknown when the run's own budget ends first", () => {
    const program = parse("f := (x: int)<succeeds> => if (x > 5) then { 1 } else { 0 }; 0");
    const [report] = verify(program, { steps: 12 }).functions;
    expect(report?.verdict).toBe("unknown");
  });

  it("gives unknown at a reference, and for a function the run never makes", () => {
    const program = parse(
      "f := (x: int)<succeeds> => { var c := x; c }; g := (u: int)<succeeds> => { h := (v: int)<succeeds> => v; 0 }; 0",
    );
    const [f, g, h] = verify(program).functions;
    expect(f?.verdict).toBe("unknown");
    expect(f?.unknown).toEqual(["Verify does not model references yet."]);
    expect(g?.verdict).toBe("proved");
    // As in the authors' rewriter, a function made inside a verify is not verified there.
    expect(h?.unknown).toEqual(["The run made no closure of this function."]);
  });
});

describe("verify, machine mode: the machine around it", () => {
  const source = "f := (x: int)<succeeds> => one{ (x > 5; 1) | (x <= 5; 2) }; (f[1] | f[9])";

  it("leaves an ordinary run alone", () => {
    const machine = new Machine(parse(source));
    const result = machine.run();
    expect(result.answers.map((answer) => answer.text)).toEqual(["2", "1"]);
    expect(machine.verifications()).toEqual([]);
  });

  it("gives the program the same answers while verifying", () => {
    const machine = new Machine(parse(source), { verify: DEFAULT_VERIFY_LIMITS });
    const result = machine.run();
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(["2", "1"]);
    expect(machine.verifications().map((verification) => verification.ended)).toEqual([true]);
  });

  it("peeks the step it then takes, across world splits", () => {
    const machine = new Machine(
      parse("f := (x: int)<succeeds> => { y := x * x; if (y > 5) then { 1 } else { 0 } }; 0"),
      { verify: DEFAULT_VERIFY_LIMITS },
    );
    for (;;) {
      const peeked = machine.peek();
      const taken = machine.step();
      expect(peeked).toEqual(taken);
      if (taken === null) break;
    }
  });
});

describe("worlds", () => {
  const x = (offset = 0n) => ({ variable: ARGUMENT, offset });
  const constant = (value: bigint) => ({ variable: null, offset: value });
  const integer: Question = { kind: "is", skolem: ARGUMENT, is: "int" };
  const above5: Question = {
    kind: "compare",
    comparison: { left: constant(5n), relation: "<", right: x() },
  };
  const above3: Question = {
    kind: "compare",
    comparison: { left: constant(3n), relation: "<", right: x() },
  };

  function assumed(question: Question, answer: boolean, world = newWorld("x")) {
    const next = assume(world, question, answer);
    if (next === "unsat") throw new Error("unsat");
    return next;
  }

  it("answers what its assumptions settle, and only that", () => {
    const world = assumed(above5, true, assumed(integer, true));
    expect(ask(newWorld("x"), integer)).toBe("unknown");
    expect(ask(world, integer)).toBe("true");
    expect(ask(world, above3)).toBe("true");
    expect(ask(assumed(above3, true), above5)).toBe("unknown");
  });

  it("discharges assumptions that cannot hold together", () => {
    const world = assumed(above5, true, assumed(integer, true));
    expect(assume(world, above3, false)).toBe("unsat");
    expect(assume(assumed(integer, false), integer, true)).toBe("unsat");
    const pair: Question = { kind: "tuple", skolem: ARGUMENT, length: 2, names: ["a", "b"] };
    expect(assume(assumed(pair, false), pair, true)).toBe("unsat");
    expect(assume(assumed(integer, true), pair, true)).toBe("unsat");
  });

  it("draws a witness from a path condition", () => {
    expect(witness(assumed(above3, false, assumed(integer, true)))).toBe("0");
    expect(witness(assumed(above5, true, assumed(integer, true)))).toBe("6");
    expect(witness(assumed(integer, false))).toBe("()");
    const pair: Question = { kind: "tuple", skolem: ARGUMENT, length: 2, names: ["a", "b"] };
    expect(witness(assumed(pair, true))).toBe("(0, 0)");
  });
});
