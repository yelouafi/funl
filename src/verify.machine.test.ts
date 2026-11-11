import { describe, expect, it } from "vite-plus/test";
import { examples } from "./examples.ts";
import { infer } from "./infer.ts";
import { DEFAULT_VERIFY_LIMITS, Machine } from "./machine.ts";
import type { RunResult } from "./machine.ts";
import { parse } from "./parser.ts";
import { ARGUMENT, ask, assume, computedInteger, newWorld, witness, witnesses } from "./world.ts";
import type { Question, World } from "./world.ts";
import { GRID_ARGUMENTS, grid, runsOver } from "./verify.grid.ts";
import { replay } from "./verify.replay.ts";
import { verify } from "./verify.ts";

/*
 * Verify as a mode of the machine (docs/verify-machine.md): skolems and
 * worlds (stage 1), and calls taken by declaration (stage 2). Each program
 * defines `f`; `checked` verifies it and holds the verdict to real runs with
 * both oracles: every finished world is replayed on its witnesses, but the
 * worlds listed in `unreplayed` with the reason, and a function reported
 * proved keeps its effect over the grid of arguments, where the grid applies.
 */

const BY_DECLARATION = "its path takes a call by its declaration";
const NO_REFERENCE = "it needs a reference from outside the call, which has no source";
const NO_WITNESS = "no integers satisfying its facts were found";

function checked(definitions: string, unreplayed: readonly string[] = []) {
  const { report, mismatches, skipped } = replay(definitions, "f");
  expect(mismatches).toEqual([]);
  expect(skipped.map((world) => world.reason)).toEqual(unreplayed);
  expect(grid(definitions, "f").violations).toEqual([]);
  return report;
}

/** How the ordinary machine ends on a program. */
function ending(source: string): RunResult["status"] {
  return new Machine(parse(source)).run(20_000).status;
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

  it("discharges a copy whose assumption only assuming it shows cannot hold", () => {
    // x, y, z in 0..1 with x ≠ y and y ≠ z force x = z. Asked, the solver
    // leaves `x < z` open; assumed, its bounds sharpen the disequalities
    // into a contradiction, and that copy stands for no argument.
    const report = checked(
      "f := (x: int, y: int, z: int)<decides> => { x >= 0; x <= 1; y >= 0; y <= 1; z >= 0; z <= 1; if (x = y) then { fail } else { if (y = z) then { fail } else { x < z; 1 } } }",
    );
    expect(report.verdict).toBe("proved");
    const discharged = report.worlds.filter((world) => world.dropped === "discharged");
    expect(discharged.map((world) => world.diagnostic)).toEqual([
      "Discharged: x < z contradicts the assumptions.",
    ]);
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
    const report = checked("f := (n)<succeeds> => if (0 < n) then { n + f(n - 1) } else { 0 }", [
      BY_DECLARATION,
    ]);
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
  it("runs out of assumptions on a path that keeps asking", () => {
    // Inlined calls, each asking one more question of the argument.
    const step = (name: string, next: string) =>
      `${name} := (n: int) => if (n < 1) then { 0 } else { ${next}[n - 1] }`;
    const chain = Array.from({ length: 40 }, (_, index) => step(`g${index}`, `g${index + 1}`));
    const report = checked(
      `g40 := (n: int) => 0; ${chain.reverse().join("; ")}; f := (x: int)<succeeds> => g0[x]`,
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
    // A peek runs on a copy with a world of its own: the product it names
    // there is not named in the world it was copied from.
    const worlds = machine.verifications().flatMap((verification) => verification.worlds);
    const calls = worlds.filter((world) => world.check !== null);
    expect(calls.map((world) => world.world?.computed.size)).toEqual([1, 1]);
  });

  it("checks ahead of a fork on a world of its own", () => {
    // Before the fork, `x * x` is tried on a scratch copy, which names a
    // skolem for the product. Each alternative then names its own: two in
    // the world, not three.
    const [report] = verify(
      parse("f := (x: int)<decides> => { y := (1 | 2); z := x * x; y = 1; z }; 0"),
    ).functions;
    const calls = report?.worlds.filter((world) => world.check !== null) ?? [];
    expect(calls.map((world) => world.world?.computed.size)).toEqual([2]);
  });

  it("gives each alternative of a parameter's match a world of its own", () => {
    const source = "t := (n => { int[n]; (n | n) }); f := (x: t)<succeeds> => { y := x * x; 1 }";
    const [report] = verify(parse(`${source}; 0`)).functions;
    const calls = report?.worlds.filter((world) => world.check !== null) ?? [];
    // One product each: what one alternative names, the other does not hold.
    expect(calls.map((world) => world.world?.computed.size)).toEqual([1, 1]);
  });

  it("never changes what the program itself does", () => {
    // A world stuck for good (nat on a tuple) keeps its verification from
    // ending; the program's branch ends as it would without it.
    const stuckWorld = parse("nat := (n => { n >= 0; n }); h := (m: nat)<succeeds> => m + 1");
    const programs = [...Object.entries(examples), ["stuck world", stuckWorld] as const];
    for (const [name, program] of programs) {
      const plain = new Machine(program).run(5_000);
      const verifying = new Machine(program, { verify: DEFAULT_VERIFY_LIMITS }).run(
        plain.status === "limited" ? 5_000 : 200_000,
      );
      const outcome = (result: RunResult) => ({
        status: result.status,
        answers: result.answers.map((answer) => answer.text),
        branches: result.snapshot.branches.map((branch) => [
          branch.id,
          branch.status,
          branch.output,
        ]),
      });
      // A run cut short is cut at another point of the program: only its status compares.
      if (plain.status === "limited") expect([name, verifying.status]).toEqual([name, "limited"]);
      else expect([name, outcome(verifying)]).toEqual([name, outcome(plain)]);
    }
  });
});

describe("verify, machine mode: a symbolic step is the concrete step it stands for", () => {
  // A value equals itself unless a function is in it, which is not compared:
  // of a tuple of unknown length nothing says there is none.
  it.each([
    ["x = x", "f := (x: tuple)<succeeds> => { x = x; 1 }"],
    ["through an alias", "f := (x: tuple)<succeeds> => { y := x; y = x; 1 }"],
    ["inside a tuple", "f := (x: tuple)<succeeds> => { (x, 1) = (x, 1); 1 }"],
    ["collected", "f := (x: tuple)<succeeds> => { all{x} = (x,); 1 }"],
    ["as a condition", "f := (x: tuple)<succeeds> => if (x = x) then { 1 } else { 1 }"],
  ])("does not match a tuple of unknown length with itself: %s", (_, source) => {
    const report = checked(source);
    expect(report.verdict).toBe("unknown");
    expect(report.unknown[0]).toContain("its items may hold functions");
    // What "proved" would have missed.
    expect(ending(`${source}; f[((q => q),)]`)).toBe("stuck");
  });

  it("splits an unknown value equated with itself on what it is", () => {
    // An item of a tuple argument is any value: an integer matches itself, a function is stuck.
    const report = checked("f := (a, b)<succeeds> => { a = a; 1 }", [NO_REFERENCE]);
    expect(report.verdict).toBe("stuck");
    const [finding] = report.findings;
    expect(finding?.message).toContain("Function equality is outside this subset.");
    expect(finding?.assumptions).toEqual([
      "argument is a tuple of 2",
      "a is not an integer",
      "a is a function",
    ]);
    expect(finding?.witness).toBe("((q => q), 0)");
    expect(checked("f := (x: int)<succeeds> => { x = x; 1 }").verdict).toBe("proved");
  });

  it("indexes by a value that is not an integer as the machine does: a choice, not a failure", () => {
    // The choice over positions waits behind `r[0]`, which waits for good:
    // the call is stuck, where failing at once would have made it fail.
    const source = "f := (x)<decides> => { r := all{ x > 0 }; r[0]; (10, 20, 30)[x] }";
    const report = checked(source);
    expect(report.verdict).toBe("stuck");
    expect(report.findings[0]?.assumptions).toEqual(["x is not an integer"]);
    expect(ending(`${source}; f[()]`)).toBe("stuck");
    // With nothing ahead of it, each position fails and so does the call.
    expect(checked("f := (x)<decides> => (10, 20, 30)[x]").verdict).toBe("proved");
  });
});

describe("verify, machine mode: replay draws witnesses that solve the path condition", () => {
  const integer: Question = { kind: "is", skolem: ARGUMENT, is: "int" };
  const x = { variable: ARGUMENT, offset: 0n };
  const constant = (value: bigint) => ({ variable: null, offset: value });
  function assumed(world: World, question: Question, answer = true): World {
    const next = assume(world, question, answer);
    if (next === "unsat") throw new Error("unsat");
    return next;
  }
  const integerWorld = assumed(newWorld("x"), integer);

  it("takes integers from the facts' bounds: at the ends and inside", () => {
    const above: Question = {
      kind: "compare",
      comparison: { left: constant(100n), relation: "<", right: x },
    };
    const below: Question = {
      kind: "compare",
      comparison: { left: x, relation: "<", right: constant(104n) },
    };
    expect(witnesses(assumed(integerWorld, above))).toEqual({
      kind: "found",
      arguments: ["101", "151", "102", "150"],
    });
    expect(witnesses(assumed(assumed(integerWorld, above), below))).toEqual({
      kind: "found",
      arguments: ["101", "103", "102"],
    });
  });

  it("computes a computed skolem, so facts about it are checked on real values", () => {
    // y = x * 2 with y > 7: x is not bounded by the facts, only y is.
    const [world, doubled] = computedInteger(integerWorld, "(x * 2)", {
      operator: "*",
      left: x,
      right: constant(2n),
    });
    if (doubled.kind !== "skolem") throw new Error("a product of an unknown is a skolem");
    const large: Question = {
      kind: "compare",
      comparison: {
        left: constant(7n),
        relation: "<",
        right: { variable: doubled.id, offset: 0n },
      },
    };
    const found = witnesses(assumed(world, large));
    expect(found).toEqual({ kind: "found", arguments: ["50", "49"] });
  });

  it("varies what the assumptions leave open: kinds, lengths, and tuples holding functions", () => {
    expect(witnesses(newWorld("x"))).toEqual({
      kind: "found",
      arguments: ["0", "()", "(q => q)", "((q => q),)"],
    });
    expect(
      witnesses(assumed(newWorld("x"), { kind: "is", skolem: ARGUMENT, is: "tuple" })),
    ).toEqual({
      kind: "found",
      arguments: ["()", "((q => q),)", "(0, (1, 2))", "(1, 2, 3)"],
    });
  });

  it("replays worlds with computed skolems and with far bounds", () => {
    for (const source of [
      "f := (x: int)<succeeds> => if (x > 100) then { 1 } else { 2 }",
      "f := (x: int)<succeeds> => { y := 0 - x; if (y > 3) then { 1 } else { 2 } }",
      "f := (x: int)<succeeds> => { y := x * 2; if (y > 7) then { 1 } else { 2 } }",
      "f := (x: int, y: int)<succeeds> => { d := x - y; if (d > 2) then { 1 } else { 2 } }",
    ]) {
      const { report, replayed, skipped, mismatches } = replay(source, "f");
      expect(report.verdict).toBe("proved");
      expect(mismatches).toEqual([]);
      expect(skipped).toEqual([]);
      // Every world: both sides of the if, and the argument the parameter rejects.
      expect(replayed).toBe(report.worlds.length);
    }
  });

  it("checks the effect once per alternative of a parameter's match, and says so", () => {
    // As the authors' `u ⇝ at` outside the check, and as the analysis does:
    // each alternative's body gives one result, and a call gives two.
    const source = "t := (n => (n | n)); f := (x: t)<succeeds> => 1";
    const perAlternative =
      "the parameter's matches made a choice: a call's count is the sum over its alternatives";
    const report = checked(source, [perAlternative, perAlternative]);
    expect(report.verdict).toBe("proved");
    expect(report.notes).toEqual([
      "The parameter's matches make a choice: the effect is checked for each alternative, so a call gives the body's results once per alternative.",
    ]);
    expect(inferred(source)).toEqual([]);
  });
});

describe("verify, machine mode: arithmetic keeps the bounds its operands give", () => {
  it("bounds a negation, a difference, a sum and a product", () => {
    for (const body of [
      "if (x > 0) then { 0 - x < 0; 1 } else { 2 }",
      "if (x > 2) then { x * 3 > 8; 1 } else { 2 }",
      "if (x >= 0) then { x * x >= 0; x + x >= x; 1 } else { x * x >= 0; 2 }",
    ]) {
      expect([body, checked(`f := (x: int)<succeeds> => ${body}`).verdict]).toEqual([
        body,
        "proved",
      ]);
    }
  });

  it("knows no more than bounds: a finding on a path no argument takes has no witness", () => {
    // (0 - x) + x is 0, which difference bounds do not say. Conservative, as
    // the analysis is; replay lists the world, since no argument reaches it.
    const report = checked(
      "f := (x: int)<succeeds> => if (x > 0) then { y := 0 - x; y + x = 0; 1 } else { 2 }",
      [NO_WITNESS],
    );
    expect(report.verdict).toBe("violated");
    expect(report.findings[0]?.witness).toBeNull();
  });

  it("bounds a difference by its operands, each way", () => {
    // y in 1..5: x - y is between x - 5 and x - 1.
    const source =
      "f := (x: int, y: int)<succeeds> => if (y > 0; y < 6) then { x - y >= x - 5; x - y < x; 1 } else { 2 }";
    expect(checked(source).verdict).toBe("proved");
  });

  it("relates a product to an operand only where the other is at least 1", () => {
    // y >= -3 says nothing of x * y against x: (1, 0) breaks it.
    const report = checked(
      "f := (x: int, y: int)<succeeds> => if (x >= 0; y >= -3) then { x * y >= x; 1 } else { 2 }",
    );
    expect(report.verdict).toBe("violated");
  });

  it.each([
    ["x >= 0; y <= 0", "x * y <= 0", "proved"],
    ["x <= 0; y <= 0", "x * y >= 0", "proved"],
    ["x >= 2; y >= 3", "x * y >= 6", "proved"],
    ["x >= 2; y >= 3", "x * y >= 7", "violated"],
    // One sign alone says nothing of a product.
    ["y >= 0", "x * y >= 0", "violated"],
    ["x >= -2; x <= 3; y >= -1; y <= 4", "x * y >= -8; x * y <= 12", "proved"],
    ["x >= -2; x <= 3; y >= -1; y <= 4", "x * y >= -7", "violated"],
    ["x >= 1; x <= 2", "x + y >= y + 1; x + y <= y + 2", "proved"],
    ["x >= 1; x <= 2", "x + y >= y + 2", "violated"],
    ["y >= 1; y <= 2", "x + y >= x + 1; x + y <= x + 2", "proved"],
    ["y >= 1; y <= 2", "x - y <= x - 2", "violated"],
  ])(
    "bounds a sum or a product no further than its operands allow: %s gives %s",
    (given, claim, verdict) => {
      const source = `f := (x: int, y: int)<succeeds> => if (${given}) then { ${claim}; 1 } else { 2 }`;
      expect(checked(source).verdict).toBe(verdict);
    },
  );

  it("knows a difference the facts fix: x - y under x = y", () => {
    const source = "f := (x: int, y: int)<succeeds> => if (x = y) then { x - y = 0; 1 } else { 2 }";
    expect(checked(source).verdict).toBe("proved");
  });
});

describe("verify, machine mode: a call taken by its declaration", () => {
  const nat = "nat := (n => { n >= 0; n }); ";

  it("takes a declared range for the body, and discharges results the range rejects", () => {
    const source = `${nat}g := (n: int)<succeeds>: nat => n * n; f := (x: int)<succeeds> => { g(x) >= 0; 1 }`;
    const report = checked(source, [BY_DECLARATION]);
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => [world.dropped, world.assumptions])).toEqual([
      [null, ["x is an integer", "g[x] is an integer", "0 <= g[x]"]],
      ["discharged", ["x is an integer", "g[x] is an integer", "g[x] < 0"]],
      // nat on a result that is not an integer never finishes: g did not return it.
      ["discharged", ["x is an integer", "g[x] is not an integer"]],
      [null, ["x is not an integer"]],
    ]);
    expect(report.relies.map((lambda) => lambda.range !== undefined)).toEqual([true]);
  });

  it("passes relative to the declaration even when the callee breaks it", () => {
    const source = `${nat}g := (n: int)<succeeds>: nat => n - 5; f := (x: int)<succeeds> => { g(x) >= 0; 1 }`;
    const [g, f] = verify(parse(`${source}; 0`)).functions;
    expect(g?.verdict).toBe("violated");
    expect(f?.verdict).toBe("proved");
    // The grid does not hold f to runs: what f relies on is not proved.
    expect(grid(source, "f").inapplicable).toBe("it relies on a declaration that is not proved");
    expect(runsOver(source, "f", ["3"]).violations).toHaveLength(1);
  });

  it("still runs the parameter's matches, before the declaration is used", () => {
    const outside = checked(
      `${nat}half := (n: nat)<succeeds>: nat => n; f := (x: int)<succeeds> => half(x)`,
      [BY_DECLARATION],
    );
    expect(outside.verdict).toBe("violated");
    expect(outside.findings[0]?.assumptions).toEqual(["x is an integer", "x < 0"]);
    // A range that accepts nothing discharges the calls that return, not the
    // call outside the domain, which fails as it would in a run.
    const never = checked(
      `${nat}g := (n: nat)<succeeds>: (r => fail) => n; f := (x: int)<succeeds> => g(x)`,
    );
    expect(never.verdict).toBe("violated");
    expect(never.findings[0]?.assumptions).toEqual(["x is an integer", "x < 0"]);
  });

  it("splits the world on whether a <decides> call returns", () => {
    const g = `${nat}g := (n: int)<decides>: nat => { n > 0; n }; `;
    const both = checked(
      `${g}f := (x: int)<succeeds> => if (y := g[x]) then { y >= 0; 1 } else { 2 }`,
      [BY_DECLARATION, BY_DECLARATION],
    );
    expect(both.verdict).toBe("proved");
    const fails = checked(`${g}f := (x: int)<succeeds> => g[x]`, [BY_DECLARATION, BY_DECLARATION]);
    expect(fails.findings.map((finding) => [finding.message, finding.assumptions])).toEqual([
      ["declared <succeeds>, but this function may fail", ["x is an integer", "g[x] fails"]],
    ]);
  });

  it("uses the range's result, not its input, and what the range captured", () => {
    // range-shift: the range checks k > 0 and returns k - 10.
    const shifted = checked(
      "t := (k => { k > 0; k - 10 }); g := (n: int)<succeeds>: t => 5; f := (x: int)<succeeds> => { y := g(x); y > 0; y }",
      [BY_DECLARATION, BY_DECLARATION],
    );
    expect(shifted.verdict).toBe("violated");
    // A range that mentions the parameter relates the result to the argument.
    const related = checked(
      "g := (n: int)<succeeds>: (r => { r > n; r }) => n + 1; f := (x: int)<succeeds> => { g(x) > x; 0 }",
      [BY_DECLARATION],
    );
    expect(related.verdict).toBe("proved");
  });

  it("runs the body instead when the argument holds an unknown", () => {
    // The body of g could bind y, which no declaration says: the call is inlined.
    const g = `${nat}g := (n)<succeeds>: nat => 1; `;
    for (const body of ["exists y { g[y] }", "exists y { r := g[y]; y = x; r }"]) {
      const report = checked(`${g}f := (x: int)<succeeds> => ${body}`);
      expect(report.verdict).toBe("proved");
      expect(report.relies).toEqual([]);
    }
    // Here it does bind it: y is 5 when `y = 6` runs, in a run and in the world.
    const binds = checked(
      "g := (n)<succeeds>: int => { n = 5; 1 }; f := (x: int)<succeeds> => exists y { g[y]; y = 6; 1 }",
    );
    expect(binds.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function fails",
    ]);
  });

  it("runs the body when a function in the argument captures an unknown", () => {
    // g calls k, which binds the caller's y: an effect a declaration does not show.
    const source =
      "g := (k: type{(:int)<succeeds> => :int})<succeeds>: int => { k[0]; 1 }; f := (x: int)<succeeds> => exists y { g[(q => { y = 5; q })]; y = 6; 1 }";
    const report = checked(source);
    expect(report.verdict).toBe("violated");
    expect(ending(`${source}; f(0)`)).toBe("error");
  });

  it("never takes a closure made inside the verification by its term's declaration", () => {
    // No verification checks such a closure. Its declaration may be false…
    const inner = checked(
      "f := (x: int)<succeeds> => { g := (a: int)<succeeds>: (r => { r > x; r }) => a; g[x] > x; 1 }",
    );
    expect(inner.verdict).toBe("violated");
    // …or true of the closures the program made, and not of this one.
    const factory =
      "mk := (c => (n: int)<succeeds>: int => { c = 5; 1 }); h := mk[5]; f := (x: int)<succeeds> => (mk[6])[x]";
    expect(checked(factory).verdict).toBe("violated");
    const [made] = verify(
      parse(
        "mk := (c => (n: int)<succeeds> => if (n = 0) then { c = 5; 1 } else { (mk[6])[0] }); h := mk[5]; 0",
      ),
    ).functions;
    expect(made?.verdict).toBe("unknown");
    expect(made?.unknown[0]).toContain("made inside the verification");
  });

  it("is unknown when what it relies on has results that hold unknowns, or no verdict", () => {
    // g gives one result, an unknown: f's two alternatives both match it.
    const open =
      "g := (a: int)<succeeds>: (r => r) => exists y { y }; f := (x: int)<decides> => { r := g[x]; (r = 1; 10) | (r = 2; 20) }";
    const [g, f] = verify(parse(`${open}; 0`)).functions;
    expect([g?.verdict, g?.knownResults]).toEqual(["proved", false]);
    expect(f?.verdict).toBe("unknown");
    expect(f?.unknown).toEqual([
      "It takes a call by the declaration of a function whose results may hold unknowns.",
    ]);
    expect(runsOver(open, "f", ["0"]).violations).toHaveLength(1);
    // The same through recursion: the function relies on itself.
    const recursive = checked(
      "f := (n: int)<decides> => if (n = 0) then { exists y { y } } else { r := f[n - 1]; (r = 1; 10) | (r = 2; 20) }",
      Array.from({ length: 5 }, () => BY_DECLARATION),
    );
    expect(recursive.verdict).toBe("unknown");
    // And a callee verify gives up on: nothing establishes its declaration.
    const [, caller] = verify(
      parse(
        "g := (a: int)<succeeds>: int => { var c := a; c }; f := (x: int)<succeeds> => g(x); 0",
      ),
    ).functions;
    expect(caller?.unknown).toEqual([
      "It takes a call by a declaration that no verification establishes.",
    ]);
  });

  it("inlines a function with a range but no count: nothing says how many results it has", () => {
    const source = "g := (a: int): int => (a | a); f := (x: int)<decides> => g[x]";
    const report = checked(source);
    expect(report.verdict).toBe("violated");
    expect(report.relies).toEqual([]);
  });
});

describe("verify, machine mode: recursion is not unfolded", () => {
  it("takes a recursive call by the declared effect and the analysis's summary", () => {
    const source = "f := (n: int)<succeeds> => if (n < 1) then { 0 } else { n + f(n - 1) }";
    const report = checked(source, [BY_DECLARATION]);
    expect(report.verdict).toBe("proved");
    // The summary says the result is an integer, so `n + …` is not stuck on it.
    expect(report.worlds.map((world) => world.assumptions)).toEqual([
      ["n is an integer", "n < 1"],
      ["n is an integer", "1 <= n"],
      ["n is not an integer"],
    ]);
    // The function relies on itself only: induction over finished runs.
    expect(report.relies).toEqual([report.lambda]);
  });

  it("takes no more of the summary than it says: a result of any kind may not be an integer", () => {
    const source =
      "f := (p, n: int)<succeeds> => if (n < 1) then { p } else { r := f(p, n - 1); r + 0; r }";
    const report = checked(source, [BY_DECLARATION, BY_DECLARATION]);
    expect(report.verdict).toBe("stuck");
    expect(report.findings[0]?.assumptions.at(-1)).toBe("f[p, n - 1] is not an integer");
    expect(ending(`${source}; f[(), 1]`)).toBe("stuck");
  });

  it("still finds the recursive function that breaks its effect", () => {
    // The analysis finds no result for f at all, so the world of the
    // recursive call is discharged: no finished run comes back from it.
    const fails = checked("f := (n: int)<succeeds> => if (n = 0) then { fail } else { f(n - 1) }");
    expect(fails.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function fails",
    ]);
    // down-not: the recursive call leaves the domain.
    const leaves = checked(
      "nat := (n => { n >= 0; n }); f := (n: nat)<succeeds> => if (n < 0) then { 0 } else { f(n - 1) }",
    );
    expect(leaves.verdict).toBe("violated");
  });

  it("is proved, vacuously, when no run finishes", () => {
    // Partial correctness: f[n] never ends, so no finished run breaks the effect.
    for (const source of ["f := (n: int)<succeeds> => f(n)", "f := (n: int)<fails> => f[n]"]) {
      const { report, mismatches } = replay(source, "f");
      expect(report.verdict).toBe("proved");
      expect(mismatches).toEqual([]);
    }
  });

  it("goes through other functions: mutual recursion", () => {
    const source =
      "nat := (n => { n >= 0; n }); even := (n: nat)<succeeds> => if (n = 0) then { 1 } else { odd(n - 1) }; odd := (n: nat)<succeeds> => if (n = 0) then { 0 } else { even(n - 1) }; f := (x: nat)<succeeds> => even(x)";
    expect(checked(source, [BY_DECLARATION]).verdict).toBe("proved");
    expect(inferred(source)).toEqual(["may error: its body gives 0 to 1 results"]);
    const functions = verify(parse(`${source}; 0`)).functions;
    expect(functions.map((report) => report.verdict)).toEqual(["proved", "proved", "proved"]);
  });

  it("inlines a call that does not re-enter, as before", () => {
    const source =
      "g := (n: int)<succeeds> => if (n > 0) then { n } else { 0 - n }; f := (x: int)<succeeds> => { g(x) >= 0; 1 }";
    const report = checked(source);
    expect(report.verdict).toBe("proved");
    expect(report.relies).toEqual([]);
  });

  it("is unknown, never proved, without a declared effect or a summary", () => {
    const undeclared = checked(
      "loop := (n) => if (n < 1) then { 0 } else { loop[n - 1] }; f := (x: int)<succeeds> => loop[x]",
    );
    expect(undeclared.verdict).toBe("unknown");
    expect(undeclared.unknown).toEqual([
      "Verify does not unfold recursion, and this recursive function declares no count effect to take its call by.",
    ]);
    // loop is made inside f's verification only: nothing verifies that closure.
    const inner = checked(
      "f := (x: int)<succeeds> => { loop := (n: int)<succeeds> => if (n < 1) then { 0 } else { loop(n - 1) }; loop(x) }",
    );
    expect(inner.verdict).toBe("unknown");
    expect(inner.unknown).toEqual([
      "Verify does not unfold recursion, and this recursive function is made inside the verification, where no verification checks its declaration.",
    ]);
    // A recursive call reached while its argument is unknown: the body would have run with it.
    const late = checked(
      "f := (n: int)<succeeds> => exists y { if (n < 1) then { 0 } else { r := f[y]; y = n - 1; r } }",
    );
    expect(late.verdict).toBe("unknown");
    expect(late.unknown[0]).toContain("held an unknown when it was reached");
    // If the unknown never comes, the call waits: verify's waiting, not a run's.
    const waits = checked(
      "f := (n: int)<succeeds> => exists y { if (n < 1) then { 0 } else { f[y] } }",
      ["it waits on a call taken by its declaration"],
    );
    expect(waits.verdict).toBe("unknown");
    expect(waits.findings).toEqual([]);
  });
});

describe("verify, machine mode: a parameter with a function type", () => {
  const type = "type{(:int)<succeeds> => :int}";

  it("takes a call to it by the type: domain checked, result in the range", () => {
    const report = checked(`f := (g: ${type})<succeeds> => g(3) + 1`, [BY_DECLARATION]);
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => [world.dropped, world.assumptions])).toEqual([
      [null, ["g[3] is an integer"]],
      ["discharged", ["g[3] is not an integer"]],
    ]);
    // What it relies on is the type's own wrapper.
    expect(report.relies.map((lambda) => lambda.declared?.contract)).toEqual([true]);
  });

  it("finds a call outside the type's domain, and a count the type does not promise", () => {
    const outside = checked(`f := (g: ${type})<succeeds> => g(())`);
    expect(outside.verdict).toBe("violated");
    const decides = checked("f := (g: type{(:int)<decides> => :int})<succeeds> => g[3]", [
      BY_DECLARATION,
      BY_DECLARATION,
    ]);
    expect(decides.findings.map((finding) => [finding.message, finding.assumptions])).toEqual([
      ["declared <succeeds>, but this function may fail", ["g[3] fails"]],
    ]);
  });

  it("does not take a result the type lets be a tuple for a known value", () => {
    // `q => exists y { (1, y) }` keeps the type, and both alternatives match its result.
    const source =
      "f := (g: type{(:int)<succeeds> => :tuple})<decides> => { r := g[0]; (r = (1, 1); 10) | (r = (1, 2); 20) }";
    const report = checked(
      source,
      Array.from({ length: 7 }, () => BY_DECLARATION),
    );
    expect(report.verdict).toBe("unknown");
    expect(runsOver(source, "f", ["(q => exists y { (1, y) })"]).violations).toHaveLength(1);
  });

  it("is unknown for an unknown value called with no type", () => {
    const report = checked("f := (g)<succeeds> => g[3]");
    expect(report.verdict).toBe("unknown");
  });

  it("holds the verdict to runs only on arguments that keep the type", () => {
    const source = `f := (g: ${type})<succeeds> => g(3) + 1`;
    expect(grid(source, "f").inapplicable).toBe(
      "its parameter has a function type, and no argument keeping it is given",
    );
    const held = grid(source, "f", ["(n => n)", "(n => n * 2)"]);
    expect(held).toEqual({ inapplicable: null, runs: 2, finished: 2, violations: [] });
  });
});

describe("the grid of arguments", () => {
  it("finds a function that breaks its effect, and not an argument its parameter rejects", () => {
    const breaks = runsOver("f := (x: int)<succeeds> => { x > 2; x }", "f", GRID_ARGUMENTS);
    expect(breaks.finished).toBe(GRID_ARGUMENTS.length);
    // Each integer up to 2; a tuple is rejected by the parameter, which is no call.
    expect(breaks.violations).toHaveLength(7);
    const keeps = runsOver("nat := (n => { n >= 0; n }); f := (x: nat)<succeeds> => x", "f", [
      "-1",
      "0",
      "5",
    ]);
    expect(keeps).toEqual({ runs: 3, finished: 3, violations: [] });
  });

  it("applies to a proved function only", () => {
    expect(grid("f := (x: int)<succeeds> => { x > 2; x }", "f").inapplicable).toBe(
      "its verdict is violated",
    );
    const held = grid("f := (x: int)<succeeds> => one{ (x > 5; 1) | (x <= 5; 2) }", "f");
    expect(held).toEqual({
      inapplicable: null,
      runs: GRID_ARGUMENTS.length,
      finished: GRID_ARGUMENTS.length,
      violations: [],
    });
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

  it("draws its first witness nearest zero", () => {
    expect(witness(assumed(above3, false, assumed(integer, true)))).toBe("0");
    expect(witness(assumed(above5, true, assumed(integer, true)))).toBe("6");
    expect(witness(assumed(integer, false))).toBe("()");
    const pair: Question = { kind: "tuple", skolem: ARGUMENT, length: 2, names: ["a", "b"] };
    expect(witness(assumed(pair, true))).toBe("(0, 0)");
  });
});
