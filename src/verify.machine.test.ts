import { describe, expect, it, vi } from "vite-plus/test";
import type { Expression } from "./ast.ts";
import { examples } from "./examples.ts";
import type { Lambda } from "./runtime.ts";
import { infer } from "./infer.ts";
import { DEFAULT_VERIFY_LIMITS, Machine } from "./machine.ts";
import type { RunResult } from "./machine.ts";
import { parse } from "./parser.ts";
import {
  ARGUMENT,
  ask,
  assume,
  computedInteger,
  newWorld,
  readerText,
  witness,
  witnesses,
} from "./world.ts";
import type { Question, World } from "./world.ts";
import { GRID_ARGUMENTS, boundaryArguments, grid, runsOver } from "./testing/grid.oracle.ts";
import {
  boundedRun,
  checkedCallOf,
  endingOf,
  exampleSearch,
  plainCallOf,
} from "./verify.examples.ts";
import { definitionOf, replay } from "./testing/replay.oracle.ts";
import { verdicts } from "./verdicts.ts";
import { declaredFunctions, inconclusiveText, verify, verifyingMachine } from "./verify.ts";

/*
 * Verify as a mode of the machine (docs/verify.md): skolems and
 * worlds, and calls taken by declaration. Each program
 * defines `f`; `checked` verifies it and holds the verdict to real runs with
 * both oracles: every finished world is replayed on its witnesses, but the
 * worlds listed in `unreplayed` with the reason, and a function reported
 * proved keeps its effect over the grid of arguments, where the grid applies.
 */

const BY_DECLARATION = "its path takes a call by its declaration";
const FORGETS = "its path forgets the value of an ascription";
const NO_WITNESS = "no integers satisfying its facts were found";
const WAITS_ON_DECLARATION = "it waits on a call taken by its declaration";
const CALLS_TYPE = "its path takes a call to an unknown type as <decides>";
const HELD_UNREAD =
  "its check ended with no result while a match never finishes: no ending is read";

function checked(definitions: string, unreplayed: readonly string[] = []) {
  const { report, mismatches, skipped } = replay(definitions, "f");
  expect(mismatches).toEqual([]);
  // A world that forgets an ascription's value has no witness. Since a
  // contract's wrapper made inside the verification is forgotten too
  // (departure (d)), such worlds are listed only by the tests about them,
  // those that name the reason.
  const forgets = unreplayed.includes(FORGETS);
  expect(
    skipped.map((world) => world.reason).filter((reason) => forgets || reason !== FORGETS),
  ).toEqual(unreplayed);
  expect(grid(definitions, "f").violations).toEqual([]);
  return report;
}

/**
 * All that a call of the function shows, as the search for examples reads
 * it (the plain run for how it ends, the checked one for counts), without
 * where: `{ kind: "stuck" }`, `{ kind: "broken" }`, `{ kind: "count", results }`.
 */
function shownOnCall(program: Expression, lambda: Lambda, argument: string) {
  const all: ({ kind: "stuck" } | { kind: "count"; results: number })[] = [];
  exampleSearch(program).confirms(lambda, argument, (shown) => {
    all.push(shown.kind === "count" ? shown : { kind: shown.kind });
    return false;
  });
  return all;
}

/**
 * The reports of the functions a program binds to these names. A range or a
 * type written as a function term is a function too, with a report of its
 * own, so reports are found by name rather than by position.
 */
function reportsNamed(source: string, ...names: string[]) {
  const program = parse(source);
  const report = verify(program);
  return names.map((name) => {
    const lambda = definitionOf(program, name);
    return lambda === null ? undefined : report.of(lambda);
  });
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
    const source = "f(x: int)<succeeds> := one{ (x > 5; 1) | (x <= 5; 2) }";
    expect(checked(source).verdict).toBe("proved");
    expect(inferred(source)).toEqual(["declared <succeeds>, but this function may fail"]);
  });

  it("sees that alternatives exclude each other (exclusive)", () => {
    const source = "f(x: int)<decides> := { (x > 5; 1) | (x < 3; 2) }";
    expect(checked(source).verdict).toBe("proved");
    expect(inferred(source)).toEqual([
      "declared <decides>, but this function may give several results",
    ]);
  });

  it("still rejects alternatives that overlap", () => {
    const report = checked("f(x: int)<decides> := { (x > 5; 1) | (x > 3; 2) }");
    expect(report.verdict).toBe("violated");
    expect(report.findings.map((finding) => finding.message)).toEqual([
      "declared <decides>, but this function may give several results",
    ]);
  });

  it("runs both sides of an if: the assumption splits the world, not the condition's search", () => {
    const report = checked("f(x: int)<succeeds> := if (x > 0) then { 1 } else { 2 }");
    expect(report.verdict).toBe("proved");
    const calls = report.worlds.filter((world) => world.check !== null);
    expect(calls.map((world) => world.assumptions.at(-1))).toEqual(["0 < x", "x <= 0"]);
  });

  it("knows a constant: x := (1 | 5); x = 3 has no result", () => {
    const body = "{ x := (1 | 5); x = 3 }";
    expect(checked(`f(u: int)<fails> := ${body}`).verdict).toBe("proved");
    expect(inferred(`f(u: int)<fails> := ${body}`)).toEqual([
      "declared <fails>, but this function may succeed",
    ]);
    expect(checked(`f(u: int)<decides> := ${body}`).verdict).toBe("proved");
    const succeeds = checked(`f(u: int)<succeeds> := ${body}`);
    // Not "may fail": every call fails.
    expect(succeeds.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function fails",
    ]);
  });

  it("wakes a comparison that waited for a variable, once it is bound to the argument (unbound)", () => {
    // y > 3 waits for y = x: the world that waited proves nothing (clean worlds).
    const source =
      "f(x: int)<succeeds> := exists y { if (x > 5) then { y > 3; y = x; 0 } else { 0 } }";
    const report = checked(source);
    expect(report.verdict).toBe("inconclusive");
    expect(report.inconclusive).toEqual([{ kind: "waited" }]);
    expect(inferred(source)).toEqual(["declared <succeeds>, but this function may fail"]);
  });

  it("follows a call into its body (call-result)", () => {
    const source = "g(n: int)<succeeds> := n + 1; f(x: int)<succeeds> := { g(x) > x; 0 }";
    expect(checked(source).verdict).toBe("proved");
    expect(inferred(source)).toEqual(["declared <succeeds>, but this function may fail"]);
  });
});

describe("verify, machine mode: assumptions", () => {
  it("does not split on what the path condition implies", () => {
    const implied = checked("f(x: int)<succeeds> := if (x > 5) then { x > 3; x } else { 0 }");
    expect(implied.verdict).toBe("proved");
    // x > 3 under x > 5: the copy assuming x <= 3 is discharged before it exists.
    expect(implied.worlds.map((world) => world.assumptions)).toEqual([
      ["x is an integer", "5 < x"],
      ["x is an integer", "x <= 5"],
      ["x is not an integer"],
    ]);
    const not = checked("f(x: int)<succeeds> := if (x > 5) then { x > 6; x } else { 0 }");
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
      "f(x: int, y: int, z: int)<decides> := { x >= 0; x <= 1; y >= 0; y <= 1; z >= 0; z <= 1; if (x = y) then { fail } else { if (y = z) then { fail } else { x < z; 1 } } }",
    );
    expect(report.verdict).toBe("proved");
    const discharged = report.worlds.filter((world) => world.dropped === "discharged");
    expect(discharged.map((world) => world.diagnostic)).toEqual([
      "Discharged: x < z contradicts the assumptions.",
    ]);
  });

  it("does not bind the argument: x = 3 holds only where it is assumed", () => {
    const report = checked("f(x: int)<succeeds> := { x = 3 }");
    expect(report.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function may fail",
    ]);
    expect(report.findings[0]?.assumptions).toEqual(["x is an integer", "x ≠ 3"]);
  });

  it("computes with a value the assumptions fix (Dec8a)", () => {
    const source = "g(x: int)<decides> := { x = 666; x }; f(z: g)<succeeds> := { 708 - z = 42 }";
    expect(checked(source).verdict).toBe("proved");
  });

  it("keeps x + 1 a term the facts understand", () => {
    expect(checked("f(x: int)<succeeds> := { x + 1 > x; x }").verdict).toBe("proved");
    expect(checked("f(x: int)<succeeds> := { y := x - 2; y + 2 = x; x }").verdict).toBe("proved");
  });

  it("matches a tuple parameter against a tuple of skolems named by the pattern", () => {
    const report = checked(
      "f(x: int, y: int)<succeeds> := if (x < y) then { y > x; 0 } else { 0 }",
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
    const decides = checked("f(i: int)<decides> := { t := (10, 20); t[i] }");
    expect(decides.verdict).toBe("proved");
    const succeeds = checked("f(i: int)<succeeds> := { t := (10, 20); t[i] }");
    expect(succeeds.verdict).toBe("violated");
    expect(succeeds.findings[0]?.assumptions).toEqual(["i is an integer", "i ≠ 0", "i ≠ 1"]);
  });

  it("does not let facts inside all escape as facts about every argument (all-escape)", () => {
    const report = checked("f(x: int)<succeeds> := { all{ x > 5 }; x > 3; x }");
    expect(report.verdict).toBe("violated");
    expect(report.findings[0]?.assumptions).toEqual(["x is an integer", "x <= 5", "x <= 3"]);
  });
});

describe("verify, machine mode: stuck worlds", () => {
  it("reports a comparison on a variable nothing binds (T44)", () => {
    const report = checked(
      "f(x: int)<succeeds> := { exists y { if (y > 1) then { y = 1 } else { y = 2 }; y } }",
    );
    expect(report.verdict).toBe("stuck");
    expect(report.findings.map((finding) => finding.kind)).toEqual(["stuck"]);
    expect(
      inferred(
        "f(x: int)<succeeds> := { exists y { if (y > 1) then { y = 1 } else { y = 2 }; y } }",
      ),
    ).toEqual([]);
  });

  it("reports a comparison on an argument that need not be an integer (Rec2)", () => {
    const report = checked(
      "f(n: any)<succeeds>: int := if (0 < n) then { n + f(n - 1) } else { 0 }",
      [BY_DECLARATION],
    );
    expect(report.verdict).toBe("stuck");
    const [finding] = report.findings;
    expect(finding?.message).toBe(
      // The declared range waits too, on the result the body never gives.
      "declared <succeeds>, but this function may get stuck: < only accepts integers. int waits until its argument is known.",
    );
    expect(finding?.assumptions).toEqual(["n is not an integer"]);
  });

  it("reports arithmetic on a tuple (T4)", () => {
    const report = checked("f(x: int)<succeeds> := x + ()");
    expect(report.verdict).toBe("stuck");
    expect(report.findings[0]?.message).toContain("+ only accepts integers.");
  });

  it("blames the function for a parameter type that gets stuck, as for a callee it runs inline", () => {
    // nat compares its argument without asking that it is an integer: on a
    // tuple the call is stuck in nat, which is run where the call is.
    const loose = "nat(n: any) := { n >= 0; n }";
    const report = checked(`${loose}; f(x: nat)<succeeds> := { x + 1 > 0; x }`);
    expect(report.verdict).toBe("stuck");
    expect(report.notes).toEqual([]);
    expect(report.findings).toMatchObject([
      {
        kind: "stuck",
        message:
          "declared <succeeds>, but this function may get stuck: >= only accepts integers. + only accepts integers. > needs two known integer operands.",
        assumptions: ["x is not an integer"],
        witness: "()",
        searched: false,
      },
    ]);
    expect(ending(`${loose}; f(x: nat)<succeeds> := { x + 1 > 0; x }; f[()]`)).toBe("stuck");
    // The first culprit is the comparison inside the type.
    const source = `${loose}; f(x: nat)<succeeds> := 1`;
    const plain = checked(source);
    expect(plain.verdict).toBe("stuck");
    expect(
      plain.findings.flatMap((finding) =>
        finding.culprits.map((culprit) => source.slice(culprit.start, culprit.end)),
      ),
    ).toEqual(["n >= 0"]);
    // The same world as when the body calls nat itself.
    const called = checked(`${loose}; f(x: any)<decides> := { nat[x]; 1 }`);
    expect(called.verdict).toBe("stuck");
    expect(called.findings.map((finding) => finding.message)).toEqual(
      plain.findings.map((finding) => finding.message.replace("<succeeds>", "<decides>")),
    );
    // A type that asks for an integer first rejects the tuple: not a call.
    const typed = checked("nat(n: int) := { n >= 0; n }; f(x: nat)<succeeds> := 1");
    expect([typed.verdict, typed.findings, typed.notes]).toEqual(["proved", [], []]);
  });

  it("takes a parameter type that declares effect and range by its declaration: the type answers for itself", () => {
    const reports = (source: string) =>
      verify(parse(`${source}; 0`)).functions.map((report) => [
        report.verdict,
        report.reliedOn.map((relied) => relied.verdict),
        report.findings.map((finding) => finding.message),
      ]);
    const STUCK = "may get stuck: >= only accepts integers.";
    // The range takes anything, so it does not rescue a tuple: nat is stuck
    // on one, and f, which takes nat's declaration, is not proved.
    const open = "nat(n: any)<decides>: any := { n >= 0; n }; f(x: nat)<succeeds> := 1";
    expect(reports(open)).toEqual([
      ["stuck", [], [`declared <decides>, but this function ${STUCK}`]],
      ["inconclusive", ["stuck"], []],
    ]);
    expect(checked(open, [BY_DECLARATION, BY_DECLARATION]).verdict).toBe("inconclusive");
    expect(ending(`${open}; f[()]`)).toBe("stuck");
    // A range that rejects the tuple breaks its check while >= waits: both
    // are stuck, whatever nat declares (Essential Verse's `e |> t` in a
    // range is check<succeeds>{t[q]}; its verifier rejects nat too).
    const closed = "nat(n: any)<decides>: int := { n >= 0; n }; f(x: nat)<succeeds> := x + 1";
    expect(reports(closed)).toEqual([
      [
        "stuck",
        [],
        [
          "declared <decides>, but this function may get stuck: >= only accepts integers. int(…) gave no result, but its results must be exactly one: the check is stuck.",
        ],
      ],
      ["inconclusive", ["stuck"], []],
    ]);
    expect(checked(closed, [BY_DECLARATION, BY_DECLARATION]).verdict).toBe("inconclusive");
    expect(ending(`${closed}; all{f[()]}`)).toBe("stuck");
    // An effect without a range is not taken by declaration: the type is
    // run inline, and both are stuck in it.
    const rangeless = "nat(n: any)<decides> := { n >= 0; n }; f(x: nat)<succeeds> := 1";
    expect(reports(rangeless)).toEqual([
      ["stuck", [], [`declared <decides>, but this function ${STUCK}`]],
      ["stuck", [], [`declared <succeeds>, but this function ${STUCK}`]],
    ]);
    checked(rangeless);
  });

  it("says nothing of a world where a declared type waits on its own parameter's matches", () => {
    // The step taken for nat[x] waits for `other`, which is stuck on a tuple;
    // so is the run, and nat's range rejects the tuple, which leaves the
    // range's check stuck too.
    const source =
      "other(n: any) := { n >= 0; n }; nat(n: other)<decides>: int := n; f(x: nat)<succeeds> := 1";
    const report = checked(source, [BY_DECLARATION, BY_DECLARATION, WAITS_ON_DECLARATION]);
    expect(report.verdict).toBe("inconclusive");
    expect(report.findings).toEqual([]);
    expect(report.notes).toEqual([]);
    // (nat itself may get stuck, on a tuple, so the worlds that take its
    // declaration prove nothing either.)
    expect(report.inconclusive.map((reason) => reason.kind)).toEqual([
      "unverified-callee",
      "declaration-waits",
    ]);
    expect(ending(`${source}; all{f[()]}`)).toBe("stuck");
  });
});

describe("verify, machine mode: inconclusive is not a finding", () => {
  it("runs out of assumptions on a path that keeps asking", () => {
    // Inlined calls, each asking one more question of the argument.
    const step = (name: string, next: string) =>
      `${name}(n: int) := if (n < 1) then { 0 } else { ${next}[n - 1] }`;
    const chain = Array.from({ length: 40 }, (_, index) => step(`g${index}`, `g${index + 1}`));
    const report = checked(
      `g40(n: int) := 0; ${chain.reverse().join("; ")}; f(x: int)<succeeds> := g0[x]`,
    );
    expect(report.verdict).toBe("inconclusive");
    expect(report.findings).toEqual([]);
    expect(report.inconclusive.map(inconclusiveText)).toEqual([
      `Budget: more than ${DEFAULT_VERIFY_LIMITS.assumptions} assumptions on one path.`,
    ]);
    // 41 functions, replayed and run over a grid: seconds, more under load.
  }, 20_000);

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
  ] as const)("gives inconclusive past its budget of %s", (_, limits, reason) => {
    const program = parse("f(x: int)<succeeds> := if (x > 5) then { x > 6; x } else { 0 }; 0");
    const [report] = verify(program, { limits }).functions;
    expect(report?.verdict).toBe("inconclusive");
    expect(report?.inconclusive.map(inconclusiveText)).toEqual([reason]);
  });

  it("gives inconclusive when the run's own budget ends first", () => {
    const program = parse("f(x: int)<succeeds> := if (x > 5) then { 1 } else { 0 }; 0");
    const [report] = verify(program, { steps: 12 }).functions;
    expect(report?.verdict).toBe("inconclusive");
  });

  it("gives inconclusive at a reference, and for a function the run creates no closure of", () => {
    const program = parse(
      "f(x: int)<succeeds> := { var c := x; c }; g(u: int)<succeeds> := { h(v: int)<succeeds> := v; 0 }; 0",
    );
    const [f, g, h] = verify(program).functions;
    expect(f?.verdict).toBe("inconclusive");
    expect(f?.inconclusive.map(inconclusiveText)).toEqual([
      "Verify does not model references yet.",
    ]);
    expect(g?.verdict).toBe("proved");
    // As in the authors' rewriter, a function made inside a verify is not verified there.
    expect(h?.inconclusive.map(inconclusiveText)).toEqual([
      "The run created no closure of this function.",
    ]);
  });
});

describe("verify, machine mode: the machine around it", () => {
  const source = "f(x: int)<succeeds> := one{ (x > 5; 1) | (x <= 5; 2) }; (f[1] | f[9])";

  it("leaves an ordinary run alone", () => {
    const machine = new Machine(parse(source));
    const result = machine.run();
    expect(result.answers.map((answer) => answer.text)).toEqual(["2", "1"]);
    expect(machine.verifications()).toEqual([]);
  });

  it("records a call made while a capture is unknown, and only a call made (F3)", () => {
    const early = parse(`exists c {
  g(u: int)<succeeds> := (1, c);
  g[0];
  c = 2;
  g[1]
}`);
    const g = declaredFunctions(early)[0];
    // An ordinary run records nothing: the mode is off.
    const plain = new Machine(early);
    plain.run();
    expect(plain.calledEarly().size).toBe(0);
    const machine = verifyingMachine(early);
    // Peeking at the call does not make it.
    for (let steps = 0; steps < 200 && machine.calledEarly().size === 0; steps++) {
      machine.peek();
      expect(machine.calledEarly().size).toBe(0);
      if (machine.step() === null) break;
    }
    expect([...machine.calledEarly()]).toEqual([g]);
    // Bound first, the same calls record nothing.
    const late = parse(`exists c {
  g(u: int)<succeeds> := (1, c);
  c = 2;
  g[0]
}`);
    const bound = verifyingMachine(late);
    expect(bound.run().status).toBe("complete");
    expect(bound.calledEarly().size).toBe(0);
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
      parse("f(x: int)<succeeds> := { y := x * x; if (y > 5) then { 1 } else { 0 } }; 0"),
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
      parse("f(x: int)<decides> := { y := (1 | 2); z := x * x; y = 1; z }; 0"),
    ).functions;
    const calls = report?.worlds.filter((world) => world.check !== null) ?? [];
    expect(calls.map((world) => world.world?.computed.size)).toEqual([2]);
  });

  it("gives each alternative of a parameter's match a world of its own", () => {
    const source =
      "t(n: any)<iterates> := { int[n]; (n | n) }; f(x: t)<succeeds> := { y := x * x; 1 }";
    const [report] = reportsNamed(`${source}; 0`, "f");
    const calls = report?.worlds.filter((world) => world.check !== null) ?? [];
    // One product each: what one alternative names, the other does not hold.
    expect(calls.map((world) => world.world?.computed.size)).toEqual([1, 1]);
  });

  it("never changes what the program itself does", () => {
    // A world stuck for good (nat on a tuple) keeps its verification from
    // ending; the program's branch ends as it would without it.
    const stuckWorld = parse("nat(n: any) := { n >= 0; n }; h(m: nat)<succeeds> := m + 1");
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
  // A value equals itself, whatever it holds, functions included (EqVal):
  // so does an unknown one, of a tuple of unknown length too.
  it.each([
    ["x = x", "f(x: tuple)<succeeds> := { x = x; 1 }"],
    ["through an alias", "f(x: tuple)<succeeds> := { y := x; y = x; 1 }"],
    ["inside a tuple", "f(x: tuple)<succeeds> := { (x, 1) = (x, 1); 1 }"],
    ["collected", "f(x: tuple)<succeeds> := { all{x} = (x,); 1 }"],
    ["as a condition", "f(x: tuple)<succeeds> := if (x = x) then { 1 } else { 1 }"],
  ])("matches a tuple of unknown length with itself: %s", (_, source) => {
    expect(checked(source).verdict).toBe("proved");
    expect(ending(`${source}; all{f[(((q: any) => q),)]}`)).toBe("complete");
  });

  it("matches an unknown value with itself, a function too", () => {
    expect(checked("f(a: any, b: any)<succeeds> := { a = a; 1 }").verdict).toBe("proved");
    expect(ending("f(a: any, b: any) := { a = a; 1 }; all{f[((q: any) => q), 0]}")).toBe(
      "complete",
    );
    expect(checked("f(x: int)<succeeds> := { x = x; 1 }").verdict).toBe("proved");
  });

  it("fails an unknown value that is not a function against a function, as an integer does", () => {
    // x is an integer here: it does not match a function, so the body has no result.
    const source = "f(x: int)<fails> := { x = ((q: any) => q) }";
    expect(checked(source).verdict).toBe("proved");
    expect(ending(`${source}; all{f[3]}`)).toBe("complete");
    // An unknown of any kind may be a function, and functions are not compared.
    const any = checked("f(x: any)<fails> := { x = ((q: any) => q) }");
    expect(any.verdict).toBe("stuck");
    expect(any.findings[0]?.assumptions).toEqual(["x is a function"]);
  });

  it("fails two unknown values of which only one is an integer", () => {
    // y is a tuple, x an integer: as `3 = (1, 2)`, the equation fails.
    const source = "f(x: int, y: any)<fails> := { tuple[y]; x = y }";
    expect(checked(source).verdict).toBe("proved");
    // Both integers, it holds where they are equal: the function may succeed.
    const both = checked("f(x: int, y: int)<fails> := { x = y }");
    expect(both.findings.map((finding) => [finding.message, finding.witness])).toEqual([
      ["declared <fails>, but this function may succeed", "(0, 0)"],
    ]);
  });

  it("indexes by a value that is not an integer as the machine does: a choice, not a failure", () => {
    // The choice over positions waits behind `one{ x > 0 }`, a one that
    // waits for good, so not choice-free (Essential Verse's iter IF): the
    // call is stuck, where failing at once would have made it fail. Verse
    // measured: f[()] is stuck there too.
    const source = "f(x: any)<decides> := { one{ x > 0 }; (10, 20, 30)[x] }";
    const report = checked(source);
    expect(report.verdict).toBe("stuck");
    expect(report.findings[0]?.assumptions).toEqual(["x is not an integer"]);
    expect(ending(`${source}; f[()]`)).toBe("stuck");
    // With nothing ahead of it, each position fails and so does the call.
    expect(checked("f(x: any)<decides> := (10, 20, 30)[x]").verdict).toBe("proved");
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
      arguments: ["0", "()", "((q: any) => q)", "(((q: any) => q),)"],
    });
    expect(
      witnesses(assumed(newWorld("x"), { kind: "is", skolem: ARGUMENT, is: "tuple" })),
    ).toEqual({
      kind: "found",
      arguments: ["()", "(((q: any) => q),)", "(0, (1, 2))", "(1, 2, 3)"],
    });
  });

  it("replays worlds with computed skolems and with far bounds", () => {
    for (const source of [
      "f(x: int)<succeeds> := if (x > 100) then { 1 } else { 2 }",
      "f(x: int)<succeeds> := { y := 0 - x; if (y > 3) then { 1 } else { 2 } }",
      "f(x: int)<succeeds> := { y := x * 2; if (y > 7) then { 1 } else { 2 } }",
      "f(x: int, y: int)<succeeds> := { d := x - y; if (d > 2) then { 1 } else { 2 } }",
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
    const source = "t(n: any)<iterates> := (n | n); f(x: t)<succeeds> := 1";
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
      expect([body, checked(`f(x: int)<succeeds> := ${body}`).verdict]).toEqual([body, "proved"]);
    }
  });

  it("knows no more than bounds: a finding on a path no argument takes has no witness", () => {
    // (0 - x) + x is 0, which difference bounds do not say. Conservative, as
    // the analysis is; replay lists the world, since no argument reaches it.
    const report = checked(
      "f(x: int)<succeeds> := if (x > 0) then { y := 0 - x; y + x = 0; 1 } else { 2 }",
      [NO_WITNESS],
    );
    expect(report.verdict).toBe("violated");
    expect(report.findings[0]?.witness).toBeNull();
    // No argument on the grid shows it either: the finding stays, as a "may" nothing confirms.
    expect(report.findings.map((finding) => [finding.message, finding.unconfirmed])).toEqual([
      ["declared <succeeds>, but this function may fail (no example found)", true],
    ]);
  });

  it("shows no example that a run on the machine does not show (F1)", () => {
    // The first alternative takes f[y] by f's own <fails>, which f breaks:
    // the world relies on a declaration but holds no result of a call, and
    // its path condition (y is a tuple of 2) says nothing of what f[y]
    // really does. Its witness (0, (0, 0)) is a call stuck elsewhere, in
    // `100 * y`, not in h(y).
    const definitions = `h(n: int)<succeeds>: int := n;
f(x: int, y: any)<fails>: int := one{ (100 * y >= f[y]; 1) | h(y) }`;
    expect(ending(`${definitions}; f[(0, (0, 0))]`)).toBe("stuck");
    const program = parse(`${definitions}; 0`);
    const f = definitionOf(program, "f");
    if (f === null) throw new Error("f is defined.");
    const report = verify(program).of(f);
    // No witness is drawn from a world that took a call by a declaration.
    const relying = report?.worlds.filter((world) => world.relies.length > 0) ?? [];
    expect(relying.length).toBeGreaterThan(0);
    expect(relying.map((world) => world.witness)).toEqual(relying.map(() => null));
    const stuck = report?.findings.find((finding) => finding.message.includes("h(y)"));
    expect(stuck?.message).toBe(
      "declared <fails>, but this function may get stuck: h(y) gave no result, but its results must be exactly one: the check is stuck. int waits until its argument is known.",
    );
    // Every example shown is a call that does what its finding says.
    expect(stuck?.witness).not.toBeNull();
    expect(stuck?.witness).not.toBe("(0, (0, 0))");
    expect(ending(`${definitions}; f[${stuck?.witness}]`)).toBe("stuck");
    const succeeds = report?.findings.find((finding) => finding.message.includes("may succeed"));
    expect(succeeds?.witness).not.toBeNull();
    expect(
      new Machine(parse(`${definitions}; all{f[${succeeds?.witness}]}`)).run().answers[0]?.text,
    ).not.toBe("()");
    // A witness is held to a run before it is shown, whatever world drew it.
    const examples = exampleSearch(program);
    const counted = (shown: { kind: string }) => shown.kind === "count";
    expect(examples.confirms(f, "(0, ())", (shown) => shown.kind === "stuck")).toBe(true);
    expect(examples.confirms(f, "(0, ())", counted)).toBe(false);
    // With no run allowed, nothing is an example: the finding says so.
    const unrun = verify(parse("f(x: int)<succeeds> := { x > 0; 1 }; 0"), { exampleSteps: 0 });
    expect(unrun.functions[0]?.findings).toMatchObject([
      {
        message: "declared <succeeds>, but this function may fail (no example found)",
        witness: null,
        unconfirmed: true,
      },
    ]);
  });

  it("reads no count from a check that did not finish counting (F4)", () => {
    // On 0 the first alternative succeeds and g(x) breaks: stuck, not "one result".
    const program = parse(`g(n: int) := { n > 100; n };
f(x: int)<decides> := (1 | g(x));
0`);
    const f = definitionOf(program, "f");
    if (f === null) throw new Error("f is defined.");
    const shown = (argument: string) => shownOnCall(program, f, argument);
    expect(shown("0")).toEqual([{ kind: "stuck" }]);
    expect(shown("101")).toEqual([{ kind: "count", results: 2 }]);
    // Stuck after a first result, waiting: not a count either.
    const waits = parse("f(x: any)<decides> := (1 | x + 1); 0");
    const waiting = definitionOf(waits, "f");
    if (waiting === null) throw new Error("f is defined.");
    expect(shownOnCall(waits, waiting, "()")).toEqual([{ kind: "stuck" }]);
  });

  it("searches the grid for an example where the path condition gives none, and never proves without one (C)", () => {
    // x * x < 0 and x * y ≠ y * x are paths the bounds leave open; no argument takes them.
    for (const source of [
      "f(x: int)<succeeds> := { y := x * x; if (y < 0) then { () + 1 } else { 1 } }",
      "f(x: int, y: int)<succeeds> := if (x * y = y * x) then { 1 } else { () + 1 }",
    ]) {
      // The stuck world waited, and no run shows it: stuck is not claimed.
      const report = checked(source, [NO_WITNESS]);
      expect(report.verdict).toBe("inconclusive");
      expect(report.findings).toEqual([]);
      expect(report.inconclusive).toMatchObject([
        { kind: "unconfirmed", problem: { kind: "stuck" }, unclean: ["waited"] },
      ]);
      // Every run on the grid finishes with one result: the "may" is not a "does".
      const runs = runsOver(source, "f", GRID_ARGUMENTS);
      expect(runs.violations).toEqual([]);
    }
    // A world that takes a call by its declaration has no witness: no
    // argument determines the callee's result. Running the function finds
    // one, and what it runs is the function: a stuck run for a stuck finding.
    const [, stuck] = verify(
      parse("g(n: int)<succeeds>: int := n; f(x: int)<succeeds> := { g[x]; () + 1 }; 0"),
    ).functions;
    expect(stuck?.findings).toMatchObject([
      { kind: "stuck", witness: "0", searched: true, unconfirmed: false },
    ]);
    const [, fails] = verify(
      parse("g(n: int)<succeeds>: int := n; f(x: int)<succeeds> := { r := g[x]; r > 2; 1 }; 0"),
    ).functions;
    // f[0] fails, f[3] does not: the example is the first that does what the finding says.
    expect(fails?.findings).toMatchObject([
      {
        message: "declared <succeeds>, but this function may fail",
        assumptions: ["x is an integer", "g[x] is an integer", "g[x] <= 2"],
        witness: "0",
        searched: true,
        unconfirmed: false,
      },
    ]);
    const several = verify(
      parse(
        "g(n: int)<succeeds>: int := n; f(x: int)<decides> := { r := g[x]; (r > 2; 1) | (r > 4; 2) }; 0",
      ),
    ).functions[1];
    expect(several?.findings).toMatchObject([
      { message: "declared <decides>, but this function may give several results", witness: "5" },
    ]);
    // With the search off, the same finding has no example.
    const [, off] = verify(
      parse("g(n: int)<succeeds>: int := n; f(x: int)<succeeds> := { g[x]; fail }; 0"),
      { exampleSteps: 0 },
    ).functions;
    expect(off?.findings.map((finding) => [finding.message, finding.unconfirmed])).toEqual([
      ["declared <succeeds>, but this function may fail (no example found)", true],
    ]);
  });

  it("bounds a difference by its operands, each way", () => {
    // y in 1..5: x - y is between x - 5 and x - 1.
    const source =
      "f(x: int, y: int)<succeeds> := if (y > 0; y < 6) then { x - y >= x - 5; x - y < x; 1 } else { 2 }";
    expect(checked(source).verdict).toBe("proved");
  });

  it("relates a product to an operand only where the other is at least 1", () => {
    // y >= -3 says nothing of x * y against x: (1, 0) breaks it.
    const report = checked(
      "f(x: int, y: int)<succeeds> := if (x >= 0; y >= -3) then { x * y >= x; 1 } else { 2 }",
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
    // A sum is highest where the operand is: its upper bound is not the lower one.
    ["y >= 1; y <= 2", "x + y <= x + 1", "violated"],
    ["x >= 1; x <= 2", "x + y <= y + 1", "violated"],
    ["y >= 1; y <= 2", "x - y <= x - 2", "violated"],
  ])(
    "bounds a sum or a product no further than its operands allow: %s gives %s",
    (given, claim, verdict) => {
      const source = `f(x: int, y: int)<succeeds> := if (${given}) then { ${claim}; 1 } else { 2 }`;
      expect(checked(source).verdict).toBe(verdict);
    },
  );

  it.each([
    // Times at least 1 a value moves away from zero: which way depends on its sign.
    // (The bounds do not say how far, so the search finds no witness there.)
    ["x <= -1; y >= 2", "x * y >= x", "violated", [NO_WITNESS]],
    ["x <= -1; y >= 2", "x * y <= x", "proved", []],
    ["x >= 1; y >= 2", "x * y <= x", "violated", [NO_WITNESS]],
    ["x >= 1; y >= 2", "x * y >= x", "proved", []],
    // x - y is lowest where y is highest, and the other way round.
    ["y >= 1; y <= 2", "x - y >= x - 1", "violated", []],
    ["y >= 1", "x - y >= x - 1", "violated", []],
    ["y >= 1; y <= 2", "x - y >= x - 2; x - y <= x - 1", "proved", []],
    // x + y is lowest where y is, and a product is highest at its highest corner.
    ["y >= 1; y <= 2", "x + y >= x + 2", "violated", []],
    ["x >= -2; x <= 3; y >= -1; y <= 4", "x * y <= 11", "violated", []],
  ])(
    "gives a product and a difference the right end of each bound: %s gives %s",
    (given, claim, verdict, unreplayed) => {
      const source = `f(x: int, y: int)<succeeds> := if (${given}) then { ${claim}; 1 } else { 2 }`;
      expect(checked(source, unreplayed).verdict).toBe(verdict);
      // What the claim says of real arguments, whatever the bounds say.
      const real = ["(-3, 2)", "(3, 2)", "(-3, 5)", "(3, 5)", "(3, 4)", "(3, 1)", "(1, 2)"];
      const breaks = runsOver(source, "f", real).violations;
      expect(breaks.length > 0).toBe(verdict === "violated");
    },
  );

  it("draws the bounds again when facts about the operands come later (R4)", () => {
    // z is computed before anything is known of x and y.
    for (const body of [
      "{ z := x + y; if (x >= 0; y >= 0) then { z >= 0; 1 } else { 2 } }",
      "{ z := x * y; if (x >= 2; y >= 3) then { z >= 6; 1 } else { 2 } }",
      "{ z := x - y; if (y >= 1; y <= 5) then { z < x; z >= x - 5; 1 } else { 2 } }",
    ]) {
      expect([body, checked(`f(x: int, y: int)<succeeds> := ${body}`).verdict]).toEqual([
        body,
        "proved",
      ]);
    }
    // No more than the operands allow, later as at once.
    const report = checked(
      "f(x: int, y: int)<succeeds> := { z := x + y; if (x >= 0; y >= -1) then { z >= 0; 1 } else { 2 } }",
    );
    expect(report.verdict).toBe("violated");
    expect(report.findings[0]?.witness).toBe("(0, -1)");
  });

  it("discharges a world whose later facts contradict what was computed", () => {
    // Under x >= 0 and y >= 0 the sum is not negative: the copy assuming so stands for no argument.
    const report = checked(
      "f(x: int, y: int)<succeeds> := { z := x + y; if (x >= 0; y >= 0; z < 0) then { fail } else { 1 } }",
    );
    expect(report.verdict).toBe("proved");
    expect(report.worlds.every((world) => world.assumptions.at(-1) !== "(x + y) < 0")).toBe(true);
  });

  it("discharges a copy whose assumption contradicts a bound only drawing it again shows", () => {
    // z >= 7 is assumed first. Asked, `y <= 3` is open (nothing relates y to
    // z); assumed, the corners of x in 0..2 and y in 0..3 put z at most 6.
    const report = checked(
      "f(x: int, y: int)<succeeds> := { z := x * y; if (z >= 7; x >= 0; x <= 2; y >= 0; y <= 3) then { fail } else { 1 } }",
    );
    expect(report.verdict).toBe("proved");
    const discharged = report.worlds.filter((world) => world.dropped === "discharged");
    expect(discharged.map((world) => world.diagnostic)).toContain(
      "Discharged: y <= 3 contradicts the assumptions.",
    );
  });

  it("knows a difference the facts fix: x - y under x = y", () => {
    const source = "f(x: int, y: int)<succeeds> := if (x = y) then { x - y = 0; 1 } else { 2 }";
    expect(checked(source).verdict).toBe("proved");
  });
});

describe("verify, machine mode: a call taken by its declaration", () => {
  const nat = "nat(n: any)<decides> := { n >= 0; n }; ";

  it("takes a declared range for the body, and discharges results the range rejects", () => {
    const source = `${nat}g(n: int)<succeeds>: nat := n * n; f(x: int)<succeeds> := { g(x) >= 0; 1 }`;
    const report = checked(source, [BY_DECLARATION]);
    // nat waits on a result that may not be an integer before the world is
    // discharged, and g is not proved: f is not either (clean worlds).
    expect(report.verdict).toBe("inconclusive");
    expect(report.worlds.map((world) => [world.dropped, world.assumptions])).toEqual([
      [null, ["x is an integer", "g[x] is an integer", "0 <= g[x]"]],
      ["discharged", ["x is an integer", "g[x] is an integer", "g[x] < 0"]],
      // nat on a result that is not an integer never finishes: g did not return it.
      ["discharged", ["x is an integer", "g[x] is not an integer"]],
      [null, ["x is not an integer"]],
    ]);
    expect(report.relies.map((lambda) => lambda.range !== undefined)).toEqual([true]);
  });

  it("proves nothing through a declaration the callee breaks", () => {
    const source = `${nat}g(n: int)<succeeds>: nat := n - 5; f(x: int)<succeeds> := { g(x) >= 0; 1 }`;
    const [g, f] = reportsNamed(`${source}; 0`, "g", "f");
    expect(g?.verdict).toBe("stuck");
    expect(f?.verdict).toBe("inconclusive");
    expect(f?.inconclusive.map((reason) => reason.kind)).toContain("unverified-callee");
    // The grid holds only proved functions to runs.
    expect(grid(source, "f").inapplicable).toBe("its verdict is inconclusive");
    expect(runsOver(source, "f", ["3"]).violations).toHaveLength(1);
  });

  it("still runs the parameter's matches, before the declaration is used", () => {
    const outside = checked(
      `${nat}half(n: nat)<succeeds>: nat := n; f(x: int)<succeeds> := half(x)`,
      [BY_DECLARATION],
    );
    expect(outside.verdict).toBe("stuck");
    expect(outside.findings[0]?.assumptions).toEqual(["x is an integer", "x < 0"]);
    // A range that accepts nothing discharges the calls that return, not the
    // call outside the domain, which fails as it would in a run (and leaves
    // g(x) stuck).
    const never = checked(
      `${nat}g(n: nat)<succeeds>: ((r: any) => fail) := n; f(x: int)<succeeds> := g(x)`,
    );
    expect(never.verdict).toBe("stuck");
    expect(never.findings[0]?.assumptions).toEqual(["x is an integer", "x < 0"]);
  });

  it("splits the world on whether a <decides> call returns", () => {
    const g = `${nat}g(n: int)<decides>: nat := { n > 0; n }; `;
    const both = checked(
      `${g}f(x: int)<succeeds> := if (y := g[x]) then { y >= 0; 1 } else { 2 }`,
      [BY_DECLARATION, BY_DECLARATION],
    );
    // nat waits on a result that may not be an integer before that world is
    // discharged: it proves nothing (clean worlds).
    expect(both.verdict).toBe("inconclusive");
    expect(both.inconclusive).toEqual([{ kind: "waited" }]);
    const fails = checked(`${g}f(x: int)<succeeds> := g[x]`, [BY_DECLARATION, BY_DECLARATION]);
    expect(fails.findings.map((finding) => [finding.message, finding.assumptions])).toEqual([
      ["declared <succeeds>, but this function may fail", ["x is an integer", "g[x] fails"]],
    ]);
  });

  it("uses the range's result, not its input, and what the range captured", () => {
    // range-shift: the range checks k > 0 and returns k - 10.
    const shifted = checked(
      "t(k: any) := { k > 0; k - 10 }; g(n: int)<succeeds>: t := 5; f(x: int)<succeeds> := { y := g(x); y > 0; y }",
      [BY_DECLARATION, BY_DECLARATION],
    );
    expect(shifted.verdict).toBe("violated");
    // A range that mentions the parameter relates the result to the argument.
    // The range's r > n waits on a result that may not be an integer before
    // that world is discharged, so it proves nothing (clean worlds); the
    // world of an integer result is a call, and passes.
    const related = checked(
      "g(n: int)<succeeds>: ((r: any) => { r > n; r }) := n + 1; f(x: int)<succeeds> := { g(x) > x; 0 }",
      [BY_DECLARATION],
    );
    expect(related.verdict).toBe("inconclusive");
    expect(related.inconclusive).toEqual([{ kind: "waited" }]);
    expect(related.worlds.map((world) => [world.status, world.unclean])).toEqual([
      ["succeeded", []],
      ["pruned", []],
      ["pruned", ["waited"]],
      ["failed", []],
    ]);
  });

  it("runs the body instead when the argument holds an unknown", () => {
    // The body of g could bind y, which no declaration says: the call is inlined.
    const g = `${nat}g(n: any)<succeeds>: nat := 1; `;
    for (const body of ["exists y { g[y] }", "exists y { r := g[y]; y = x; r }"]) {
      const report = checked(`${g}f(x: int)<succeeds> := ${body}`);
      expect(report.verdict).toBe("proved");
      expect(report.relies).toEqual([]);
    }
    // Here it does bind it: y is 5 when `y = 6` runs, in a run and in the world.
    const binds = checked(
      "g(n: any)<succeeds>: int := { n = 5; 1 }; f(x: int)<succeeds> := exists y { g[y]; y = 6; 1 }",
    );
    expect(binds.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function fails",
    ]);
  });

  it("runs the body when a tuple in the argument holds an unknown", () => {
    // g binds the second item of its argument: y is 7 when `y = 8` runs.
    const source =
      "g(a: any, b: any)<succeeds>: int := { b = 7; a }; f(x: int)<succeeds> := exists y { g[x, y]; y = 8; 1 }";
    const report = checked(source);
    expect(report.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function fails",
    ]);
    expect(report.relies).toEqual([]);
    expect(ending(`${source}; f(0)`)).toBe("stuck");
    // A result that holds an unknown inside a tuple is not a known value either.
    const [g, f] = verify(
      parse(
        "g(a: int)<succeeds>: ((r: any) => r) := exists y { (a, y) }; f(x: int)<decides> := { r := g[x]; (r = (x, 1); 10) | (r = (x, 2); 20) }; 0",
      ),
    ).functions;
    // A result that holds an unknown is not clean: g is not proved either.
    expect([g?.verdict, g?.knownResults]).toEqual(["inconclusive", false]);
    expect(g?.inconclusive).toEqual([{ kind: "open-results" }]);
    expect(f?.verdict).toBe("inconclusive");
  });

  it("runs the body when a function in the argument captures an unknown", () => {
    // g calls k, which binds the caller's y: an effect a declaration does not show.
    const source =
      "g(k: type{(:int)<succeeds> => :int})<succeeds>: int := { k[0]; 1 }; f(x: int)<succeeds> := exists y { g[((q: any) => { y = 5; q })]; y = 6; 1 }";
    const report = checked(source);
    expect(report.verdict).toBe("violated");
    expect(ending(`${source}; f(0)`)).toBe("stuck");
  });

  it("never takes a closure made inside the verification by its term's declaration", () => {
    // No verification checks such a closure. Its declaration may be false…
    const inner = checked(
      "f(x: int)<succeeds> := { g(a: int)<succeeds>: ((r: int)<decides> => { r > x; r }) := a; g[x] > x; 1 }",
    );
    // (g's range rejects g's own result, so a call is stuck on its check.)
    expect(inner.verdict).toBe("stuck");
    // …or true of the closures the program made, and not of this one.
    const factory =
      "mk(c: any)(n: int)<succeeds>: int := { c = 5; 1 }; h := mk[5]; f(x: int)<succeeds> := (mk[6])[x]";
    expect(checked(factory).verdict).toBe("violated");
    const [, made] = verify(
      parse(
        "mk(c: any) := ((n: int)<succeeds> => if (n = 0) then { c = 5; 1 } else { (mk[6])[0] }); h := mk[5]; 0",
      ),
    ).functions;
    expect(made?.verdict).toBe("inconclusive");
    expect(made?.inconclusive.map(inconclusiveText)[0]).toContain("made inside the verification");
  });

  it("is unknown when what it relies on has results that hold unknowns, or no verdict", () => {
    // g gives one result, an unknown: f's two alternatives both match it.
    const open =
      "g(a: int)<succeeds>: any := exists y { y }; f(x: int)<decides> := { r := g[x]; (r = 1; 10) | (r = 2; 20) }";
    const [g, f] = reportsNamed(`${open}; 0`, "g", "f");
    expect([g?.verdict, g?.knownResults]).toEqual(["inconclusive", false]);
    expect(f?.verdict).toBe("inconclusive");
    expect(f?.inconclusive.map(inconclusiveText)).toEqual([
      "It takes a call by the declaration of a function whose results may hold unknowns.",
    ]);
    expect(runsOver(open, "f", ["0"]).violations).toHaveLength(1);
    // The same through recursion: the function relies on itself.
    const recursive = checked(
      "f(n: int)<decides>: any := if (n = 0) then { exists y { y } } else { r := f[n - 1]; (r = 1; 10) | (r = 2; 20) }",
      Array.from({ length: 5 }, () => BY_DECLARATION),
    );
    expect(recursive.verdict).toBe("inconclusive");
    // And a callee verify gives up on: nothing establishes its declaration.
    const [, caller] = verify(
      parse("g(a: int)<succeeds>: int := { var c := a; c }; f(x: int)<succeeds> := g(x); 0"),
    ).functions;
    expect(caller?.inconclusive.map(inconclusiveText)).toEqual([
      "It takes a call by a declaration that no verification establishes.",
    ]);
  });

  it("keeps no finding either that rests on a callee whose results hold unknowns (R3)", () => {
    // g's one result is an unknown, which both alternatives of f bind: two
    // results. The world where it is a known value other than 1 and 2 is no run.
    const source =
      "g(n: int)<succeeds>: any := exists y { y }; f(x: int)<succeeds> := { r := g[x]; ((r = 1) | (r = 2)) }";
    const [g, f] = reportsNamed(`${source}; 0`, "g", "f");
    expect(g?.knownResults).toBe(false);
    expect(f?.verdict).toBe("inconclusive");
    expect(f?.findings).toEqual([]);
    expect(f?.inconclusive.map(inconclusiveText)).toEqual([
      "It takes a call by the declaration of a function whose results may hold unknowns.",
    ]);
    const answers = new Machine(parse(`${source}; all{f[1]}`)).run().answers;
    expect(answers.map((answer) => answer.text)).toEqual(["(1, 2)"]);
    // A finding that does not rest on the callee stands.
    const [mixed] = reportsNamed(
      "g(n: int)<succeeds>: any := exists y { y }; f(x: int)<succeeds> := if (x > 0) then { r := g[x]; ((r = 1) | (r = 2)) } else { fail }; 0",
      "f",
    );
    expect(mixed?.verdict).toBe("violated");
    expect(mixed?.findings.map((finding) => finding.assumptions)).toEqual([
      ["x is an integer", "x <= 0"],
    ]);
    // A function's own recursive calls are taken by induction, whatever
    // else is unknown of it: its worlds are not given up for relying on itself.
    const [recursive] = verify(
      parse("f(n: int)<succeeds>: int := if (n = 0) then { var c := 1; c } else { f(n - 1) }; 0"),
    ).functions;
    expect(recursive?.verdict).toBe("inconclusive");
    expect(recursive?.inconclusive.map(inconclusiveText)).toEqual([
      "Verify does not model references yet.",
    ]);
    // Nor does a finding stand on a callee nothing is reported of.
    const [, caller] = verify(
      parse("g(a: int)<decides>: int := { var c := a; c }; f(x: int)<succeeds> := g[x]; 0"),
    ).functions;
    expect(caller?.verdict).toBe("inconclusive");
    expect(caller?.findings).toEqual([]);
  });

  it("gives up on a range with several results: it does not take the first", () => {
    // The range gives r and r + 1 for one result r. Taking the first alone
    // would prove f, which gives two results on every integer.
    const source =
      "g(n: int)<succeeds>: ((r: any)<iterates> => (r | r + 1)) := n; f(x: int)<succeeds> := g[x]";
    const [g, f] = reportsNamed(`${source}; 0`, "g", "f");
    // The range's check gets two results, and is stuck.
    expect(g?.verdict).toBe("stuck");
    expect(f?.verdict).toBe("inconclusive");
    expect(f?.inconclusive.map(inconclusiveText)).toContain(
      "Verify does not model a declared range with several results ((r => (r | r + 1))).",
    );
    expect(runsOver(source, "f", ["0"]).violations).toHaveLength(1);
  });

  it("inlines an <iterates> function: one result does not stand for any number of them", () => {
    const source = "g(a: int)<iterates>: int := (a | a); f(x: int)<decides> := g[x]";
    const report = checked(source);
    expect(report.verdict).toBe("violated");
    expect(report.relies).toEqual([]);
    expect(runsOver(source, "f", ["0"]).violations).toHaveLength(1);
  });

  it("takes a function with a range and no count written by its declaration: it is <succeeds>", () => {
    // As in Verse, g is <succeeds>, which it breaks. Verse proves f
    // relative to it; funl proves nothing through a broken callee.
    const source = "g(a: int): int := (a | a); f(x: int)<decides> := g[x]";
    const [g, f] = reportsNamed(`${source}; 0`, "g", "f");
    expect(g?.verdict).toBe("violated");
    expect(g?.findings.map((finding) => finding.message)).toEqual([
      "a function with no effect is <succeeds>, but this one may give several results",
    ]);
    expect(f?.verdict).toBe("inconclusive");
    expect(f?.inconclusive).toEqual([{ kind: "unverified-callee" }]);
    expect(f?.reliedOn.map((relied) => relied.verdict)).toEqual(["violated"]);
  });
});

describe("verify, machine mode: recursion is not unfolded", () => {
  it("takes a recursive call by the declared effect and range", () => {
    const source = "f(n: int)<succeeds>: int := if (n < 1) then { 0 } else { n + f(n - 1) }";
    const report = checked(source, [BY_DECLARATION]);
    expect(report.verdict).toBe("proved");
    // The range says the result is an integer, so `n + …` is not stuck on it:
    // the world where it is not one is discharged by the range.
    expect(report.worlds.map((world) => world.assumptions)).toEqual([
      ["n is an integer", "n < 1"],
      ["n is an integer", "1 <= n", "f[n - 1] is an integer"],
      ["n is an integer", "1 <= n", "f[n - 1] is not an integer"],
      ["n is not an integer"],
    ]);
    // The function relies on itself only: induction over finished runs.
    expect(report.relies).toEqual([report.lambda]);
  });

  it("is inconclusive at a recursive call without a declared range: nothing else stands for it", () => {
    // As the authors' Skolemise: the call is taken by the declaration or not
    // at all, and no analysis supplies what a missing range would say.
    const source = "f(n: int)<succeeds> := if (n < 1) then { 0 } else { n + f(n - 1) }";
    const report = checked(source);
    expect(report.verdict).toBe("inconclusive");
    expect(report.inconclusive.map(inconclusiveText)).toEqual([
      "Verify does not unfold recursion, and this recursive function declares no range to take its call by.",
    ]);
    // Even a <fails> function, whose range would say nothing of a result.
    expect(checked("f(n: int)<fails> := f[n]").verdict).toBe("inconclusive");
  });

  it("names a re-entered function type's wrapper as such, not as a function with no range", () => {
    // The wrapper keeps its range in its body (contractCall), not in `range`.
    const source =
      "m(f: type{(:int)<succeeds> => :int}, n: int)<succeeds>: int :=\n  if (n <= 0) then { f[n] } else { m[f, n - 1] };\nm[((x: any) => x), 2]";
    const wrapper = verdicts(parse(source), { source }).functions.find(
      (found) => found.name === "(:int)<succeeds> => :int",
    );
    expect(wrapper?.verdict).toBe("inconclusive");
    expect(wrapper?.inconclusive).toEqual([
      "Verify does not unfold recursion, and this call re-enters the wrapper of a function type.",
    ]);
  });

  it("takes no more of the range than it says: a result of any kind may not be an integer", () => {
    const source =
      "f(p: any, n: int)<succeeds>: any := if (n < 1) then { p } else { r := f(p, n - 1); r + 0; r }";
    const report = checked(source, [BY_DECLARATION, BY_DECLARATION]);
    expect(report.verdict).toBe("stuck");
    expect(report.findings[0]?.assumptions.at(-1)).toBe("f[p, n - 1] is not an integer");
    expect(ending(`${source}; f[(), 1]`)).toBe("stuck");
  });

  it("still finds the recursive function that breaks its effect", () => {
    const fails = checked(
      "f(n: int)<succeeds>: int := if (n = 0) then { fail } else { f(n - 1) }",
      [BY_DECLARATION],
    );
    expect(fails.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function may fail",
    ]);
    // down-not: the recursive call leaves the domain.
    const leaves = checked(
      "nat(n: any) := { n >= 0; n }; f(n: nat)<succeeds>: int := if (n < 0) then { 0 } else { f(n - 1) }",
      [BY_DECLARATION],
    );
    // f(n - 1) on -1 has no result, so the check is stuck.
    expect(leaves.verdict).toBe("stuck");
  });

  it("is proved, vacuously, when no run finishes", () => {
    // Partial correctness: f[n] never ends, so no finished run breaks the effect.
    for (const source of ["f(n: int)<succeeds>: int := f(n)", "f(n: int)<fails>: int := f[n]"]) {
      const { report, mismatches } = replay(source, "f");
      expect(report.verdict).toBe("proved");
      expect(mismatches).toEqual([]);
    }
  });

  it("goes through other functions: mutual recursion", () => {
    const source =
      "nat(n: int)<decides> := { n >= 0; n }; even(n: nat)<succeeds>: int := if (n = 0) then { 1 } else { odd(n - 1) }; odd(n: nat)<succeeds>: int := if (n = 0) then { 0 } else { even(n - 1) }; f(x: nat)<succeeds> := even(x)";
    // even is made before odd is bound: its captures are not known as it is
    // verified, so it is not proved, nor is what rests on it (clean worlds).
    expect(checked(source, [BY_DECLARATION]).verdict).toBe("inconclusive");
    expect(inferred(source)).toEqual(["may get stuck: its body gives 0 to 1 results"]);
    const functions = verify(parse(`${source}; 0`)).functions;
    expect(functions.map((report) => report.verdict)).toEqual([
      "proved",
      "inconclusive",
      "inconclusive",
      "inconclusive",
    ]);
    expect(functions[1]?.inconclusive.map((reason) => reason.kind)).toContain("open-capture");
    // With a nat that compares without asking for an integer, even and odd
    // are stuck in their own parameter's type on a tuple, and say so. f's
    // world of a tuple also holds even(x), taken by its declaration and
    // waiting for its parameter's match: such a world says nothing (stuckBy),
    // so f is unknown.
    const loose = verify(
      parse(`${source.replace("(n: int)<decides> :=", "(n: any)<decides> :=")}; 0`),
    ).functions;
    // nat itself is stuck on a tuple too.
    expect(loose.map((report) => report.verdict)).toEqual([
      "stuck",
      "stuck",
      "stuck",
      "inconclusive",
    ]);
    expect(loose.flatMap((report) => report.findings.map((finding) => finding.kind))).toEqual([
      "stuck",
      "stuck",
      "stuck",
    ]);
  });

  it("inlines a call that does not re-enter, as before", () => {
    const source =
      "g(n: int)<succeeds> := if (n > 0) then { n } else { 0 - n }; f(x: int)<succeeds> := { g(x) >= 0; 1 }";
    const report = checked(source);
    expect(report.verdict).toBe("proved");
    expect(report.relies).toEqual([]);
  });

  it("is inconclusive, never proved, without a declared range", () => {
    // loop has a count, <succeeds> as no effect is written, but nothing says what it returns.
    const undeclared = checked(
      "loop(n: any) := if (n < 1) then { 0 } else { loop[n - 1] }; f(x: int)<succeeds> := loop[x]",
    );
    expect(undeclared.verdict).toBe("inconclusive");
    expect(undeclared.inconclusive.map(inconclusiveText)).toEqual([
      "Verify does not unfold recursion, and this recursive function declares no range to take its call by.",
    ]);
    // An <iterates> one is not taken by its declaration even with a range.
    const iterating = checked(
      "loop(n: int)<iterates>: int := if (n < 1) then { 0 } else { loop[n - 1] | n }; f(x: int)<iterates> := loop[x]",
    );
    expect(iterating.verdict).toBe("inconclusive");
    expect(iterating.inconclusive.map(inconclusiveText)).toEqual([
      "Verify does not take a call to a recursive <iterates> function by its declaration: <iterates> allows any number of results, and one unknown result stands for one.",
    ]);
    // loop is made inside f's verification only: nothing verifies that closure.
    const inner = checked(
      "f(x: int)<succeeds> := { loop(n: int)<succeeds> := if (n < 1) then { 0 } else { loop(n - 1) }; loop(x) }",
    );
    expect(inner.verdict).toBe("inconclusive");
    expect(inner.inconclusive.map(inconclusiveText)).toEqual([
      "Verify does not unfold recursion, and this recursive function is made inside the verification, where no verification checks its declaration.",
    ]);
    // A recursive call reached while its argument is unknown: the body would have run with it.
    const late = checked(
      "f(n: int)<succeeds> := exists y { if (n < 1) then { 0 } else { r := f[y]; y = n - 1; r } }",
    );
    expect(late.verdict).toBe("inconclusive");
    expect(late.inconclusive.map(inconclusiveText)[0]).toContain(
      "held an unknown when it was reached",
    );
    // If the unknown never comes, the call waits: verify's waiting, not a run's.
    const waits = checked(
      "f(n: int)<succeeds> := exists y { if (n < 1) then { 0 } else { f[y] } }",
      ["it waits on a call taken by its declaration"],
    );
    expect(waits.verdict).toBe("inconclusive");
    expect(waits.findings).toEqual([]);
  });
});

describe("verify, machine mode: a parameter with a function type", () => {
  const type = "type{(:int)<succeeds> => :int}";

  it("takes a call to it by the type: domain checked, result in the range", () => {
    const report = checked(`f(g: ${type})<succeeds> := g(3) + 1`, [BY_DECLARATION]);
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => [world.dropped, world.assumptions])).toEqual([
      [null, ["g[3] is an integer"]],
      ["discharged", ["g[3] is not an integer"]],
    ]);
    // What it relies on is the type's own wrapper.
    expect(report.relies.map((lambda) => lambda.declared?.contract)).toEqual([true]);
  });

  it("finds a call outside the type's domain, and a count the type does not promise", () => {
    // Stuck outside the domain, but no run of a function type shows it.
    const outside = checked(`f(g: ${type})<succeeds> := g(())`);
    expect(outside.verdict).toBe("inconclusive");
    expect(outside.inconclusive.map((reason) => reason.kind)).toEqual(["unconfirmed"]);
    const decides = checked("f(g: type{(:int)<decides> => :int})<succeeds> := g[3]", [
      BY_DECLARATION,
      BY_DECLARATION,
    ]);
    expect(decides.findings.map((finding) => [finding.message, finding.assumptions])).toEqual([
      // No argument is searched for a function type: none on the grid keeps it.
      ["declared <succeeds>, but this function may fail (no example found)", ["g[3] fails"]],
    ]);
    expect(decides.findings.map((finding) => finding.unconfirmed)).toEqual([true]);
  });

  it("does not take a result the type lets be a tuple for a known value", () => {
    // `q => exists y { (1, y) }` keeps the type, and both alternatives match its result.
    const source =
      "f(g: type{(:int)<succeeds> => :tuple})<decides> := { r := g[0]; (r = (1, 1); 10) | (r = (1, 2); 20) }";
    const report = checked(
      source,
      Array.from({ length: 7 }, () => BY_DECLARATION),
    );
    expect(report.verdict).toBe("inconclusive");
    expect(runsOver(source, "f", ["((q: any) => exists y { (1, y) })"]).violations).toHaveLength(1);
  });

  it("is unknown for an unknown value called with no type", () => {
    const report = checked("f(g: any)<succeeds> := g[3]");
    expect(report.verdict).toBe("inconclusive");
  });

  it("holds the verdict to runs only on arguments that keep the type", () => {
    const source = `f(g: ${type})<succeeds> := g(3) + 1`;
    expect(grid(source, "f").inapplicable).toBe(
      "its parameter has a function type, and no argument keeping it is given",
    );
    const held = grid(source, "f", ["((n: any) => n)", "((n: any) => n * 2)"]);
    expect(held).toEqual({ inapplicable: null, runs: 2, finished: 2, violations: [] });
  });
});

describe("verify, machine mode: a parameter that is a type", () => {
  // `t: type` says t is a function not declared <iterates>: a call to it is
  // assumed to give at most one result.
  const types = ["int", "tuple", "any", "type", "((q: any) => q)", "type{:int}"];

  it("knows the parameter is a function, so no other type holds of it", () => {
    for (const source of [
      "f(t: type)<decides> := int[t]",
      "f(t: type)<fails> := tuple[t]",
      "f(t: type)<succeeds> := type[t]",
      "f(t: type)<decides> := t = 3",
    ]) {
      expect(checked(source).verdict).toBe("proved");
      expect(runsOver(source, "f", types).violations).toEqual([]);
    }
  });

  it("takes a call to it as <decides>: it may fail, and give one result", () => {
    // t may reject x: the world where the call gives no result breaks <succeeds>.
    const succeeds = "f(t: type, x: any)<succeeds> := t[x]";
    const report = checked(succeeds, [CALLS_TYPE, CALLS_TYPE]);
    expect(report.verdict).toBe("violated");
    // `t is a type` goes without saying for `t: type`, as `x is an integer` for `x: int`.
    expect(
      report.findings.map(({ message, condition, witness }) => ({ message, condition, witness })),
    ).toEqual([
      {
        message: "declared <succeeds>, but this function may fail",
        condition: ["t[x] fails"],
        // A type for t, and a value it rejects.
        witness: "(int, ())",
      },
    ]);
    expect(runsOver(succeeds, "f", ["(int, (1, 2))"]).violations).toHaveLength(1);
    // Each world that takes the call has no witness; the others replay.
    const { replayed } = replay(succeeds, "f");
    expect(replayed).toBe(3);
  });

  it("gives each call its own result, and its own split", () => {
    // Two calls to one type may give different results: a type may return
    // an unknown, `(q: any) => exists y { y }`, which a and b bind apart.
    const report = checked(
      "f(t: type, x: any)<fails> := { a := t[x]; b := t[x]; a = 1; b = 2 }",
      Array.from({ length: 7 }, () => CALLS_TYPE),
    );
    expect(report.verdict).toBe("violated");
    expect(report.findings[0]?.condition).toEqual([
      "t[x] returns",
      "t[x] (call 2) returns",
      "t[x] is an integer",
      "t[x] = 1",
      "t[x] (call 2) is an integer",
      "t[x] (call 2) = 2",
    ]);
    expect(
      runsOver("f(t: type, x: any)<fails> := { a := t[x]; b := t[x]; a = 1; b = 2 }", "f", [
        "(((q: any) => exists y { y }), 0)",
      ]).violations,
    ).toHaveLength(1);
  });

  it("is never proved once it takes a call's result, but may be before the call", () => {
    const taken = checked("f(t: type, x: any)<fails> := { t[x]; fail }", [CALLS_TYPE, CALLS_TYPE]);
    expect(taken.verdict).toBe("inconclusive");
    expect(taken.inconclusive).toEqual([{ kind: "open-argument-result" }]);
    expect(checked("f(t: type, x: any)<fails> := { fail; t[x] }").verdict).toBe("proved");
  });

  it("takes a call to a type in a nested tuple parameter", () => {
    const report = checked("f((t: type, x: any), y: int)<succeeds> := t[x]", [
      CALLS_TYPE,
      CALLS_TYPE,
    ]);
    expect(report.verdict).toBe("violated");
    expect(report.findings[0]?.condition).toEqual(["argument.0 is a tuple of 2", "t[x] fails"]);
  });

  it("takes a call to a type used as an annotation or a range", () => {
    // `x: t` calls t in the matches; the call's result is not trusted.
    expect(checked("f(t: type, x: t)<decides> := x", [CALLS_TYPE, CALLS_TYPE]).verdict).toBe(
      "inconclusive",
    );
    // A range is a check<succeeds> of t: where t rejects x, the check is stuck, as a run is.
    for (const source of [
      "f(t: type, x: any)<decides>: t := x",
      "f(t: type, x: any)<decides> := (:t = x)",
    ]) {
      const report = checked(source, [CALLS_TYPE, CALLS_TYPE]);
      expect(report.verdict).toBe("stuck");
      expect(report.findings[0]?.witness).toBe("(int, ())");
    }
  });

  it("does not take the result of a call to it for a known value", () => {
    // At most one result, but it may hold unknowns, which the world's
    // skolem would not: as for a function type whose range allows a tuple.
    for (const effect of ["decides", "iterates"]) {
      const report = checked(`f(t: type, x: any)<${effect}> := t[x]`, [CALLS_TYPE, CALLS_TYPE]);
      expect(report.verdict).toBe("inconclusive");
      expect(report.inconclusive).toEqual([{ kind: "open-argument-result" }]);
    }
  });

  it("rejects a function declared <iterates>, which may give several results", () => {
    // A world for it: its witness is such a function, and the match fails.
    const report = checked("f(t: type)<succeeds> := t");
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => world.assumptions)).toContainEqual([
      "t is a function",
      "t is declared <iterates>",
    ]);
    // A type that breaks its declaration is outside "proved", which is relative to it.
    const runs = runsOver("f(t: type, x: any)<decides> := { t[x]; 0 }", "f", [
      "(int, 3)",
      "(((q: any) => (q | q)), 3)",
      "(((q: any)<iterates> => (q | q)), 3)",
    ]);
    expect(runs.violations).toHaveLength(1);
  });

  it("does not take a call to a function `type` does not hold of", () => {
    // Known to be a function, and declared <iterates>, or not known to be one.
    const report = checked("f(t: any, x: any)<decides> := if (type[t]) then { 0 } else { t[x] }");
    expect(report.verdict).toBe("inconclusive");
    expect(report.inconclusive.map((reason) => inconclusiveText(reason))).toEqual([
      "Verify does not model a call to an unknown function with no function type: it may have any effect.",
      "Verify does not model a call to an unknown value with no function type: it may be a function of any effect, a tuple, or neither.",
    ]);
  });

  it("takes a call to a type only with the hypotheses of a declaration", () => {
    // count: a type that is not part of the argument, here a call's result.
    const result = checked(
      "f(h: type{(:any) => :any}, x: any)<decides> := { g := h[x]; type[g]; g[x] }",
      [BY_DECLARATION, BY_DECLARATION],
    );
    expect(result.inconclusive).toContainEqual({
      kind: "abandoned",
      cause: "unmodelled",
      message:
        "Verify takes a call to an unknown type as <decides> only where the type is part of the argument, whose types verify assumes give at most one result.",
    });
    // step: an argument with an unknown in it, which the type may bind.
    const late = checked("f(t: type)<decides> := exists y { r := t[y]; y = 1; r }");
    expect(late.inconclusive).toEqual([
      {
        kind: "abandoned",
        cause: "unmodelled",
        message:
          "Verify does not model a call to an unknown type that held an unknown when it was reached: its body may have bound it before the rest did.",
      },
    ]);
    const waits = checked("f(t: type)<decides> := exists y { t[y] }", [WAITS_ON_DECLARATION]);
    expect(waits.inconclusive.map((reason) => inconclusiveText(reason))).toEqual([
      "A call to an unknown type, which verify does not run, waits: This call to an unknown type holds an unknown, which the type may bind.",
    ]);
  });

  it("takes a call by a type the body checks, not only the parameter", () => {
    const report = checked("f(t: any, x: any)<succeeds> := { type[t]; t[x] }", [
      CALLS_TYPE,
      CALLS_TYPE,
    ]);
    expect(report.verdict).toBe("violated");
  });

  it("finds an argument type does not hold of", () => {
    const report = checked("f(t: any)<succeeds> := type[t]");
    expect(report.verdict).toBe("violated");
    expect(report.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function may fail",
    ]);
    expect(checked("f(t: any)<decides> := type[t]").verdict).toBe("proved");
  });
});

describe("verify, machine mode: a declaration is used only with its hypotheses established", () => {
  const type = "type{(:int)<succeeds> => :int}";
  // g is proved for arguments that keep the type of h, which its match only wraps.
  const g = `g(h: ${type}, n: int)<succeeds>: int := h[n]; `;

  it.each([
    ["a function with two results", "(x: int)<succeeds> := g(((y: any) => (y | y)), x)", "1"],
    ["an integer", "(x: int)<succeeds> := g(5, x)", "1"],
    ["a tuple", "(x: int)<succeeds> := g((7, 8, 9), x)", "5"],
  ])(
    "runs a callee with a function-typed parameter on %s, which does not keep the type (R1)",
    (_, f, argument) => {
      const source = `${g}f${f}`;
      // Run, not taken by declaration: every world is replayed. g(…) gets
      // the wrong count, or the integer is applied, and either is stuck.
      const report = checked(source);
      expect(report.verdict).toBe("stuck");
      expect(report.relies).toEqual([]);
      expect(ending(`${source}; f[${argument}]`)).toBe("stuck");
    },
  );

  it("assumes a function type only of the verified function's own parameter (R1)", () => {
    // h is any value here: g's match wraps it, which assumes nothing of it.
    const untyped = checked(`${g}f(h: any, x: int)<succeeds> := g(h, x)`);
    expect(untyped.verdict).toBe("inconclusive");
    expect(untyped.inconclusive.map(inconclusiveText)[0]).toContain(
      "an unknown value with no function type",
    );
    expect(ending(`${g}f(h: any, x: int)<succeeds> := g(h, x); f[((y: any) => (y | y)), 1]`)).toBe(
      "stuck",
    );
    // A weaker type than g asks for: g is run on a function that may fail.
    const weaker = `${g}f(h: type{(:int)<decides> => :int}, x: int)<succeeds> := g(h, x)`;
    const report = checked(weaker, [BY_DECLARATION, BY_DECLARATION]);
    // Stuck only with a run that shows it, and none is run of a function type.
    expect(report.verdict).toBe("inconclusive");
    expect(report.findings).toEqual([]);
    expect(report.inconclusive.map((reason) => reason.kind)).toEqual([
      "open-argument-result",
      "unconfirmed",
    ]);
    expect(runsOver(weaker, "f", ["(((y: any) => { y > 0; y }), 0)"]).violations).toHaveLength(1);
    // The same type: g is run on the function f assumes, and f is proved.
    const same = `${g}f(h: ${type}, x: int)<succeeds> := g(h, x)`;
    expect(checked(same, [BY_DECLARATION]).verdict).toBe("proved");
    expect(grid(same, "f", ["(((y: any) => y + 1), 3)"]).violations).toEqual([]);
  });

  it("takes a wrapper for an assumption only where the parameter's own match made it (R1)", () => {
    const two = "((y: any) => (y | y))";
    // Made in the body, around a parameter nothing is assumed of.
    const body = `T := ${type}; f(h: any, x: int)<succeeds> := { k := T[h]; k[x] }`;
    expect(checked(body).verdict).toBe("inconclusive");
    expect(runsOver(body, "f", [`(${two}, 1)`]).violations).toHaveLength(1);
    // Made by a declared function that a type calls: g's wrapper, for g.
    const called = `g(h: ${type})<succeeds> := h; f(h: ((q: any) => g[q]), x: int)<succeeds> := h[x]`;
    expect(checked(called).verdict).toBe("inconclusive");
    expect(runsOver(called, "f", [`(${two}, 1)`]).violations).toHaveLength(1);
    // Made by a type, but around the result of a call, which is no part of the argument.
    const result = `T := ${type}; g(n: int)<succeeds>: ((r: any) => r) := ${two}; f(x: int, h: ((q: any) => T[g(x)]))<succeeds> := h[x]`;
    expect(checked(result).verdict).toBe("inconclusive");
    expect(runsOver(result, "f", ["(1, 0)"]).violations).toHaveLength(1);
    // A named type is the parameter's own match all the same, for g and for its caller.
    const named = `t := ${type}; g(h: t, n: int)<succeeds>: int := h[n]; `;
    const [proved] = verify(parse(`${named}0`)).functions;
    expect(proved?.verdict).toBe("proved");
    expect(checked(`${named}f(x: int)<succeeds> := g(${two}, x)`).verdict).toBe("stuck");
  });

  it("finds a contract a parameter's match reaches through what a type captures, or through the argument", () => {
    const two = "((y: any) => (y | y))";
    // t holds no contract itself: it calls T, which it captures.
    const captured = `T := ${type}; t(q: any) := T[q]; g(h: t, n: int)<succeeds>: int := h[n]; `;
    expect(verify(parse(`${captured}0`)).functions[0]?.verdict).toBe("proved");
    expect(checked(`${captured}f(x: int)<succeeds> := g(${two}, x)`).verdict).toBe("stuck");
    // The type is itself a parameter: the contract comes in with the argument.
    // (g is unknown, an unknown value being applied in its matches; run
    // instead of taken by that, the call shows what f does.)
    const passed = `T := ${type}; g(t: any, h: t, n: int)<succeeds>: int := h[n]; f(x: int)<succeeds> := g(T, ${two}, x)`;
    expect(checked(passed).verdict).toBe("stuck");
  });

  it("claims that every call fails or succeeds only where no world is relative to a broken callee", () => {
    // g returns n, though its range says only above 0: for n <= 0 the
    // range's check breaks, and is stuck. The world of f where x <= 0 is
    // discharged by g's range, and stands for the run f[0], which is stuck.
    const g = "g(n: int)<succeeds>: ((r: any)<decides> => { n > 0; r }) := n; ";
    const source = `${g}f(x: int)<succeeds> := { one{ g[x] | 1 }; x <= 0 }`;
    const [callee, f] = reportsNamed(`${source}; 0`, "g", "f");
    expect(callee?.verdict).toBe("stuck");
    expect(f?.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function may fail",
    ]);
    expect(f?.reliedOn.map((relied) => relied.verdict)).toEqual(["stuck"]);
    const ends = (argument: string) => {
      const result = new Machine(parse(`${source}; all{f[${argument}]}`)).run();
      return [result.status, result.answers.map((a) => a.text)];
    };
    expect([ends("0"), ends("1")]).toEqual([
      ["stuck", []],
      ["complete", ["()"]],
    ]);
    // The same for <fails>: "may succeed", since f[1] succeeds.
    const [fails] = reportsNamed(`${g}f(x: int)<fails> := { one{ g[x] | 1 }; x > 0 }; 0`, "f");
    expect(fails?.findings.map((finding) => finding.message)).toEqual([
      "declared <fails>, but this function may succeed",
    ]);
    // With a callee that keeps its declaration the claim is definite, and
    // a function's own recursive calls do not weaken it.
    const kept = verify(
      parse("g(n: int)<succeeds>: int := n; f(x: int)<succeeds> := { g[x]; fail }; 0"),
    ).functions[1];
    expect(kept?.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function fails",
    ]);
    expect(kept?.reliedOn.map((relied) => relied.verdict)).toEqual(["proved"]);
    // A function type is the argument's to keep: nothing is verified of it.
    const typed = verify(parse(`f(h: ${type})<succeeds> := h(3); 0`)).functions;
    expect(typed.at(-1)?.reliedOn.map((relied) => relied.verdict)).toEqual(["assumed"]);
  });

  it("claims no more of a recursive function that breaks its own declaration", () => {
    // f's range holds only above 0, and f returns below it: f breaks its
    // declaration, its range's check stuck. The world of `-3 <= n <= 1` is
    // discharged by that range at f[n - 1], and stands for runs stuck on
    // that check, as f[1] is. So "fails" would be false.
    const source =
      "f(n: int)<succeeds>: ((r: any) => { n > 0; r }) := if (n < -3) then { 5 } else { one{ f[n - 1] | 1 }; n <= 1 }";
    const [f] = verify(parse(`${source}; 0`)).functions;
    expect(f?.verdict).toBe("violated");
    expect(f?.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function may fail",
      "declared <succeeds>, but this function may get stuck: (r => n > 0; r)(…) gave no result, but its results must be exactly one: the check is stuck.",
    ]);
    expect(f?.reliedOn.map((relied) => [relied.callee === f.lambda, relied.verdict])).toEqual([
      [true, "violated"],
    ]);
    expect(new Machine(parse(`${source}; all{f[1]}`)).run().status).toBe("stuck");
    // A recursive function with no finding is proved by induction, as before,
    // and one that never calls itself may still be said to fail on every call.
    const down = "f(n: int)<succeeds>: int := if (n < 1) then { 0 } else { f[n - 1] }";
    expect(checked(down, [BY_DECLARATION]).verdict).toBe("proved");
    expect(
      checked("f(n: int)<succeeds> := { n > 0; n < 0 }").findings.map((finding) => finding.message),
    ).toEqual(["declared <succeeds>, but this function fails"]);
  });

  it("holds a caller with no function-typed parameter to the grid (R1)", () => {
    // f passes a function that keeps the type: proved, and run over the whole grid.
    const source = `${g}f(x: int)<succeeds> := g(((y: any) => y + 1), x)`;
    expect(checked(source).verdict).toBe("proved");
    const held = grid(source, "f");
    expect(held.inapplicable).toBeNull();
    expect(held.finished).toBe(held.runs);
    // The grid finds what verify must: the same caller with a function that breaks the type.
    const broken = `${g}f(x: int)<succeeds> := g(((y: any) => (y | y)), x)`;
    expect(runsOver(broken, "f", ["1"]).violations).toHaveLength(1);
  });

  it("does not take a recursive call whose parameter has a function type (R1)", () => {
    // Running it would not end, and nothing shows that the wrapper passed on keeps the type.
    const report = checked(
      `f(h: ${type}, n: int)<succeeds> := if (n < 1) then { 0 } else { h[n] + f(h, n - 1) }`,
    );
    expect(report.verdict).toBe("inconclusive");
    expect(report.inconclusive.map(inconclusiveText)).toEqual([
      "Verify does not unfold recursion, and this recursive function takes a parameter that may have a function type, which nothing here shows the argument keeps.",
    ]);
  });

  it("makes a call taken by declaration wait where its body may wait to fork (R2)", () => {
    // g's choice waits behind `one{ x > 0 }`, which waits for good on a
    // tuple: the call is stuck (as Verse measured). Failing at once, as
    // <fails> says, would end the world.
    const stuck =
      "g(n: any)<fails>: int := { (fail | fail) }; f(x: any)<decides> := { one{ x > 0 }; g[x] }";
    const report = checked(stuck, [BY_DECLARATION, WAITS_ON_DECLARATION]);
    expect(report.verdict).toBe("inconclusive");
    expect(report.inconclusive.map(inconclusiveText)).toEqual([
      "A call taken by its declaration waits: > only accepts integers. g[x] is taken by its declaration, and waits as its body may: an earlier computation may still introduce a choice.",
    ]);
    expect(ending(`${stuck}; f[()]`)).toBe("stuck");
    // Not "stuck" either: a body that fails without a choice fails the run.
    const fails = "g(n: any)<fails>: int := fail; f(x: any)<decides> := { one{ x > 0 }; g[x] }";
    expect(checked(fails, [BY_DECLARATION, WAITS_ON_DECLARATION]).verdict).toBe("inconclusive");
    expect(ending(`${fails}; f[()]`)).toBe("complete");
    // With nothing waiting ahead of it, the call is taken at once.
    const free = "g(n: any)<fails>: int := { (fail | fail) }; f(x: any)<decides> := g[x]";
    expect(checked(free, [BY_DECLARATION]).verdict).toBe("proved");
  });

  it("lets later work fail a world where a call taken by declaration waits (R2)", () => {
    // On a tuple g's parameter match waits for good, and `(10, 20)[x]` fails
    // at each position: the world fails, as the run does whatever g's body is.
    const source =
      "nat(n: any) := { n >= 0; n }; g(n: nat)<succeeds>: int := (1 | fail); f(x: any)<decides> := { g[x]; (10, 20)[x] }";
    const report = checked(source, [BY_DECLARATION, BY_DECLARATION, BY_DECLARATION]);
    // That world waited before it failed, and g is stuck: f is not proved.
    expect(report.verdict).toBe("inconclusive");
    expect(report.inconclusive).toEqual([{ kind: "unverified-callee" }, { kind: "waited" }]);
    expect(report.worlds.at(-1)?.status).toBe("failed");
    expect(report.worlds.at(-1)?.unclean).toEqual(["waited"]);
    expect(ending(`${source}; f[()]`)).toBe("complete");
  });

  it("says nothing of a world where a call waits on its parameter's matches for good (R2)", () => {
    // In a run the body starts whatever the matches do, and here it fails the call.
    const source =
      "nat(n: any) := { n >= 0; n }; g(n: nat)<fails>: int := fail; f(x: any)<decides> := g[x]";
    const report = checked(source, [BY_DECLARATION, WAITS_ON_DECLARATION]);
    expect(report.verdict).toBe("inconclusive");
    expect(report.findings).toEqual([]);
    expect(ending(`${source}; f[()]`)).toBe("complete");
  });
});

describe("the grid of arguments", () => {
  it("counts a stuck run against a proved function, in the checked body (R2) or in the parameter's matches", () => {
    const body = runsOver("f(x: any)<decides> := { r := all{ x > 0 }; r[0]; 1 }", "f", ["()", "1"]);
    expect(body).toEqual({
      runs: 2,
      finished: 1,
      violations: ["f[()]: stuck in its body. > only accepts integers."],
    });
    // nat waits forever on a tuple: the type is run where the call is, so
    // the call is stuck, and no function with such a run is proved.
    const matches = runsOver(
      "nat(n: any) := { n >= 0; n }; f(x: nat)<succeeds> := { x + 1 > 0; x }",
      "f",
      ["()", "1"],
    );
    expect(matches).toEqual({
      runs: 2,
      finished: 1,
      violations: [
        "f[()]: stuck in its parameter's matches. >= only accepts integers. + adds two integers or appends two tuples, not one of each. > needs two known integer operands.",
      ],
    });
    // The checked form's own check is stuck on its count in such a run where
    // the body has counted meanwhile. With results, the run is stuck in nat
    // behind them; with none it fails, a call with no result.
    const counted = (body: string) =>
      runsOver(`nat(n: any) := { n >= 0; n }; f(x: nat)<succeeds> := ${body}`, "f", ["()"]);
    // (finished: 0. How a call ends is read from the call as the program
    // runs it, and that run is stuck; the checked run's broken check is not
    // an end.)
    expect(counted("(1 | 2)")).toEqual({
      runs: 1,
      finished: 0,
      violations: ["f[()]: stuck in its parameter's matches, with the body's results waiting."],
    });
    // (The checked run's count of none beside matches that never finish is
    // no call's count, and no violation.)
    expect(counted("fail").violations).toEqual([]);
  });

  it("goes far from zero, and to the boundaries the program writes", () => {
    expect(GRID_ARGUMENTS).toContain("-1000000000000");
    expect(GRID_ARGUMENTS).toContain("1000");
    const far = "f(x: int)<succeeds> := if (x > 100) then { 1 } else { 2 }";
    expect(boundaryArguments(far, "f")).toEqual(["-1", "0", "1", "2", "3", "99", "100", "101"]);
    // 99 and 101 are new; the rest the grid already holds.
    expect(grid(far, "f").runs).toBe(GRID_ARGUMENTS.length + 2);
    // A function that breaks only at a boundary it writes, and one that breaks only far out.
    const edge = "f(x: int)<decides> := { (x >= 57; 1) | (x <= 57; 2) }";
    expect(runsOver(edge, "f", GRID_ARGUMENTS).violations).toEqual([]);
    expect(runsOver(edge, "f", boundaryArguments(edge, "f")).violations).toHaveLength(1);
    const pair = "f(x: int, y: int)<decides> := { (x >= 57; 1) | (y <= 0; x <= 57; 2) }";
    expect(boundaryArguments(pair, "f")).toContain("(57, 0)");
    expect(runsOver(pair, "f", boundaryArguments(pair, "f")).violations).toHaveLength(1);
    const beyond = "f(x: int)<decides> := { (x > 500; 1) | (x > 999; 2) }";
    expect(runsOver(beyond, "f", GRID_ARGUMENTS).violations).toHaveLength(2);
  });

  it("finds a function that breaks its effect, and not an argument its parameter rejects", () => {
    const breaks = runsOver("f(x: int)<succeeds> := { x > 2; x }", "f", GRID_ARGUMENTS);
    expect(breaks.finished).toBe(GRID_ARGUMENTS.length);
    // Each integer up to 2, four of them far below zero; a tuple is rejected
    // by the parameter, which is no call.
    expect(breaks.violations).toHaveLength(11);
    const keeps = runsOver("nat(n: any) := { n >= 0; n }; f(x: nat)<succeeds> := x", "f", [
      "-1",
      "0",
      "5",
    ]);
    expect(keeps).toEqual({ runs: 3, finished: 3, violations: [] });
  });

  it("applies to a proved function only", () => {
    expect(grid("f(x: int)<succeeds> := { x > 2; x }", "f").inapplicable).toBe(
      "its verdict is violated",
    );
    const held = grid("f(x: int)<succeeds> := one{ (x > 5; 1) | (x <= 5; 2) }", "f");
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

describe("verify, machine mode: held endings and parameter matches", () => {
  // The types here are written as Verse would, <decides> (<iterates> where
  // they choose); f, g are found by name, after them.
  const reports = (source: string) => verify(parse(source)).functions;
  const messagesOf = (source: string) =>
    reports(source).map((report) => report.findings.map((finding) => finding.message));

  it("does not take a check that ends while a parameter's match waits for a call (B)", () => {
    const definitions = `nat(n: any)<decides> := { n >= 0; n };
g(x: nat)<decides> := ((int[x]; 1) | (tuple[x]; (1 | 2)))`;
    // No argument nat takes breaks <decides>: on a tuple the run is stuck in nat.
    const answers = (call: string) => {
      const run = new Machine(parse(`${definitions}; all{${call}}`)).run();
      return [run.status, ...run.answers.map((answer) => answer.text)];
    };
    expect(answers("g[3]")).toEqual(["complete", "(1,)"]);
    expect(answers("g[-1]")).toEqual(["complete", "()"]);
    expect(answers("g[()]")).toEqual(["stuck"]);
    // The world's two results are the check's count, not a call's: g[()] is
    // not an example of "several results". It is stuck in nat, behind the
    // results, and that is what is reported, as for any type that is stuck.
    const [g] = reportsNamed(`${definitions}; 0`, "g");
    expect(g?.verdict).toBe("stuck");
    expect(g?.findings).toMatchObject([
      {
        kind: "stuck",
        message: "declared <decides>, but this function may get stuck: >= only accepts integers.",
        witness: "()",
      },
    ]);
    expect(g?.notes).toEqual([]);
    // The machine holds the check's error back: the world stays stuck in the match.
    const held = g?.worlds.find((world) => world.checkHeld);
    expect(held).toMatchObject({ status: "stuck", matched: false });
    expect(held?.check).toMatchObject({ finished: true, results: 2 });
    expect(g?.worlds.some((world) => world.status === "error")).toBe(false);
    expect(replay(definitions, "g").mismatches).toEqual([]);
    // A check that breaks inside the body while the match waits: it is
    // stuck, in the world as in the run, whatever the matches do.
    const broken = `nat(n: any)<decides> := { n >= 0; n };
pos(n: int)<decides> := { n > 0; n };
g(x: nat)<decides> := { tuple[x]; pos(0) }`;
    const [inner] = reportsNamed(`${broken}; 0`, "g");
    expect(inner?.worlds.some((world) => world.status === "stuck" && !world.checkHeld)).toBe(true);
    expect(ending(`${broken}; g[()]`)).toBe("stuck");
    expect(inner?.verdict).toBe("stuck");
    expect(inner?.findings).toMatchObject([{ kind: "stuck", witness: "()", unconfirmed: false }]);
    // The world of 0, failed by its check with nat's match unfinished, is not read.
    expect(inner?.inconclusive).toEqual([{ kind: "held-ending" }]);
    expect(inner?.notes).toEqual([]);
    expect(replay(broken, "g").mismatches).toEqual([]);
    expect(runsOver(broken, "g", ["()"]).violations).toEqual([
      "g[()]: stuck in its parameter's matches. >= only accepts integers. pos(0) gave no result, but its results must be exactly one: the check is stuck.",
    ]);
    // A body with no result on such an argument: the run fails. No match
    // rejected the argument, so it is a call, with no result.
    const none = "nat(n: any)<decides> := { n >= 0; n }; g(x: nat)<succeeds> := { int[x]; 1 }";
    expect(ending(`${none}; all{g[()]}`)).toBe("complete");
    expect(ending(`${none}; all{g[3]}`)).toBe("complete");
    // (Inconclusive, not violated: the checked run's count of none is not
    // the count of a call to g[()].)
    const [failing] = reportsNamed(`${none}; 0`, "g");
    expect(failing?.verdict).toBe("inconclusive");
    expect(failing?.findings).toEqual([]);
    expect(failing?.inconclusive).toEqual([{ kind: "held-ending" }]);
    expect(failing?.notes).toEqual([]);
    expect(replay(none, "g").mismatches).toEqual([]);
    expect(runsOver(none, "g", ["()", "3"]).violations).toEqual([]);
    // Under <decides> the check fails the world at once, the match still
    // unfinished: not read either, so not proved.
    const allowed = none.replace("<succeeds>", "<decides>");
    const [fine] = reportsNamed(`${allowed}; 0`, "g");
    expect([fine?.verdict, fine?.findings, fine?.notes]).toEqual(["inconclusive", [], []]);
    expect(fine?.inconclusive).toEqual([{ kind: "held-ending" }]);
    expect(replay(allowed, "g").mismatches).toEqual([]);
    expect(runsOver(allowed, "g", ["()", "3"]).violations).toEqual([]);
    // A match that fails is not a call, as ever: a nat that asks for an
    // integer rejects the tuple before the body's failure counts.
    const typed = none.replace("(n: any)<decides> :=", "(n: int)<decides> :=");
    const [rejecting] = reportsNamed(`${typed}; 0`, "g");
    expect([rejecting?.verdict, rejecting?.findings, rejecting?.notes]).toEqual(["proved", [], []]);
    expect(grid(typed, "g")).toMatchObject({ inapplicable: null, violations: [] });
    // A match that waits with the check passed is a run stuck in it: the function's.
    const [plain] = reportsNamed(
      "nat(n: any)<decides> := { n >= 0; n }; f(x: nat)<succeeds> := 1; 0",
      "f",
    );
    expect(plain?.notes).toEqual([]);
    expect(plain?.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function may get stuck: >= only accepts integers.",
    ]);
  });

  it("reads the matches once the program has bound what they wait on (B)", () => {
    // t waits for c, which the program binds after the check has miscounted:
    // the world waits with it, and is read with its matches done.
    const captured = `exists c {
  t(n: any)<decides> := { n >= c; n };
  g(x: t)<decides> := (1 | 2);
  c = 0;
  all{g[5]}
}`;
    expect(new Machine(parse(captured)).run().answers.map((answer) => answer.text)).toEqual([
      "(1, 2)",
    ]);
    const [g] = reportsNamed(captured, "g");
    expect(g?.verdict).toBe("violated");
    // On a tuple t never finishes: the call is stuck in it, behind the two results.
    expect(g?.findings).toMatchObject([
      { message: "declared <decides>, but this function may give several results", witness: "0" },
      {
        message: "declared <decides>, but this function may get stuck: >= only accepts integers.",
        witness: "()",
      },
    ]);
    // A type defined after the function, whose body ends before the type is bound.
    const late = (source: string) =>
      verdicts(parse(source), { source })
        .functions.filter((verdict) => verdict.name === "f")
        .map((verdict) => [
          verdict.verdict,
          verdict.findings.map((finding) => [finding.message, finding.witness]),
        ]);
    expect(
      late("f(x: nat)<succeeds> := (1 | 2); nat(n: any)<decides> := { n >= 0; n }; 0"),
    ).toEqual([
      [
        "violated",
        [
          ["declared <succeeds>, but this function may give several results", "f[0]"],
          [
            "declared <succeeds>, but this function may get stuck: >= only accepts integers.",
            "f[()]",
          ],
        ],
      ],
    ]);
    expect(late("f(x: t)<fails> := 1; t := int; 0")).toEqual([
      ["violated", [["declared <fails>, but this function may succeed", "f[0]"]]],
    ]);
    // Never bound, the type leaves every world in its match, and every run
    // with it: the count the check saw meanwhile is no call's, and the
    // function is stuck, not violated.
    const never = "exists t { f(x: t)<fails> := 1; 0 }";
    expect(reports(never).map((report) => [report.verdict, report.notes])).toEqual([["stuck", []]]);
    expect(messagesOf(never)).toEqual([
      [
        "declared <fails>, but this function may get stuck: Application waits for its function or tuple.",
      ],
    ]);
    expect(ending("exists t { f(x: t)<fails> := 1; f[0] }")).toBe("stuck");
  });

  it("takes a check that breaks inside the parameter's matches for a stuck call", () => {
    const bad = "bad(n: any)<decides> := { check<succeeds>{ n > 0 }; n }";
    const f = "f(x: bad)<succeeds> := 1";
    for (const definitions of [`${bad}; ${f}`, `${f}; ${bad}`]) {
      expect(ending(`${definitions}; f[0]`)).toBe("stuck");
      const [report] = reportsNamed(`${definitions}; 0`, "f");
      expect(report?.verdict).toBe("stuck");
      // On 0 the check in bad is stuck, on a tuple its `>`: two places, each with its call.
      expect(report?.findings.map((finding) => [finding.problem.kind, finding.witness])).toEqual([
        ["stuck", "0"],
        ["stuck", "()"],
      ]);
      expect(report?.worlds.some((world) => world.status === "error")).toBe(false);
    }
  });

  it("reads no count from a checked run stuck on its own check while a match waits", () => {
    // The checked form has a check the run does not: on a tuple it is stuck
    // on two results, where the run is stuck in nat. Not an example of a
    // count: it shows the stuck run, the results waiting on nat.
    const program = parse(`nat(n: any)<decides> := { n >= 0; n };
g(x: nat)<decides> := ((int[x]; (1 | 2)) | (tuple[x]; (1 | 2)));
0`);
    const g = definitionOf(program, "g");
    if (g === null) throw new Error("g is defined.");
    const several = (argument: string) => {
      const call = checkedCallOf(program, g, argument);
      if (call === null) throw new Error("g is defined at top level.");
      return [new Machine(call.program).run(5_000).status, shownOnCall(program, g, argument)];
    };
    expect(several("()")).toEqual(["stuck", [{ kind: "stuck" }]]);
    expect(several("0")).toEqual(["stuck", [{ kind: "count", results: 2 }]]);
    const search = exampleSearch(program);
    const shows = (shown: { kind: string; results?: number }) =>
      shown.kind === "count" && (shown.results ?? 0) > 1;
    expect(search.confirms(g, "()", shows)).toBe(false);
    expect(search.confirms(g, "0", shows)).toBe(true);
  });

  it("takes a check stuck in the body, with alternatives still to run, for a stuck call (stuck type)", () => {
    // The first alternative breaks a check, so the function's check waits
    // on it for good, the second never run (head-first): the world is
    // stuck, and so is a run on a tuple, in nat and in that check.
    const definitions = `nat(n: any)<decides> := { n >= 0; n };
f(x: nat)<decides> := { tuple[x]; (check<succeeds>{ fail } | 1) }`;
    expect(ending(`${definitions}; f[()]`)).toBe("stuck");
    expect(ending(`${definitions}; all{f[3]}`)).toBe("complete");
    const [f] = reportsNamed(`${definitions}; 0`, "f");
    expect(f?.worlds.some((world) => world.checkHeld)).toBe(false);
    expect(f?.verdict).toBe("stuck");
    expect(f?.findings).toMatchObject([{ kind: "stuck", witness: "()", unconfirmed: false }]);
    // The world of 3, failed by its check with nat's match unfinished, is not read.
    expect(f?.inconclusive).toEqual([{ kind: "held-ending" }]);
    expect(f?.notes).toEqual([]);
    const replayed = replay(definitions, "f");
    expect(replayed.mismatches).toEqual([]);
    expect(replayed.skipped.map((world) => world.reason)).toContain(HELD_UNREAD);
    expect(runsOver(definitions, "f", ["()", "3"])).toEqual({
      runs: 2,
      finished: 1,
      violations: [
        "f[()]: stuck in its parameter's matches. >= only accepts integers. check<succeeds> { fail } gave no result, but its results must be exactly one: the check is stuck.",
      ],
    });
  });

  it("shows a stuck example only from a run that reaches the stuck alternative first (stuck type)", () => {
    // The type chooses: one alternative is stuck on a tuple, the other
    // breaks a check on every argument. A run reaches the second only past
    // the first (head-first, as iter ALL): on a tuple it is stuck in `>=`,
    // and otherwise on the broken check, as Essential Verse is.
    const definitions = `nat(n: any)<iterates> := { (n >= 0; n) | check<succeeds>{ fail } };
f(x: nat)<succeeds> := 1`;
    expect(ending(`${definitions}; f[()]`)).toBe("stuck");
    expect(ending(`${definitions}; f[0]`)).toBe("stuck");
    const program = parse(`${definitions}; 0`);
    const f = definitionOf(program, "f");
    if (f === null) throw new Error("f is defined.");
    const shown = (argument: string) => shownOnCall(program, f, argument);
    expect(shown("()")).toEqual([{ kind: "stuck" }]);
    expect(shown("0")).toEqual([{ kind: "stuck" }]);
    const report = verify(program).of(f);
    expect(report?.verdict).toBe("stuck");
    // Each place is shown with a call stuck there, not one stuck elsewhere.
    expect(
      report?.findings.map((finding) => [finding.problem.kind, finding.witness, finding.message]),
    ).toEqual([
      [
        "stuck",
        "()",
        "declared <succeeds>, but this function may get stuck: >= only accepts integers.",
      ],
      [
        "stuck",
        "0",
        "declared <succeeds>, but this function may get stuck: check<succeeds> { fail } gave no result, but its results must be exactly one: the check is stuck.",
      ],
    ]);
    // Replay holds a world of a choosing match to how the call ends, though
    // not to a count: each stuck world to a run that is stuck.
    const replayed = replay(definitions, "f");
    expect(replayed.mismatches).toEqual([]);
    expect(replayed.replayed).toBe(2);
    expect(replayed.skipped.map((skipped) => skipped.reason)).toEqual([
      "the parameter's matches made a choice: a call's count is the sum over its alternatives",
      "the parameter's matches made a choice: a call's count is the sum over its alternatives",
    ]);
    // Without the broken check, the stuck alternative is the run's, and is its example.
    const stuck = `nat(n: any)<iterates> := { (n >= 0; n) | (int[n]; n) };
f(x: nat)<decides> := 1`;
    expect(ending(`${stuck}; f[()]`)).toBe("stuck");
    const [choosing] = reportsNamed(`${stuck}; 0`, "f");
    expect(choosing?.findings.map((finding) => [finding.problem.kind, finding.witness])).toEqual([
      ["stuck", "()"],
    ]);
    expect(replay(stuck, "f").mismatches).toEqual([]);
  });

  it("finds its examples by counting steps, never by a clock", () => {
    const source = `g(n: int)<succeeds>: int := n;
f(x: int)<succeeds> := { g[x]; fail };
h(x: int)<succeeds> := { y := x * x; if (y < 0) then { fail } else { 1 } };
0`;
    const shown = () =>
      verdicts(parse(source), { source }).diagnostics.map((diagnostic) => [
        diagnostic.message,
        diagnostic.witness,
      ]);
    const expected = shown();
    expect(expected).toEqual([
      ["declared <succeeds>, but this function fails", "f[0]"],
      ["declared <succeeds>, but this function may fail (no example found)", null],
    ]);
    // With no clock to read, the same.
    const clock = vi.spyOn(Date, "now").mockImplementation(() => {
      throw new Error("The search reads no clock.");
    });
    try {
      expect(shown()).toEqual(expected);
    } finally {
      clock.mockRestore();
    }
    // A function whose runs never end uses up its steps and has no example.
    const spins = parse(
      "spin(n: any)<iterates> := spin[n]; f(x: any)<decides> := (spin[x] | 1 | 2); 0",
    );
    const f = definitionOf(spins, "f");
    if (f === null) throw new Error("f is defined.");
    expect(exampleSearch(spins).find(f, () => true)).toBeNull();
  });

  it("names nothing the source does not write in a wait on an outer value", () => {
    expect(
      readerText("Outer variable ?$1#7 can be checked but not bound inside this search."),
    ).toBe(
      "A value from outside this search that is not known yet can be checked but not bound inside this search.",
    );
    expect(readerText("Outer variable ?c#2 can be checked; ⟨x⟩ = ?$4#9, f($1)")).toBe(
      "Outer variable c can be checked; x = an intermediate value, f(…)",
    );
  });

  it("bounds a concrete run by what its steps print, in the search and in both oracles (C)", () => {
    const definitions = "f(x: any)<decides> := ((1 | 2) | f[(x, x)])";
    expect(boundedRun(parse(`${definitions}; all{f[1]}`), 5_000)).toBeNull();
    // A run that ends is what Machine.run gives.
    const plain = parse("f(x: int) := x + 1; (f[1] | f[2])");
    expect(boundedRun(plain, 100)?.answers).toEqual(new Machine(plain).run(100).answers);
    expect(boundedRun(plain, 3)?.status).toBe("limited");
    const program = parse(`${definitions}; 0`);
    const f = definitionOf(program, "f");
    if (f === null) throw new Error("f is defined.");
    const search = exampleSearch(program);
    expect(search.find(f, (shown) => shown.kind === "count" && shown.results > 1)).toBeNull();
    expect(search.confirms(f, "0", () => true)).toBe(false);
    expect(runsOver(definitions, "f", ["0", "(1, 2)"])).toEqual({
      runs: 2,
      finished: 0,
      violations: [],
    });
    expect(() => replay(definitions, "f")).not.toThrow();
  });

  it("claims that every call fails only where every world was read (M3)", () => {
    // On an integer f fails; on anything else it calls an unknown value,
    // which verify does not model: f[(1,)] returns 1.
    const source = "f(x: any)<succeeds> := if (int[x]) then { fail } else { x[0] }";
    expect(new Machine(parse(`${source}; f[(1,)]`)).run().answers[0]?.text).toBe("1");
    const [f] = reports(`${source}; 0`);
    expect(f?.findings).toMatchObject([
      { message: "declared <succeeds>, but this function may fail", problem: { always: false } },
    ]);
    expect(f?.inconclusive).toHaveLength(1);
    // Where every world is read and fails, the claim is of every call.
    expect(messagesOf("f(x: any)<succeeds> := { int[x]; fail }; 0")).toEqual([
      ["declared <succeeds>, but this function fails"],
    ]);
  });

  it("carries an unknown callee through every caller that relies on it (M4)", () => {
    // h is unknown (a reference); g takes h by its declaration, and f takes g by its.
    const source = `h(x: int)<succeeds>: int := { var c := x; c };
g(x: int)<succeeds>: int := h[x];
f(x: int)<succeeds> := g[x];
0`;
    const [h, g, f] = reports(source);
    expect(h?.inconclusive.map(inconclusiveText)).toEqual([
      "Verify does not model references yet.",
    ]);
    expect([g?.verdict, f?.verdict]).toEqual(["inconclusive", "inconclusive"]);
    expect(g?.inconclusive).toEqual([{ kind: "unverified-callee" }]);
    expect(f?.inconclusive).toEqual([{ kind: "unverified-callee" }]);
    expect(f?.reliedOn.map(({ verdict }) => verdict)).toEqual(["inconclusive"]);
  });

  it("bounds a product from below only by the signs it knows (M9)", () => {
    // x <= 5 and y <= 3 say nothing of x * y: f(1, 1) succeeds.
    const source = "f(x: int, y: int)<fails> := { x <= 5; y <= 3; x * y < 15 }";
    expect(ending(`${source}; f[1, 1]`)).toBe("complete");
    const [f] = reports(`${source}; 0`);
    expect(f?.verdict).toBe("violated");
    expect(f?.findings).toMatchObject([
      { message: "declared <fails>, but this function may succeed", unconfirmed: false },
    ]);
    // Both at most zero, the product is at least the product of the bounds.
    const signed = "f(x: int, y: int)<fails> := { x <= -5; y <= -3; x * y < 15 }";
    expect(reports(`${signed}; 0`)[0]?.verdict).toBe("proved");
    expect(grid(signed, "f").violations).toEqual([]);
  });

  it("runs a callee that captures an unknown instead of taking its declaration (M11)", () => {
    // g waits for c, which nothing binds. Taken by its declaration, g[x]
    // would return, and f be proved relative to g.
    const source = `exists c {
  g(u: int)<succeeds>: int := { c > 0; u };
  f(x: int)<succeeds> := g[x];
  0
}`;
    const [g, f] = reports(source);
    expect([g?.verdict, f?.verdict]).toEqual(["stuck", "stuck"]);
    expect(f?.relies).toEqual([]);
    expect(f?.findings[0]?.message).toBe(
      "declared <succeeds>, but this function may get stuck: > needs two known integer operands.",
    );
  });

  it("discharges a result its range waits on only where every wait is for good (M7)", () => {
    // On a tuple the range's first alternative waits for good (>= on a
    // tuple) and its second on a variable: not known to be for good, so the
    // world is not discharged, and f has no verdict.
    const source = `g(n: int)<succeeds>: ((r: any)<iterates> => { (r >= 0; r) | (tuple[r]; exists y { y > 0; r }) }) := n;
f(x: int)<succeeds> := { g[x]; 1 };
0`;
    const [f] = reportsNamed(source, "f");
    expect(f?.verdict).toBe("inconclusive");
    expect(f?.inconclusive.map((reason) => reason.kind)).toContain("declaration-waits");
    // Every wait for good: no finished run of g returns such a result, and
    // the world is discharged. But it waited first, which proves nothing
    // (clean worlds), and g is stuck on -1 besides.
    const forGood = source.replace("exists y { y > 0; r }", "r >= 1; r");
    const [held] = reportsNamed(forGood, "f");
    expect(held?.inconclusive.map((reason) => reason.kind)).toEqual([
      "unverified-callee",
      "waited",
    ]);
    expect(held?.worlds.filter((world) => world.dropped === "discharged").length).toBe(3);
  });

  it("does not take the machine's nesting limit for a broken check (M15)", () => {
    // By its declaration count(n - 1) may fail, which leaves the check
    // stuck: a "may get stuck" no run shows, since every finished run
    // returns 0, so verify does not claim it. A run on 60 nests past the machine's limit, which is an
    // error of the machine's, not an example.
    const source = `count(n: int)<decides>: int := if (n < 1) then { 0 } else { one{ one{ one{ count(n - 1) } } } };
bound := 60;
0`;
    const program = parse(source);
    const count = definitionOf(program, "count");
    if (count === null) throw new Error("count is defined.");
    const call = checkedCallOf(program, count, "60");
    if (call === null) throw new Error("count is defined at top level.");
    const deep = new Machine(call.program).run(5_000);
    expect(deep.status).toBe("error");
    expect(shownOnCall(program, count, "60")).toEqual([]);
    // With no run to show it, and its world waited: stuck is not claimed.
    expect(verify(program).of(count)?.findings).toEqual([]);
    expect(verify(program).of(count)?.inconclusive).toMatchObject([
      { kind: "unconfirmed", problem: { kind: "stuck" }, unclean: ["waited"] },
    ]);
  });
});

/*
 * The verification's own check
 * is not the program's, so neither a verdict nor an example may rest on how
 * that check ends a run.
 */
describe("verify, machine mode: the check is verify's, the ending is the run's", () => {
  const findingsOf = (definitions: string) =>
    verify(parse(`${definitions}; 0`)).functions.at(-1)?.findings ?? [];
  /** How the call ends as the program runs it, with its answer when it has one. */
  const run = (definitions: string, argument: string) => {
    const result = new Machine(parse(`${definitions}; all{f[${argument}]}`)).run(20_000);
    return result.status === "complete" ? result.answers[0]?.text : result.status;
  };

  it("has no verdict where the body binds an unknown the parameter's type made", () => {
    // t gives x a fresh y that waits on y >= 0. In a call the body's x = 0
    // binds it; inside verify's check it may not, and the world is stuck
    // where no call is.
    const type = "t(n: int) := exists y { y >= 0; y }";
    const source = `${type}; f(x: t)<succeeds> := { x = 0; 1 }`;
    for (const argument of ["0", "-1", "3"]) expect(run(source, argument)).toBe("(1,)");
    const { report, mismatches, skipped } = replay(source, "f");
    expect(report.verdict).toBe("inconclusive");
    expect(report.findings).toEqual([]);
    expect(report.inconclusive).toEqual([{ kind: "binds-across-check" }]);
    expect(report.worlds.map((world) => world.bindsAcrossCheck)).toEqual([true, false]);
    expect(mismatches).toEqual([]);
    expect(skipped.map((world) => world.reason)).toEqual([
      "its body waits to bind an unknown the matches made, which a run binds",
    ]);
    // No run of it is stuck, whatever the checked form does.
    expect(runsOver(source, "f", GRID_ARGUMENTS).violations).toEqual([]);
    // With the type called in the body, the same binding is the check's
    // own; but y >= 0 waits for it, and a world that waited proves nothing.
    const called = checked(`${type}; f(x: int)<succeeds> := { y := t[x]; y = 0; 1 }`);
    expect([called.verdict, called.inconclusive]).toEqual(["inconclusive", [{ kind: "waited" }]]);
    // A search of the body's own may not bind it in a call either: stuck, with its run.
    const inner = `${type}; f(x: t)<succeeds> := { all{ x = 0 }; 1 }`;
    expect(run(inner, "0")).toBe("stuck");
    const stuck = checked(inner);
    expect(stuck.verdict).toBe("stuck");
    expect(stuck.findings).toMatchObject([{ kind: "stuck", witness: "0", unconfirmed: false }]);
    // A capture is the program's to bind: it is not made by the matches.
    const [captured] = verify(
      parse("exists c { f(x: int)<succeeds> := { c = 0; 1 }; 0 }"),
    ).functions;
    expect(captured?.worlds.some((world) => world.bindsAcrossCheck)).toBe(false);
  });

  it("confirms an example only by how the plain call ends", () => {
    const type = "t(n: any) := { (n >= 0; n) | check<succeeds>{ fail } }";
    const BROKEN =
      "check<succeeds> { fail } gave no result, but its results must be exactly one: the check is stuck.";
    // Every call that reaches the type's second alternative is stuck on
    // its check. On a tuple the first is stuck, and a call, head-first,
    // never gets past it: that call is stuck in `>=`, as in Essential Verse.
    const succeeds = `${type}; f(x: t)<fails> := 1`;
    for (const argument of ["0", "-1", "()"]) expect(run(succeeds, argument)).toBe("stuck");
    expect(
      findingsOf(succeeds).map(({ message, witness, unconfirmed }) => [
        message,
        witness,
        unconfirmed,
      ]),
    ).toEqual([
      ["declared <fails>, but this function may succeed (no example found)", null, true],
      ["declared <fails>, but this function may get stuck: >= only accepts integers.", "()", false],
      [`declared <fails>, but this function may get stuck: ${BROKEN}`, "0", false],
    ]);
    // The oracle reads the same runs: stuck on the check, and stuck on ().
    expect(runsOver(succeeds, "f", ["0"])).toEqual({
      runs: 1,
      finished: 0,
      violations: [`f[0]: stuck. ${BROKEN}`],
    });
    expect(runsOver(succeeds, "f", ["()"]).violations).toEqual([
      "f[()]: stuck in its parameter's matches, with the body's results waiting.",
    ]);
    // The reverse: the body fails beside the type's broken check, so every
    // call ends with no result (a failure fails the branch the stuck check
    // is in), and nothing says "may get stuck".
    const fails = `${type}; f(x: t)<succeeds> := fail`;
    for (const argument of ["0", "-1", "()"]) expect(run(fails, argument)).toBe("()");
    expect(
      findingsOf(fails).map(({ message, witness, unconfirmed }) => [message, witness, unconfirmed]),
    ).toEqual([["declared <succeeds>, but this function may fail", "0", false]]);
  });

  it("does not read a check of the matches that a failing body leaves behind as the call's", () => {
    // The run is the ground truth. In the type's second alternative a call
    // is stuck on the type's check, and the body's fail beside it fails the
    // call, with no result. So does the world, never "may get stuck".
    const type = "t(n: any) := { (n >= 0; n) | check<succeeds>{ fail } }";
    const decides = `${type}; f(x: t)<decides> := fail`;
    for (const argument of ["0", "-1", "()"]) expect(run(decides, argument)).toBe("()");
    const decided = replay(decides, "f");
    expect(decided.mismatches).toEqual([]);
    expect(decided.report.verdict).toBe("inconclusive");
    expect(decided.report.findings).toEqual([]);
    expect(decided.report.inconclusive.map((reason) => reason.kind)).toEqual(["held-ending"]);
    // Under <succeeds> the calls with no result are found, with their run.
    const succeeds = `${type}; f(x: t)<succeeds> := fail`;
    const failed = replay(succeeds, "f");
    expect(failed.mismatches).toEqual([]);
    expect(failed.report.verdict).toBe("violated");
    expect(failed.report.findings).toMatchObject([
      {
        message: "declared <succeeds>, but this function may fail",
        witness: "0",
        unconfirmed: false,
      },
    ]);
    expect(failed.report.inconclusive.map((reason) => reason.kind)).toEqual(["held-ending"]);
    // A body that cannot fail leaves the call stuck on the type's check.
    const value = `${type}; f(x: t)<decides> := 1`;
    expect(run(value, "0")).toBe("stuck");
    const broken = replay(value, "f");
    expect(broken.mismatches).toEqual([]);
    expect(broken.report.inconclusive).toEqual([]);
    expect(broken.report.findings[1]).toMatchObject({
      problem: { kind: "stuck" },
      witness: "0",
      unconfirmed: false,
    });
  });

  it("reads how a call ends from the call as written, and a count from the checked form", () => {
    const definitions = "nat(n: any) := { n >= 0; n }; f(x: nat)<fails> := 1";
    const program = parse(`${definitions}; 0`);
    const f = definitionOf(program, "f");
    if (f === null) throw new Error("f is defined.");
    const ended = (argument: string) => {
      const plain = plainCallOf(program, f, argument);
      if (plain === null) throw new Error("f is defined at top level.");
      const result = boundedRun(plain, 5_000);
      return result === null ? null : endingOf(result);
    };
    expect(ended("3")).toEqual({ kind: "results", total: 1 });
    // A rejected argument and a body with no result both end with none.
    expect(ended("-1")).toEqual({ kind: "results", total: 0 });
    expect(ended("()")).toMatchObject({ kind: "stuck", waits: ">= only accepts integers." });
    const search = exampleSearch(program);
    const counts = (results: number) => (argument: string) =>
      search.confirms(f, argument, (shown) => shown.kind === "count" && shown.results === results);
    expect(counts(1)("3")).toBe(true);
    // No count is shown that the plain call has no results for.
    expect(counts(1)("-1")).toBe(false);
    expect(search.confirms(f, "()", (shown) => shown.kind === "stuck")).toBe(true);
    expect(search.confirms(f, "()", (shown) => shown.kind === "count")).toBe(false);
  });

  it("shows a body's broken check whatever another alternative of the matches counts", () => {
    // The type's first alternative gives the body one result; in its
    // second the body breaks a check, and so every call is stuck.
    const source = `t(n: any) := (0 | 1);
f(x: t)<succeeds> := if (x = 0) then { 1 } else { check<succeeds>{ fail } }`;
    expect(run(source, "0")).toBe("stuck");
    expect(findingsOf(source)).toMatchObject([
      {
        message:
          "declared <succeeds>, but this function may get stuck: check<succeeds> { fail } gave no result, but its results must be exactly one: the check is stuck.",
        witness: "0",
        unconfirmed: false,
      },
    ]);
    expect(runsOver(source, "f", ["0"]).violations).toHaveLength(1);
  });

  it("says 'every call' only where no callee, however far down, breaks its declaration", () => {
    // g returns n <= 0 against its range, which leaves its check stuck; u
    // takes g's declaration, and its range discharges f's world of x <= 0,
    // which stands for the run f[0], stuck. Through a broken callee nothing
    // is proved, and through one that is not proved nothing is read.
    const source = `g(n: int)<succeeds>: ((r: any)<decides> => { n > 0; r }) := n;
u(n: int)<succeeds>: ((r: any)<decides> => { n > 0; r }) := g[n];
f(x: int)<succeeds> := { one{ u[x] | 1 }; x <= 0 }`;
    expect(run(source, "0")).toBe("stuck");
    const [g, u, f] = reportsNamed(`${source}; 0`, "g", "u", "f");
    expect([g?.verdict, u?.verdict, f?.verdict]).toEqual(["stuck", "inconclusive", "inconclusive"]);
    expect(f?.reliedOn.map((relied) => relied.verdict)).toEqual(["inconclusive"]);
    expect(f?.findings).toEqual([]);
    // Where every callee down the chain keeps its declaration, "every call" is said.
    const kept = `g(n: int)<decides>: ((r: any)<decides> => { n > 0; r }) := { n > 0; n };
u(n: int)<decides>: ((r: any)<decides> => { n > 0; r }) := g[n];
f(x: int)<succeeds> := { u[x]; x <= 0 }`;
    const keeps = reportsNamed(`${kept}; 0`, "g", "u", "f");
    expect(keeps.map((report) => report?.verdict)).toEqual(["proved", "proved", "violated"]);
    expect(keeps[2]?.findings).toMatchObject([
      { message: "declared <succeeds>, but this function fails", problem: { always: true } },
    ]);
  });

  it("takes no search of the program's own for the injected call", () => {
    // The top-level one is stuck on its broken check, and all{f[0]} still
    // runs beside it: the call's own branches are read, never the one's.
    const broken = "one{ check<succeeds>{ fail } }";
    const source = `f(x: int)<succeeds> := if (x * x < 0) then { check<succeeds>{ fail } } else { 1 };
${broken}`;
    expect(new Machine(parse(`${source}; all{f[0]}`)).run().status).toBe("stuck");
    const program = parse(`${source}; 0`);
    const f = definitionOf(program, "f");
    if (f === null) throw new Error("f is defined.");
    const plain = plainCallOf(program, f, "0");
    if (plain === null) throw new Error("f is defined at top level.");
    const result = boundedRun(plain, 5_000);
    expect(result?.status).toBe("stuck");
    expect(result === null ? undefined : endingOf(result)).toEqual({ kind: "results", total: 1 });
    expect(exampleSearch(program).confirms(f, "0", (shown) => shown.kind === "stuck")).toBe(false);
    for (const finding of verify(program).of(f)?.findings ?? []) {
      expect(finding).toMatchObject({ witness: null, unconfirmed: true });
    }
    // Nor does the grid count that check against a function.
    expect(runsOver(`f(x: int)<succeeds> := x; ${broken}`, "f", ["0", "1"])).toEqual({
      runs: 2,
      finished: 2,
      violations: [],
    });
  });

  it("shows a call as an example of the check it breaks, not of another", () => {
    // No argument takes the first branch (x * x < 0 is a world the facts
    // allow); f[0] breaks the second check only.
    const source =
      "f(x: int)<decides> := if (x * x < 0) then { check<fails>{ 1 } } else { check<succeeds>{ fail } }";
    expect(run(source, "0")).toBe("stuck");
    const found = findingsOf(source).map(({ message, witness, unconfirmed }) => [
      message,
      witness,
      unconfirmed,
    ]);
    // The first has no run to show it, so it is not claimed (clean worlds).
    expect(found).toEqual([
      [
        "declared <decides>, but this function may get stuck: check<succeeds> { fail } gave no result, but its results must be exactly one: the check is stuck.",
        "0",
        false,
      ],
    ]);
  });

  it("takes a body that fails beside a broken check for a call with no result", () => {
    // A failure beside a stuck check fails the branch, in a call and inside
    // the verification's check alike: no result, on every argument.
    const sources = ["t(n: any) := { (n >= 0; n) | fail }", "t(n: any) := (n | fail)"].map(
      (type) => `${type}; f(x: t)<decides> := { check<succeeds>{ fail }; fail }`,
    );
    for (const source of sources) {
      for (const argument of ["0", "-1", "()", "((q: any) => q)"])
        expect(run(source, argument)).toBe("()");
      const { report, mismatches } = replay(source, "f");
      expect(mismatches).toEqual([]);
      expect(report.findings).toEqual([]);
    }
    // (On a tuple the first type never finishes, and the world, failed by
    // its check meanwhile, is not read.)
    // Every world of either waited on the broken check before it failed,
    // which proves nothing (clean worlds).
    const [held, plainType] = sources.map((source) => replay(source, "f").report);
    expect(held?.verdict).toBe("inconclusive");
    expect(held?.inconclusive).toEqual([{ kind: "waited" }, { kind: "held-ending" }]);
    expect([plainType?.verdict, plainType?.inconclusive]).toEqual([
      "inconclusive",
      [{ kind: "waited" }],
    ]);
    // Where the body does not fail afterwards, calls are stuck on the check, and one shows it.
    const BROKEN =
      "check<succeeds> { fail } gave no result, but its results must be exactly one: the check is stuck.";
    const breaks =
      "t(n: any) := { (n >= 0; n) | fail }; f(x: t)<decides> := { check<succeeds>{ fail }; 1 }";
    expect(run(breaks, "0")).toBe("stuck");
    expect(run(breaks, "()")).toBe("stuck");
    const broken = replay(breaks, "f");
    expect(broken.mismatches).toEqual([]);
    expect(broken.report.inconclusive).toEqual([]);
    expect(broken.report.findings).toMatchObject([
      { message: `declared <decides>, but this function may get stuck: ${BROKEN}`, witness: "0" },
      {
        message: `declared <decides>, but this function may get stuck: >= only accepts integers. ${BROKEN}`,
        witness: "()",
      },
    ]);
    // With no choice in the matches it is the same: the call fails.
    const plain = "f(x: int)<decides> := { check<succeeds>{ fail }; fail }";
    expect(run(plain, "0")).toBe("()");
    expect(checked(plain).verdict).toBe("inconclusive");
  });

  it("shows a call as an example of where it is stuck, not of another place", () => {
    // No argument takes the first branch; f[0] waits on y > 0.
    const source =
      "f(x: int)<succeeds> := if (x * x < 0) then { () + 1 } else { exists y { y > 0; 1 } }";
    expect(run(source, "0")).toBe("stuck");
    expect(
      findingsOf(source).map(({ message, witness, unconfirmed }) => [
        message,
        witness,
        unconfirmed,
      ]),
    ).toEqual([
      // The first branch's stuck world has no run to show it: not claimed.
      [
        "declared <succeeds>, but this function may get stuck: > needs two known integer operands.",
        "0",
        false,
      ],
    ]);
  });

  it("counts against a function only what its call does, on the grid", () => {
    const BROKEN =
      "check<succeeds> { fail } gave no result, but its results must be exactly one: the check is stuck.";
    const type = "t(n: any) := { (n >= 0; n) | fail }";
    // The call ends with no result, which <decides> allows, and so does the
    // checked run: the body's fail fails the branch its stuck check is in.
    const skipped = `${type}; f(x: t)<decides> := { check<succeeds>{ fail }; fail }`;
    expect(runsOver(skipped, "f", ["()", "0"])).toEqual({ runs: 2, finished: 2, violations: [] });
    // The function's own count is still held to the effect, and a call stuck on a check.
    expect(runsOver(`${type}; f(x: t)<succeeds> := fail`, "f", ["0"]).violations).toEqual([
      `f[0]: ${BROKEN}`,
    ]);
    expect(runsOver(`${type}; f(x: t)<fails> := 1`, "f", ["0"]).violations).toHaveLength(1);
    expect(
      runsOver(`${type}; f(x: t)<decides> := { check<succeeds>{ fail }; 1 }`, "f", ["0"]),
    ).toEqual({ runs: 1, finished: 0, violations: [`f[0]: stuck in its body. ${BROKEN}`] });
  });

  it("reads no world whose body was held back from a binding a call makes, however it ended", () => {
    const UNREPLAYED = "its body waits to bind an unknown the matches made, which a run binds";
    // In a call x = -1 binds the type's y, which wakes the type's check
    // and breaks it, and the body's fail fails the call. The verification's
    // body cannot bind y, goes on to fail, and the world ended "failed".
    const errors = `t(n: int) := exists y { check<succeeds>{ y >= 0 }; y };
f(x: t)<decides> := { x = -1; fail }`;
    for (const argument of ["0", "-1", "3"]) expect(run(errors, argument)).toBe("()");
    // The reverse: in a call y = -1 fails the type's y >= 0 before the
    // body's check; in the verification that check breaks.
    const fails = `t(n: int) := exists y { y >= 0; y };
f(x: t)<decides> := { x = -1; check<succeeds>{ fail } }`;
    for (const argument of ["0", "-1", "3"]) expect(run(fails, argument)).toBe("()");
    for (const source of [errors, fails]) {
      const { report, mismatches, skipped } = replay(source, "f");
      expect(mismatches).toEqual([]);
      expect(skipped.map((world) => world.reason)).toEqual([UNREPLAYED]);
      expect(report.verdict).toBe("inconclusive");
      expect(report.findings).toEqual([]);
      expect(report.inconclusive).toEqual([{ kind: "binds-across-check" }]);
      // The body's branch ended (failed, or broke a check): the wait is
      // kept from when it was made, not read from how the branch ended.
      expect(report.worlds.map((world) => world.bindsAcrossCheck)).toEqual([true, false]);
    }
    // A count behind such a wait is no call's either.
    const counted = `t(n: int) := exists y { y >= 0; y };
f(x: t)<succeeds> := ((x = 5; 1) | (x = 6; 2))`;
    expect(run(counted, "0")).toBe("(1, 2)");
    expect(reportsNamed(`${counted}; 0`, "f")[0]).toMatchObject({
      verdict: "inconclusive",
      findings: [],
      inconclusive: [{ kind: "binds-across-check" }],
    });
    // A parameter the matches do bind is only read early, if at all: proved as before.
    expect(checked("f(x: int)<succeeds> := { x = x; y := x + 1; y - 1 = x; 1 }").verdict).toBe(
      "proved",
    );
  });

  it("shows the count of every alternative of the matches, not the first", () => {
    const type = "t(n: any) := (0 | 1)";
    // One result where x is 0, two where it is 1: three in all.
    const several = `${type}; f(x: t)<decides> := if (x = 0) then { 1 } else { (1 | 2) }`;
    expect(run(several, "0")).toBe("(1, 1, 2)");
    expect(findingsOf(several)).toMatchObject([
      {
        message: "declared <decides>, but this function may give several results",
        witness: "0",
        unconfirmed: false,
      },
    ]);
    expect(runsOver(several, "f", ["0"])).toEqual({
      runs: 1,
      finished: 1,
      violations: [
        "f[0]: check<decides> { if (x = 0) the… gave 2 results (1, 2), but its results must be at most one: the check is stuck.",
      ],
    });
    // One result where x is 0, none where it is 1.
    const none = `${type}; f(x: t)<succeeds> := if (x = 0) then { 1 } else { fail }`;
    expect(run(none, "0")).toBe("(1,)");
    expect(findingsOf(none)).toMatchObject([
      {
        message: "declared <succeeds>, but this function may fail",
        witness: "0",
        unconfirmed: false,
      },
    ]);
    expect(runsOver(none, "f", ["0"]).violations).toHaveLength(1);
    expect(runsOver(none, "f", ["0"]).unestablished).toBeUndefined();
  });

  it("reads no ending but waiting results from a world whose match never finishes", () => {
    // On a tuple the type's condition waits, and its pending `if` may make
    // a choice: in a call that holds the body's choice back, and the call
    // is stuck. Inside the check the body forks and fails twice.
    const type = "t(n: any) := if (n >= 0) then { (1 | 2) } else { 0 }";
    const fails = `${type}; f(x: t)<decides> := (fail | fail)`;
    expect(run(fails, "()")).toBe("stuck");
    const failed = replay(fails, "f");
    expect(failed.mismatches).toEqual([]);
    expect(failed.report).toMatchObject({
      verdict: "inconclusive",
      findings: [],
      inconclusive: [{ kind: "held-ending" }],
    });
    expect(failed.skipped.map((world) => world.reason)).toContain(HELD_UNREAD);
    // A check broken in such a body leaves the world stuck, and every call
    // is stuck too, before the choice: a stuck finding, with its call.
    const breaks = `t(n: any) := if (() >= 0) then { (1 | 2) } else { 0 };
f(x: t)<decides> := (check<succeeds>{ fail } | fail)`;
    for (const argument of ["0", "()"]) expect(run(breaks, argument)).toBe("stuck");
    const broken = replay(breaks, "f");
    expect(broken.mismatches).toEqual([]);
    expect(broken.report).toMatchObject({ verdict: "stuck", inconclusive: [] });
    expect(broken.report.findings).toMatchObject([
      { kind: "stuck", witness: "0", unconfirmed: false },
    ]);
    // Results that wait on the match are read: the call is stuck behind them.
    const waits = `${type}; f(x: t)<decides> := 1`;
    expect(run(waits, "()")).toBe("stuck");
    const stuck = replay(waits, "f");
    expect(stuck.mismatches).toEqual([]);
    expect(stuck.report.findings).toMatchObject([
      { kind: "stuck", witness: "()", unconfirmed: false },
    ]);
    // The grid: a stuck call is a violation; a count beside unfinished matches is not.
    expect(runsOver(fails, "f", ["()"]).violations).toEqual([
      "f[()]: stuck. >= only accepts integers.",
    ]);
    const none = "nat(n: any) := { n >= 0; n }; f(x: nat)<succeeds> := fail";
    expect(run(none, "()")).toBe("()");
    expect(runsOver(none, "f", ["()"]).violations).toEqual([]);
  });

  it("takes no count from an alternative whose match rejects the argument", () => {
    // On 0 the type makes y with y >= 0 waiting; the body binds it to -1,
    // and the match rejects: not a call. The checked body cannot bind y,
    // and counts none with the match still waiting.
    const source = `t(n: int) := if (n = 0) then { exists y { y >= 0; (y, n) } } else { (n, n) };
f(p: t)<succeeds> := { x := p[0]; z := p[1]; if (z = 0) then { x = -1; fail } else { if (z * z < 0) then { fail } else { 1 } } }`;
    expect(run(source, "0")).toBe("()");
    expect(run(source, "1")).toBe("(1,)");
    const program = parse(`${source}; 0`);
    const f = definitionOf(program, "f");
    if (f === null) throw new Error("f is defined.");
    expect(exampleSearch(program).confirms(f, "0", (shown) => shown.kind === "count")).toBe(false);
    expect(exampleSearch(program).confirms(f, "1", (shown) => shown.kind === "count")).toBe(true);
    expect(verify(program).of(f)?.findings).toMatchObject([
      {
        message: "declared <succeeds>, but this function may fail (no example found)",
        witness: null,
        unconfirmed: true,
      },
    ]);
    expect(runsOver(source, "f", ["0", "1"]).violations).toEqual([]);
  });

  it("calls the function's own closure for an example, whatever is shadowed where the call is put", () => {
    // f captures k = 1: it is stuck on 1, and returns on 0. The program's
    // last expression is inside another k, bound to 0.
    const source = `k := 1;
f(x: ((n: any) => if (n = k) then { () + 1 } else { n }))<succeeds> := 1;
exists k { k = 0; f[0] }`;
    const answer = (call: string) => {
      const result = new Machine(parse(source.replace("f[0]", call))).run(20_000);
      return result.status === "complete" ? result.answers[0]?.text : result.status;
    };
    expect(answer("f[0]")).toBe("1");
    expect(answer("f[1]")).toBe("stuck");
    const program = parse(source);
    const [f] = declaredFunctions(program);
    if (f === undefined) throw new Error("f is declared.");
    const search = exampleSearch(program);
    expect(search.confirms(f, "0", (shown) => shown.kind === "stuck")).toBe(false);
    expect(search.confirms(f, "0", (shown) => shown.kind === "count" && shown.results === 1)).toBe(
      true,
    );
    expect(search.confirms(f, "1", (shown) => shown.kind === "stuck")).toBe(true);
    expect(verify(program).of(f)?.findings).toMatchObject([
      { kind: "stuck", witness: "1", unconfirmed: false },
    ]);
    // The function's own name shadowed at the end: its closure is still the one called.
    const renamed = parse("f(x: int)<succeeds> := { x > 0; 1 }; exists f { f = 3; f }");
    const [g] = declaredFunctions(renamed);
    if (g === undefined) throw new Error("f is declared.");
    expect(verify(renamed).of(g)?.findings).toMatchObject([
      { message: "declared <succeeds>, but this function may fail", witness: "0" },
    ]);
  });

  it("keeps a copy of a verification that differs only in what its reading rests on", () => {
    // Two branches bind k, and each has its copy of f's verification. For
    // k = 1 the type makes y, and the body is held back from binding it;
    // for k = 0 it is not. Both copies' worlds end the same way.
    const program = (choice: string) => `exists k {
  t(n: int) := if (k = 0) then { 0 } else { exists y { check<succeeds>{ y >= 0 }; y } };
  f(x: t)<decides> := h[x];
  k = ${choice};
  h(v: any)<fails> := { v = -1; fail };
  0
}`;
    for (const choice of ["(0 | 1)", "(1 | 0)"]) {
      const source = program(choice);
      // Both branches run to the end: an error in the first would leave the
      // second unreached, head-first, with its copy as the fork left it.
      expect(new Machine(parse(source)).run(20_000).status).toBe("complete");
      const [f] = reportsNamed(source, "f");
      expect(f?.verdict).toBe("inconclusive");
      // f is made while k is unknown, and a world of it waited: neither is clean.
      expect(new Set(f?.inconclusive.map((reason) => reason.kind))).toEqual(
        new Set(["open-capture", "waited", "binds-across-check"]),
      );
      expect(f?.worlds.some((world) => world.bindsAcrossCheck)).toBe(true);
      expect(f?.worlds.some((world) => !world.bindsAcrossCheck && world.matched)).toBe(true);
    }
    // Copies that are the same in everything are still reported once.
    const same = verify(parse("exists c { f(x: int)<succeeds> := x; c = (0 | 1); f[c] }"))
      .functions[0];
    expect(same?.worlds).toHaveLength(2);
  });

  it("runs the program's last expression before an example's call", () => {
    // c is bound by the last expression: with it, f[0] returns 1.
    const source = `exists c {
  f(x: int)<succeeds> := { z := if (x * x < 0) then { () } else { c }; z + 1 };
  c = 0
}`;
    expect(
      new Machine(parse(source.replace("c = 0", "c = 0; all{ f[0] }"))).run().answers[0]?.text,
    ).toBe("(1,)");
    const program = parse(source);
    const [f] = declaredFunctions(program);
    if (f === undefined) throw new Error("f is declared.");
    expect(shownOnCall(program, f, "0")).toEqual([{ kind: "count", results: 1 }]);
    for (const finding of verify(program).of(f)?.findings ?? []) {
      expect(finding).toMatchObject({ kind: "stuck", witness: null, unconfirmed: true });
    }
    // A last expression with no result leaves no branch to call in, and
    // what it bound before failing matters: here it binds c, calls f, and
    // fails. Every call of f in the program returns; none is run after it.
    const failing = `exists c {
  f(x: int)<succeeds> := { z := if (x * x < 0) then { () } else { c }; z + 1 };
  finish(u: any) := { c = 0; all{f[0]}; fail };
  finish[0]
}`;
    const last = parse(failing);
    const [g] = declaredFunctions(last);
    if (g === undefined) throw new Error("f is declared.");
    expect(shownOnCall(last, g, "0")).toEqual([]);
    // So no run shows the stuck world, which waited: nothing is claimed.
    expect(verify(last).of(g)?.findings).toEqual([]);
    expect(
      verify(last)
        .of(g)
        ?.inconclusive.map((reason) => reason.kind),
    ).toContain("unconfirmed");
    // A function that always fails, in a program ending in a call of it: no example.
    const fails = parse("f(x: int)<succeeds> := { x > 0; fail }; f[1]");
    const [h] = declaredFunctions(fails);
    if (h === undefined) throw new Error("f is declared.");
    expect(shownOnCall(fails, h, "0")).toEqual([]);
  });
});

/*
 * <iterates>, the reference rewriter's fourth effect: any number of results.
 * No count breaks it; what is stuck or broken inside is still found.
 */
describe("verify, machine mode: <iterates>", () => {
  it("proves a generator, whatever its count", () => {
    const report = checked("f(x: int)<iterates> := { exists i { i = (0 | 1 | 2); x + i } }");
    expect(report.verdict).toBe("proved");
    expect(report.findings).toEqual([]);
    expect(checked("f(x: int)<iterates> := { x > 0; fail }").verdict).toBe("proved");
  });

  it("still finds a run stuck inside it", () => {
    const report = checked("f(x: any)<iterates> := (x | x + 1)");
    expect(report.verdict).toBe("stuck");
    expect(report.findings.map((finding) => [finding.message, finding.witness])).toEqual([
      ["declared <iterates>, but this function may get stuck: + only accepts integers.", "()"],
    ]);
    expect(ending("f(x: any)<iterates> := (x | x + 1); all{ f[()] }")).toBe("stuck");
  });

  it("is stuck on f(x) where it gives several results, as check<succeeds> is", () => {
    const source = "g(n: int)<iterates> := (n | n + 1); f(x: int)<succeeds> := g(x)";
    const [g, f] = reportsNamed(`${source}; 0`, "g", "f");
    expect(g?.verdict).toBe("proved");
    // A call to an <iterates> function is run, not taken by its declaration.
    expect(f?.relies).toEqual([]);
    expect(f?.verdict).toBe("stuck");
    expect(f?.findings.map((finding) => [finding.problem.kind, finding.witness])).toEqual([
      ["stuck", "0"],
    ]);
    expect(ending(`${source}; f[0]`)).toBe("stuck");
    // g[x] is the plain call: f's count is g's.
    const plain = checked("g(n: int)<iterates> := (n | n + 1); f(x: int)<iterates> := g[x]");
    expect(plain.verdict).toBe("proved");
  });

  it("runs check<iterates>{e} as e's block: nothing is collected, as the reference's mkCrl", () => {
    const run = (source: string) => {
      const result = new Machine(parse(source)).run(2_000);
      return [result.status, ...result.answers.map((answer) => answer.text)];
    };
    expect(run("check<iterates>{ 1 | 2 | 3 }")).toEqual(["complete", "1", "2", "3"]);
    expect(run("all{ check<iterates>{ fail } }")).toEqual(["complete", "()"]);
    expect(run("x := check<iterates>{ 1 | 2 }; (x, check<iterates>{ 10 })")).toEqual([
      "complete",
      "(1, 10)",
      "(2, 10)",
    ]);
    // one commits to the first result before the later alternative errors.
    expect(run("one { check<iterates>{ 1 | check<succeeds>{ fail } } }")).toEqual(
      run("one { 1 | check<succeeds>{ fail } }"),
    );
    expect(run("one { check<iterates>{ 1 | check<succeeds>{ fail } } }")).toEqual([
      "complete",
      "1",
    ]);
    // It binds what is outside it, as e does.
    expect(run("exists x { check<iterates>{ x = 1 }; x }")).toEqual(["complete", "1"]);
    // An endless generator under one still stops at its first result.
    const from = "from(n: int)<iterates> := (n | from[n + 1]);";
    expect(run(`${from} one { check<iterates>{ from[1] } }`)).toEqual(["complete", "1"]);
    // Its names are its own block's.
    expect(() => new Machine(parse("check<iterates>{ y := 1; y }; y"))).toThrow(
      "Unbound variable: y",
    );
    // Writes go on as e's do.
    expect(run("var c := 0; check<iterates>{ (set c = 1; c) | (set c = c + 1; c) }")).toEqual([
      "complete",
      "1",
      "2",
    ]);
  });

  it("still collects in an <iterates> function's own verification, so no world is lost", () => {
    // The world runs every alternative: the second one's broken check is found…
    const broken = checked("f(x: int)<iterates> := (x | check<succeeds>{ fail })");
    expect(broken.verdict).toBe("stuck");
    expect(broken.findings.map((finding) => finding.problem.kind)).toEqual(["stuck"]);
    expect(ending("f(x: int)<iterates> := (x | check<succeeds>{ fail }); all{ f[0] }")).toBe(
      "stuck",
    );
    // …and a stuck one, whatever comes before it.
    const stuck = checked("f(x: any)<iterates> := (1 | x + 1)");
    expect(stuck.verdict).toBe("stuck");
  });
});

describe("verify, machine mode: Skolemise of the ascriptions a verification reaches", () => {
  const ASCRIBED = FORGETS;

  it("takes a callee's range ascription for an unknown, after the statements before it", () => {
    const source =
      "g(x: int) := (z := x + 1; z > 0; :int = z); f(y: int)<succeeds> := { g(y) > y; 1 }";
    const report = checked(source, [BY_DECLARATION, BY_DECLARATION]);
    expect(report.verdict).toBe("violated");
    // The statements run, z > 0 among them; z itself is forgotten.
    expect(report.worlds.map((world) => [world.dropped, world.assumptions])).toEqual([
      [null, ["y is an integer", "0 < y + 1", "g[y] is an integer", "y < g[y]"]],
      [null, ["y is an integer", "0 < y + 1", "g[y] is an integer", "g[y] <= y"]],
      ["discharged", ["y is an integer", "0 < y + 1", "g[y] is not an integer"]],
      [null, ["y is an integer", "y + 1 <= 0"]],
      [null, ["y is not an integer"]],
    ]);
    expect(report.relies).toHaveLength(1);
  });

  it("forks a <decides> function's ascription, and fails a <fails> one's", () => {
    const decides =
      "g(n: int)<decides> := if (n > 0) then { :int = (n > 3; n) } else { :int = 1 }; f(x: int)<succeeds> := { g[x]; x }";
    const report = checked(decides, Array<string>(4).fill(BY_DECLARATION));
    expect(report.verdict).toBe("violated");
    expect(report.findings.map((finding) => finding.assumptions)).toEqual([
      ["x is an integer", "0 < x", "g[x] fails"],
    ]);
    // f's worlds take the <fails> one's call as failing, but g breaks its
    // declaration (g[0] gives 0): nothing is proved through it.
    const fails = "g(n: int)<fails> := (n > -5; :int = n); f(x: int)<decides> := { g[x]; x }";
    const [f] = reportsNamed(`${fails}; 0`, "f");
    expect([f?.verdict, f?.inconclusive]).toEqual([
      "inconclusive",
      [{ kind: "unverified-callee" }],
    ]);
    // A <fails> one that keeps its effect: its ascription gives no result, and f is proved.
    const kept =
      "g(n: int)<fails> := (n > -5; :int = (n < -5; n)); f(x: int)<fails> := { g[x]; x }";
    expect(reportsNamed(`${kept}; 0`, "g", "f").map((report) => report?.verdict)).toEqual([
      "proved",
      "proved",
    ]);
  });

  it("runs an <iterates> function's ascription, whose results one unknown cannot stand for", () => {
    const source = "g(n: any)<iterates> := (n = 1; :int = (n | n + 1)); f(x: int)<decides> := g[x]";
    expect(checked(source).verdict).toBe("violated");
  });

  it("runs the ascription of a call holding an unknown, which its value may bind", () => {
    const source =
      "g(n: any)<decides> := (:int = (n = (1 | 2); n)); f(x: int)<decides> := { u := _; g[u] }";
    expect(checked(source).verdict).toBe("violated");
  });

  it("runs the ascription of a function made inside the verification, then forgets its value", () => {
    // Departure (d), approved: nothing verifies mk's result, so its
    // ascription runs as written (exact), and its value is then forgotten.
    const source =
      "mk(m: int) := ((n: int) => (:int = n - m)); f(y: int)<succeeds> := { mk(1)(y) < y; 1 }";
    expect(checked(source, [FORGETS, FORGETS]).verdict).toBe("violated");
    // Run first: a value the type rejects fails the call, as in a run.
    const rejected =
      "mk(m: int) := ((n: int) => (:int = (n, m))); f(y: int)<succeeds> := { mk(1)(y); 1 }";
    expect(checked(rejected).verdict).not.toBe("proved");
  });

  it("checks the function's own range ascription, and forgets its own statement's value", () => {
    expect(checked("f(x: int)<succeeds> := (:int = (x < x - 1))").verdict).toBe("violated");
    const statement = checked("f(x: int)<succeeds> := { z: int := x - 1; z < x }", [
      ASCRIBED,
      ASCRIBED,
    ]);
    expect(statement.verdict).toBe("violated");
    expect(statement.findings[0]?.assumptions).toEqual([
      "x is an integer",
      ":int is an integer",
      "x <= :int",
    ]);
    // A callee's statement runs as written (TOfTypeXD).
    expect(
      checked("g(x: int) := { z: int := x - 1; z }; f(y: int)<succeeds> := { g(y) < y; 1 }")
        .verdict,
    ).toBe("proved");
  });

  it("does not forget a value that holds an unknown", () => {
    // z = (1 | 2) binds the unknown on each alternative: two results.
    const source = "f(x: int)<decides> := { z: any := _; z = (1 | 2) }";
    expect(checked(source).verdict).toBe("violated");
  });

  it("splits an ascription that is one alternative of several (F1)", () => {
    // g's count is the sum over its alternatives: one ascription's count is
    // only at most one, so it splits as <decides>.
    const choice =
      "g(x: int) := (:int = (x > 0; x)) | (:int = (x <= 0; 0)); f(y: int)<succeeds> := (t := all{g[y]}; t[1])";
    expect(reportsNamed(`${choice}; 0`, "g", "f").map((report) => report?.verdict)).toEqual([
      "proved",
      "violated",
    ]);
    const earlier =
      "g(x: int) := (a := (1 | 2); 1 = 1; :int = (a = 1; x)); f(y: int)<succeeds> := (t := all{g[y]}; t[1])";
    expect(reportsNamed(`${earlier}; 0`, "f")[0]?.verdict).toBe("violated");
  });

  it("runs an ascription whose value binds an unknown of the callee's (F2)", () => {
    const source =
      "g(x: int) := (w: any; (:int = (w = 5; x), w)); f(y: int)<succeeds> := (g(y)[1] = 7)";
    expect(reportsNamed(`${source}; 0`, "f")[0]?.verdict).toBe("violated");
  });

  it("holds later choices back until the ascription's step has read its names (R2-1)", () => {
    // a > 0 holds the step back; the choice after it would bind a on one
    // alternative only, where a run's dropped value saw it unknown.
    const source =
      "g(x: int) := (a: any; a > 0; (r: int := (a = 1; x)) where a = (1 | 2)); f(y: int)<succeeds> := (t := all{g[y]}; t[1])";
    expect(reportsNamed(`${source}; 0`, "f")[0]?.verdict).toBe("inconclusive");
  });

  it("runs an ascription whose type is unknown when its step fires (R3-1)", () => {
    const source =
      "g(x: int) := (a: any; t: any; (r: t := (a = 1; x)) where (a = (1 | 2); t = int)); f(y: int)<succeeds> := (k := all{g[y]}; k[1])";
    expect(reportsNamed(`${source}; 0`, "f")[0]?.verdict).toBe("violated");
  });

  it("holds no choice back once nothing the step drops is unknown (I1)", () => {
    const source =
      "g(x: int) := (a: any; a > 0; (r: int := x) where a = (1 | 0)); f(y: int)<succeeds> := g(y)";
    // a > 0 waits for the where, in g's world and in f's: neither is
    // clean, so neither is proved, though the step holds nothing back.
    const report = checked(source, [BY_DECLARATION]);
    expect(report.verdict).toBe("inconclusive");
    expect(report.worlds.map((world) => world.unclean)).toEqual([["waited"], ["waited"], []]);
  });

  it("runs a statement before an ascription, which is no range (D2)", () => {
    const source =
      "g(x: int)<decides> := (a := (x > 0; x); :int = a); f(y: int)<fails> := (y < 0; g[y])";
    expect(reportsNamed(`${source}; 0`, "f")[0]?.verdict).toBe("proved");
  });

  it("runs the function's own `:t`, as a run does", () => {
    // The authors skolemise it and accept g; a run of g is stuck.
    expect(checked("f(x: int)<succeeds> := :int").verdict).toBe("stuck");
  });

  it("inlines an unfolded recursive call and ends at its range ascription", () => {
    const source = "f(n: int)<succeeds>: int := if (n < 1) then { 0 } else { n + f(n - 1) }";
    const program = parse(`${source}; 0`);
    const report = verify(program, {
      limits: { ...DEFAULT_VERIFY_LIMITS, unfoldRecursion: true },
    }).functions[0];
    expect(report?.verdict).toBe("proved");
  });
});

describe("verify, machine mode: a closure too deep to verify", () => {
  it("says nothing of a function whose closure the run made where searches nest too deep", () => {
    // The closure with n = 198 is made 198 searches deep and never verified;
    // the run calls it and it fails under <succeeds>. The closure with n = 0
    // alone would prove the inner function.
    const program = parse(
      [
        "mk(n: int)<succeeds> := ((y: int)<succeeds> => { n < 198; 1 });",
        "a := mk[0];",
        "rec(n: int)<iterates> := one{ (n >= 198; g := mk[n]; (g[0] | 77)) | rec[n + 1] };",
        "res := all{rec[0]}",
      ].join("\n"),
    );
    const inner = verify(program).functions[1];
    expect(inner?.verdict).toBe("inconclusive");
    expect(inner?.inconclusive.map((reason) => reason.kind)).toContain("never-verified");
  });
});
