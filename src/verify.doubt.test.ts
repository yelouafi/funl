import { describe, expect, it } from "vite-plus/test";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { doubtRepros, oracleRepros } from "./testing/approximations.corpus.ts";
import { grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";
import { verify } from "./verify.ts";

/*
 * Rule D (docs/verify.md, "Verify's own approximations are never
 * evidence"): a step that changes something while one of verify's own
 * approximations is reached and unresolved, in its branch or one around
 * it, makes its world say nothing. Each program is a reviewer's repro,
 * held to verify's verdict, to both oracles, and to the Machine's runs on
 * the named arguments; most were proved before rule D, though a run is
 * stuck.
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

function findings(report: ReturnType<typeof verified>) {
  return report.findings.map((finding) => [finding.problem.kind, finding.witness]);
}

/** How f ends on an argument, as the program runs it. */
function run(source: string, argument: string) {
  const result = new Machine(parse(`${source}; f[${argument}]`)).run(50_000);
  return [result.status, result.answers.map((answer) => answer.text)];
}

/** The program's repro of oracleRepros that starts so. */
function oracleRepro(start: string): string {
  const found = oracleRepros.find((source) => source.startsWith(start));
  if (found === undefined) throw new Error(`No oracle repro starts with ${start}`);
  return found;
}

describe("rule D: a step taken while an approximation is in doubt", () => {
  it("says nothing past a fork in a Skolemise chain beside an unresolved search (gap 1)", () => {
    const { skolemiseFork, skolemiseForkGuarded, skolemiseForkViolated } = doubtRepros;
    expect(reasons(verified(skolemiseFork))).toEqual(["unresolved"]);
    expect(run(skolemiseFork, "0")).toEqual(["stuck", []]);
    expect(reasons(verified(skolemiseForkGuarded))).toEqual(["unresolved"]);
    expect(run(skolemiseForkGuarded, "(7, 0, 0, 0)")).toEqual(["stuck", []]);
    // The guard's finding stands; the other world says nothing.
    const violated = verified(skolemiseForkViolated);
    expect([violated.verdict, reasons(violated), findings(violated)]).toEqual([
      "violated",
      ["unresolved"],
      [["fails", "-1"]],
    ]);
    expect(run(skolemiseForkViolated, "-1")).toEqual(["complete", []]);
    expect(run(skolemiseForkViolated, "0")).toEqual(["stuck", []]);
  });

  it("says nothing of a child search's steps while the for around it waits (gap 10)", () => {
    const report = verified(doubtRepros.childFork);
    expect([report.verdict, reasons(report)]).toEqual(["inconclusive", ["unresolved"]]);
    expect(run(doubtRepros.childFork, "()")).toEqual(["stuck", []]);
    expect(run(doubtRepros.childFork, "(1,)")).toEqual(["complete", ["7"]]);
  });

  it("says nothing of a binding in an if's, a one's or a for's condition meanwhile", () => {
    for (const [source, onOne] of [
      [doubtRepros.childIf, "7"],
      [doubtRepros.childIfAtOnce, "7"],
      [doubtRepros.childOne, "7"],
      [doubtRepros.childFor, "(8,)"],
    ] as const) {
      expect(reasons(verified(source))).toEqual(["unresolved"]);
      // On () a run aliases w to the rigid outer first, and waits.
      expect(run(source, "()")).toEqual(["stuck", []]);
      expect(run(source, "(1,)")).toEqual(["complete", [onOne]]);
    }
  });

  it("says nothing of a failure past a binding a run makes later (rigid aliases)", () => {
    for (const [source, onOne] of [
      [doubtRepros.rigidAlias, []],
      [doubtRepros.rigidAliasFirstSuccess, ["7"]],
    ] as const) {
      expect(reasons(verified(source))).toEqual(["unresolved"]);
      expect(run(source, "()")).toEqual(["stuck", []]);
      expect(run(source, "(1,)")).toEqual(["complete", onOne]);
    }
  });

  it("hands a for the doubt of the condition's success it delivers", () => {
    // The body fails at once, and the for never asks for the next success.
    const report = verified(doubtRepros.delivery);
    expect([report.verdict, reasons(report)]).toEqual(["inconclusive", ["unresolved"]]);
    expect(run(doubtRepros.delivery, "()")).toEqual(["stuck", []]);
    expect(run(doubtRepros.delivery, "(1,)")).toEqual(["complete", []]);
  });

  it("says nothing past a child left stuck with a mark, which the parent fails past", () => {
    for (const source of [doubtRepros.markedChildFails, doubtRepros.markedChildSearchStart]) {
      expect(reasons(verified(source))).toEqual(["unresolved"]);
      expect(run(source, "()")).toEqual(["stuck", []]);
      expect(run(source, "(1,)")).toEqual(["complete", ["9"]]);
    }
    const round = doubtRepros.markedChildRoundFork;
    expect(reasons(verified(round))).toEqual(["unresolved"]);
    expect(run(round, "(), (0,)")).toEqual(["stuck", []]);
    expect(run(round, "(1,), (0,)")).toEqual(["complete", ["9"]]);
  });

  it("hands a for the marks of the alternatives that failed before its success", () => {
    const source = doubtRepros.skippedAlternative;
    expect(reasons(verified(source))).toEqual(["unresolved"]);
    expect(run(source, "()")).toEqual(["stuck", []]);
    expect(run(source, "(1,)")).toEqual(["complete", []]);
  });

  it("finds a stuck call where closures become equal in stages", () => {
    const report = verified(doubtRepros.stagedEquality);
    expect([report.verdict, findings(report)]).toEqual(["stuck", [["stuck", "()"]]]);
    expect(run(doubtRepros.stagedEquality, "()")).toEqual(["stuck", []]);
    expect(run(doubtRepros.stagedEquality, "(0,)")).toEqual(["stuck", []]);
  });

  it("keeps the opaque step's effect order: it waits behind a call that may use references", () => {
    const report = verified(doubtRepros.opaqueEffect);
    expect([report.verdict, reasons(report)]).toEqual(["inconclusive", ["unresolved"]]);
    expect(run(doubtRepros.opaqueEffect, "0")).toEqual(["stuck", []]);
  });
});

describe("a verification runs once its branch can step no more", () => {
  it("reads what the program bound before (review 3's t := 1)", () => {
    // Run with t open, t = 1 would wait, and w = 1; w = 2 fail the condition;
    // run after t := 1, the for aliases w to outer and the call is stuck.
    const report = verified(doubtRepros.capture);
    expect([report.verdict, findings(report)]).toEqual(["stuck", [["stuck", "0"]]]);
    expect(run(doubtRepros.capture, "0")).toEqual(["stuck", []]);
  });

  it("says nothing of a function that reads a capture its branch never binds", () => {
    // f and t leave the one{…} together; the program binds t later, through
    // its answer. The verification ran when the one's branch ended, t unbound.
    const source =
      "p:=one{ t:any; f(x:int)<succeeds> := { outer:any; if({w:any; for(t=1){w=outer}; w=1; w=2})then{8}else{7} }; (f,t) }; g:=p[0]; p[1]=1; g[0]";
    const [f] = verify(parse(source)).functions;
    expect([f?.verdict, f?.inconclusive]).toEqual(["inconclusive", [{ kind: "open-capture" }]]);
    expect(new Machine(parse(source)).run().status).toBe("stuck");
  });

  it("reads an index, and closures' captures, as the program left them", () => {
    for (const source of [doubtRepros.openIndex, doubtRepros.openClosures]) {
      const report = verified(source);
      expect([report.verdict, findings(report)]).toEqual(["stuck", [["stuck", "0"]]]);
      expect(run(source, "0")).toEqual(["stuck", []]);
    }
  });

  it("takes no notice of an unbound cell it never reads", () => {
    expect(verified(doubtRepros.unreadCell).verdict).toBe("proved");
    expect(run(doubtRepros.unreadCell, "0")).toEqual(["complete", []]);
  });

  it("verifies mutual recursion, whose functions are bound by then", () => {
    const source =
      "nat(n: int)<decides> := { n >= 0; n }; even(n: nat)<succeeds>: int := if (n = 0) then { 1 } else { odd(n - 1) }; odd(n: nat)<succeeds>: int := if (n = 0) then { 0 } else { even(n - 1) }; f(x: nat)<succeeds> := even(x); 0";
    expect(verify(parse(source)).functions.map((report) => report.verdict)).toEqual([
      "proved",
      "proved",
      "proved",
      "proved",
    ]);
  });
});

describe("the effect gate past a for checked per item kind that ended stuck", () => {
  it("lets later work go where no round's leftover may use references (gap 7)", () => {
    const source = oracleRepro(
      "m(n: any) := alloc(n); f(x: tuple)<fails> := { for (c: x) { () + 1 }",
    );
    const report = verified(source);
    expect([report.verdict, findings(report)]).toEqual(["stuck", [["stuck", "(0,)"]]]);
    expect(run(source, "(0,)")).toEqual(["stuck", []]);
    expect(run(source, "()")).toEqual(["complete", []]);
    // With a var in f rather than alloc in the program.
    const variable = oracleRepro("f(x: tuple)<succeeds> := { r0 := for (c: x) { () + 1 }");
    const read = verified(variable);
    expect([read.verdict, findings(read)]).toEqual([
      "violated",
      [
        ["fails", "(0,)"],
        ["stuck", "(1,)"],
        ["stuck", "(1, ())"],
      ],
    ]);
    expect(run(variable, "(0,)")).toEqual(["complete", []]);
    expect(run(variable, "(1,)")).toEqual(["stuck", []]);
  });

  it("says nothing where a round's filter may be what is stuck", () => {
    // On (0,) the filter is stuck with the generator open, on (1,) only the
    // body: the same world, and the runs disagree on what the for holds.
    for (const [source, onZero, onOne] of [
      [doubtRepros.endedForThenFor, ["complete", []], ["stuck", []]],
      [doubtRepros.endedForThenIf, ["stuck", []], ["complete", []]],
    ] as const) {
      expect(reasons(verified(source))).toEqual(["unresolved"]);
      expect(run(source, "(0,)")).toEqual(onZero);
      expect(run(source, "(1,)")).toEqual(onOne);
    }
  });

  it("lets later work go where every round's filter is done", () => {
    expect(verified(doubtRepros.doneFilter).verdict).toBe("proved");
    for (const argument of ["()", "(0,)", "(1,)"]) {
      expect(run(doubtRepros.doneFilter, argument)).toEqual(["complete", []]);
    }
  });

  it("says nothing of a for whose continuation holds the effect order", () => {
    const report = verified(doubtRepros.forNextHolder);
    expect([report.verdict, reasons(report)]).toEqual(["inconclusive", ["for-waits"]]);
    expect(run(doubtRepros.forNextHolder, "(1,)")).toEqual(["stuck", []]);
    expect(run(doubtRepros.forNextHolder, "()")).toEqual(["complete", []]);
  });
});

describe("what rule D costs, recorded", () => {
  it("says nothing where the items' order decides (review 2, §3)", () => {
    const report = verified(doubtRepros.itemOrder);
    expect([report.verdict, reasons(report)]).toEqual(["inconclusive", ["for-waits"]]);
    expect(run(doubtRepros.itemOrder, "(0, 1)")).toEqual(["complete", []]);
    expect(run(doubtRepros.itemOrder, "(1, 0)")).toEqual(["stuck", []]);
  });

  it("gives up the stuck witness () of review 2, §4", () => {
    // Before rule D: stuck, with witness (). The binding y = 1 is a step
    // taken while the first for waits.
    const report = verified(doubtRepros.lostWitness);
    expect([report.verdict, reasons(report)]).toEqual(["inconclusive", ["unresolved"]]);
    expect(run(doubtRepros.lostWitness, "()")).toEqual(["stuck", []]);
    expect(run(doubtRepros.lostWitness, "(1,)")).toEqual(["stuck", []]);
  });
});
