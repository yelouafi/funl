import { describe, expect, it } from "vite-plus/test";
import { snippets } from "./learn/snippets.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import {
  doubtRepros,
  knownGaps,
  oracleRepros,
  otherRepros,
  saysNothing,
} from "./testing/approximations.corpus.ts";
import { callWaits, topLevelDefinitions } from "./testing/clean.ts";
import { provedSweep } from "./testing/differential.oracle.ts";
import { generate, render } from "./testing/differential.programs.ts";
import { reliedOn } from "./testing/grid.oracle.ts";
import { catalog } from "./ui/catalog.ts";
import { VERDICT_LIMITS, VERDICT_RUN_STEPS } from "./verdicts.ts";
import { GRID_ARGUMENTS } from "./verify.examples.ts";
import { verify } from "./verify.ts";
import type { FunctionReport } from "./verify.ts";

/*
 * Clean worlds (docs/verify.md, "Clean worlds"): only a world in which
 * nothing waited, whose closure's captures were known as its verification
 * started and whose counted results are known values, counts towards
 * "proved"; a function is proved only through callees proved the same way;
 * and a finding that only worlds that are not clean show stands only with a
 * run that shows it. The programs here are the false proofs that led to the
 * rule, each with what the Machine does on it.
 */

/** The report of a function defined at top level, or else of the function term at this place in source order. */
function reportOf(source: string, name: string | number): FunctionReport {
  const program = parse(`${source}; 0`);
  const reports = verify(program);
  const lambda = [...topLevelDefinitions(program)].find(([, found]) => found === name)?.[0];
  const report =
    typeof name === "number"
      ? reports.functions[name]
      : lambda === undefined
        ? undefined
        : reports.of(lambda);
  if (report === undefined) throw new Error(`no report of ${name}`);
  return report;
}

function kinds(report: FunctionReport): string[] {
  return report.inconclusive.map((reason) => reason.kind);
}

/** How `all{ call }` at the end of the definitions ends, with its answers. */
function ran(source: string, call: string): string {
  const result = new Machine(parse(`${source}; all{${call}}`)).run(20_000);
  return [result.status, ...result.answers.map((answer) => answer.text)].join(" ");
}

describe("clean worlds: a wait before an ascription's type is bound", () => {
  // `q: p := x` waits for the body's own p, bound after it. The world went
  // on once p = 7 came and was discharged; a call is stuck on `7[0]`.
  it.each([
    ["named type", "p(n: int) := (n > 0; n); f(x: int)<succeeds> := { q: p := x; p := 7; 1 }", "f"],
    [
      "function made by a factory (closure identity)",
      "p(n: int) := (n > 0; n); mk(u: int) := ((x: int)<succeeds> => { q: p := x; p := u; 1 }); f := mk[7]",
      2,
    ],
  ] as const)("is not proved: %s", (_, source, name) => {
    const report = reportOf(source, name);
    expect(report.verdict).toBe("inconclusive");
    expect(kinds(report)).toEqual(["waited"]);
    expect(report.worlds.some((world) => world.dropped === "discharged")).toBe(true);
    expect(ran(source, "f[0]")).toBe("stuck");
  });
});

describe("clean worlds: a range stuck for good on a skolem is not unsat", () => {
  // `r + ()` waits on a skolem that may be a tuple, and the range is taken
  // as stuck for good, so the world is discharged. A tuple goes on: the
  // call returns 1, against <fails>.
  const t = "t(r: any) := { r + (); r }; ";
  it.each([
    ["ascription", `${t}f(x: int)<fails> := { z: t := (0,); 1 }`],
    ["ascription of a tuple of the argument", `${t}f(x: int)<fails> := { z: t := (x,); 1 }`],
    [
      "declared range of a proved callee",
      "rt(s: any) := { s + (); s }; t(r: int)<succeeds>: rt := (r,); f(x: int)<fails> := { z := t[x]; 1 }",
    ],
    [
      "type by another name (closure identity)",
      `${t}tt := t; f(x: int)<fails> := { z: tt := (0,); 1 }`,
    ],
    [
      "type made by a factory (closure identity)",
      "mk(u: int) := ((r: any) => { r + (); r }); t := mk[0]; f(x: int)<fails> := { z: t := (0,); 1 }",
    ],
  ])("is not proved: %s", (_, source) => {
    const report = reportOf(source, "f");
    expect(report.verdict).toBe("inconclusive");
    expect(kinds(report)).toEqual(["waited"]);
    // Every world that would make it "proved" was discharged after a wait.
    expect(
      report.worlds.filter((world) => world.dropped === "discharged").map((world) => world.unclean),
    ).toEqual([["waited"], ["waited"]]);
    expect(ran(source, "f[0]")).toBe("complete (1,)");
  });

  it("is still a finding where a run shows it: a parameter type", () => {
    // The match runs t where the call is: on 0 it is stuck, as f[0] shows.
    const report = reportOf(`${t}f(x: t)<fails> := 1`, "f");
    expect(report.verdict).toBe("stuck");
    expect(report.findings.map((finding) => finding.witness)).toEqual(["0"]);
    expect(ran(`${t}f(x: t)<fails> := 1`, "f[0]")).toBe("stuck");
  });

  it("proves a callee whose own range does not wait", () => {
    const source =
      "rt(s: any) := { s + (); s }; t(r: int)<succeeds>: rt := (r,); f(x: int)<fails> := { z := t[x]; 1 }";
    expect(reportOf(source, "t").verdict).toBe("proved");
  });
});

describe("clean worlds: findings of worlds that are not clean", () => {
  it("reports stuck only with a run that is stuck", () => {
    // The world of a tuple waits on `x + (1,)`; a run goes on, and f[()] gives 1.
    const source = "f(x: tuple)<succeeds> := one{ (x + (1,); 1) | 2 }";
    const report = reportOf(source, "f");
    expect(report.verdict).toBe("inconclusive");
    expect(report.findings).toEqual([]);
    expect(report.inconclusive).toEqual([
      {
        kind: "unconfirmed",
        problem: { kind: "stuck", detail: expect.any(String) },
        unclean: ["waited"],
      },
    ]);
    expect(ran(source, "f[()]")).toBe("complete (1,)");
  });

  it("keeps a violation of a world that waited where a run shows it", () => {
    // y > x waits for y, which comes: on x = 0 the call fails.
    const source = "f(x: int)<succeeds> := { y: int; q := (y > x; 1); y = 0; q }";
    const report = reportOf(source, "f");
    expect(report.verdict).toBe("violated");
    expect(report.findings.map((finding) => [finding.problem.kind, finding.witness])).toEqual([
      ["fails", "0"],
    ]);
    expect(ran(source, "f[0]")).toBe("complete ()");
  });

  it("drops a violation of a world that waited where no run shows it", () => {
    // The world of x * x < 0 waited for y, and no argument takes it.
    const source =
      "f(x: int)<succeeds> := { y: int; q := if (y < 0) then { fail } else { 1 }; y = x * x; q }";
    const report = reportOf(source, "f");
    expect(report.verdict).toBe("inconclusive");
    expect(report.findings).toEqual([]);
    expect(report.inconclusive).toContainEqual({
      kind: "unconfirmed",
      problem: { kind: "fails", always: false },
      unclean: ["waited"],
    });
  });

  it("keeps a violation of a clean world with no example, as a may", () => {
    const source = "f(x: int)<succeeds> := { y := x * x; if (y < 0) then { fail } else { 1 } }";
    const report = reportOf(source, "f");
    expect(report.verdict).toBe("violated");
    expect(report.findings.map((finding) => [finding.witness, finding.unconfirmed])).toEqual([
      [null, true],
    ]);
  });
});

describe("clean worlds: captures, results and callees", () => {
  it("proves nothing of a closure whose captures are unknown when it is made", () => {
    // A forward reference: c is bound after f is made.
    expect(kinds(reportOf("f(x: int)<succeeds> := x + c; c := 1", "f"))).toContain("open-capture");
    // Mutual recursion: odd is not yet bound when even is made, and odd
    // relies on even.
    const mutual =
      "even(n: int)<decides>: int := if (n = 0) then { 0 } else { odd[n - 1] }; odd(n: int)<decides>: int := if (n = 0) then { fail } else { even[n - 1] }";
    expect(kinds(reportOf(mutual, "even"))).toContain("open-capture");
    expect(kinds(reportOf(mutual, "odd"))).toEqual(["unverified-callee"]);
  });

  it("proves nothing of a function whose result holds an unknown", () => {
    expect(kinds(reportOf("f(x: int)<succeeds> := exists y { y }", "f"))).toEqual(["open-results"]);
  });

  it("proves a caller only through callees that are proved", () => {
    const broken = "g(x: int)<succeeds>: int := (x > 0; x); f(y: int)<succeeds> := g[y] + 1";
    expect(reportOf(broken, "g").verdict).toBe("violated");
    expect(kinds(reportOf(broken, "f"))).toEqual(["unverified-callee"]);
    // f[0] fails, against <succeeds>.
    expect(ran(broken, "f[0]")).toBe("complete ()");
    const kept = "g(x: int)<succeeds>: int := x + 1; f(y: int)<succeeds> := g[y] + 1";
    expect(reportOf(kept, "f").verdict).toBe("proved");
  });
});

describe("a closure made but never verified", () => {
  // Binding g wakes the waiting g[0], which runs before the closure's
  // queued verify task and fails the branch, and the task with it: the
  // closure of n = 2 is never verified, and it is the one called.
  const mk = (inner: string) => `mk(n: int)<succeeds> := (${inner}); a := mk[1]`;
  const succeeds = mk("(y: int)<succeeds> => { n < 2; 1 }");
  const fails = mk("(y: int)<fails> => { n > 1; 99 }");
  it.each([
    [
      succeeds,
      "b := if (exists g { q := g[0]; g = mk[2]; q }) then { 1 } else { 2 }; b",
      "complete 2",
    ],
    [succeeds, "all{ exists g { q := g[0]; g = mk[2]; q } }", "complete ()"],
    [fails, "b := all{ exists g, q { q = g[0]; q = 98; g = mk[2]; q } | 5 }; b", "complete (5,)"],
  ])("is not proved: %s; %s", (definitions, rest, ending) => {
    const source = `${definitions}; ${rest}`;
    const run = new Machine(parse(source)).run(20_000);
    expect([run.status, ...run.answers.map((answer) => answer.text)].join(" ")).toBe(ending);
    const inner = verify(parse(source)).functions[1];
    expect(inner?.verdict).toBe("inconclusive");
    expect(inner?.inconclusive).toEqual([{ kind: "never-verified" }]);
  });

  it("says so of a single closure too, not that none was made", () => {
    const source =
      "b := if (exists g { q := g[0]; g = ((y: int)<succeeds> => { fail }); q }) then { 1 } else { 2 }; b";
    expect(new Machine(parse(source)).run(20_000).answers.map((answer) => answer.text)).toEqual([
      "2",
    ]);
    expect(verify(parse(source)).functions[0]?.inconclusive).toEqual([{ kind: "never-verified" }]);
  });
});

describe("clean worlds over the guide and the debugger's examples", () => {
  const guide = { limits: VERDICT_LIMITS, steps: VERDICT_RUN_STEPS };
  /** The proved functions, each checked to rest on clean worlds by the machine's own records. */
  const proved = (sources: readonly { source: string; unfold?: boolean }[]): number => {
    let count = 0;
    for (const { source, unfold } of sources) {
      const limits = { ...guide.limits, unfoldRecursion: unfold === true };
      for (const report of verify(parse(source), { ...guide, limits }).functions) {
        if (report.verdict !== "proved") continue;
        count++;
        for (const world of report.worlds) {
          const recorded = world.world?.cleanness;
          // A discharge with no wait stands for no argument, whatever else.
          if (world.dropped === "discharged" && recorded?.waited === false) continue;
          expect([recorded?.waited, recorded?.openCapture, world.check?.open ?? false]).toEqual([
            false,
            false,
            false,
          ]);
        }
      }
    }
    return count;
  };

  it("proves only on clean worlds", () => {
    const fromGuide = Object.values(snippets).map((snippet) => ({
      source: snippet.source,
      unfold: snippet.unfoldRecursion === true,
    }));
    expect(proved(fromGuide)).toBe(70);
    expect(proved(catalog.map((example) => ({ source: example.source })))).toBe(26);
  }, 60_000);
});

/**
 * The survey's section 0 programs, as written there (each calls f last);
 * doubtRepros.capture and .opaqueEffect are the same without that call.
 */
const survey = [
  "f(x: int)<succeeds> := { outer: any; if ({ w: any; for (t = 1) { w = outer }; w = 1; w = 2 }) then { 8 } else { 7 } }; t := 1; f[0]",
  "g(n: any)<fails>: int := if (1) then { fail } else { var z := 0; z }; f(x: int)<fails> := { h: any; h[0]; g[x] }; f[0]",
];

describe("clean worlds: the false proofs of docs/verify-survey.md", () => {
  it("proves neither", () => {
    for (const source of [doubtRepros.capture, doubtRepros.opaqueEffect]) {
      const program = parse(`${source}; 0`);
      const names = topLevelDefinitions(program);
      const f = [...names].find(([, name]) => name === "f")?.[0];
      expect(f === undefined ? undefined : verify(program).of(f)?.verdict).toBe("inconclusive");
    }
  });
});

// See docs/verify-forks.md. Keep the concrete observations outside the
// expected failures so that a change to the Machine fails the suite.
describe("clean worlds: a concrete fork can disappear before a range discharges the world", () => {
  const empty = "empty(r: any)<fails> := fail; ";
  const visible = empty + "f(x: int)<succeeds>: empty := { (f[x] | 1); x = 0; x = 1 }";
  const loop = empty + "loop(n: int)<succeeds>: empty := (loop[n] | fail); ";
  const hidden = loop + "f(x: int)<succeeds> := { loop[x]; fail }";
  const fallback = loop + "f(x: int)<fails> := one{ (loop[x]; fail) | 1 }";
  const stuck = loop + "f(x: int)<fails> := one{ (loop[x]; fail) | int(()) }";

  it.each([visible, hidden])("skips the fork and returns no answers in %s", (source) => {
    for (const argument of [-1, 0, 1]) {
      const result = new Machine(parse(`${source}; all{f[${argument}]}`)).run(2000);
      expect(result.status).toBe("complete");
      expect(result.answers.map((answer) => answer.text)).toEqual(["()"]);
      expect(result.events.some((event) => event.message.includes("Fork skipped"))).toBe(true);
    }
  });

  it("tries the next alternative after the first branch fails", () => {
    expect(ran(fallback, "f[1]")).toBe("complete (1,)");
    expect(ran(stuck, "f[1]")).toBe("stuck");
  });

  // An expected failure passes on any throw, so check here that f has a report.
  it.each([visible, hidden, fallback, stuck])("reports on f in %s", (source) => {
    expect(() => reportOf(source, "f")).not.toThrow();
  });

  it.fails.each([visible, hidden, fallback, stuck])("must not prove f in %s", (source) => {
    expect(reportOf(source, "f").verdict).not.toBe("proved");
  });
});

interface Counterexample {
  readonly source: string;
  readonly name: string;
  readonly argument: string | null;
  readonly claim: string;
  readonly machine: string;
}

/**
 * Every proved function of the programs that the sweep applies to (defined
 * at top level, relying only on proved declarations, no function-typed
 * argument): its stuck or wrong-count calls, and its calls that wait inside.
 */
function cleanSweep(sources: readonly string[]): {
  checked: number;
  counterexamples: Counterexample[];
  waits: Counterexample[];
} {
  const counterexamples: Counterexample[] = [];
  const waits: Counterexample[] = [];
  let checked = 0;
  for (const source of sources) {
    const program = parse(`${source}; 0`);
    const report = verify(program);
    const names = topLevelDefinitions(program);
    for (const function_ of report.functions) {
      const name = names.get(function_.lambda);
      if (name === undefined || function_.verdict !== "proved") continue;
      const relied = reliedOn(report, function_.lambda);
      if (relied === null || relied.typed) continue;
      checked++;
      const runner = { program, lambda: function_.lambda };
      for (const found of provedSweep(runner, function_).failures) {
        // "uncounted" is the oracle not reading a count, not a run that breaks one.
        if (found.kind !== "proved-violated") continue;
        counterexamples.push({ source, name, ...found });
      }
      for (const argument of GRID_ARGUMENTS) {
        if (callWaits(program, function_.lambda, argument) === "call") {
          waits.push({ source, name, argument, claim: "proved", machine: "the call waits" });
        }
      }
    }
  }
  return { checked, counterexamples, waits };
}

const corpus: readonly string[] = [
  ...survey,
  ...Object.values(doubtRepros),
  ...saysNothing.map((repro) => repro.source),
  ...otherRepros,
  ...knownGaps,
  ...oracleRepros,
];

describe("clean worlds against the Machine", () => {
  // The sweep takes minutes of machine time and slows the rest of the suite
  // past its clocks: run it with CLEAN_SWEEP=1.
  it.skipIf(process.env["CLEAN_SWEEP"] !== "1")(
    "finds no false proof, in the corpus and generated programs",
    () => {
      const generated = Array.from({ length: 150 }, (_, seed) => render(generate(seed)));
      const { checked, counterexamples, waits } = cleanSweep([...corpus, ...generated]);
      expect(checked).toBeGreaterThan(200);
      expect(counterexamples).toEqual([]);
      expect(waits).toEqual([]);
    },
    300_000,
  );
});
