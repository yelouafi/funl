/*
 * The differential oracle: generated programs (src/testing/differential.programs.ts),
 * and a corpus of hand-found ones, verified, and verify's claims held to the
 * Machine. Replay holds each world to runs on its witnesses, and the grid
 * holds a "proved" to a fixed set of arguments; neither runs programs nobody
 * wrote, nor many orders of a tuple's items. Here, per program:
 *
 * - A sweep, where the verdict is proved, violated or stuck and every
 *   declaration it relies on is proved: f is run on the grid's arguments,
 *   the program's boundaries, and every tuple of length 0 to 2 over a pool
 *   of items (the program's literals and their neighbours, a character, (),
 *   a string, the items of verify's witnesses), of length 3 over a smaller
 *   pool with every literal the program writes, and of length 4 where the
 *   program reads index 3 or more. Each call is observed as the program
 *   runs it: stuck, with each piece of work it waits on (its place, the
 *   fors it waits inside, its reason and message), or with results, and
 *   then the body's count in each alternative of the parameter's matches
 *   (counted under `check<iterates>`, so a wrong count in one alternative
 *   does not hold back the next).
 *   - "proved": every call that ends must keep the count and not be stuck,
 *     whatever the findings say.
 *   - Otherwise, where no world was inconclusive: a stuck call must wait as
 *     one world of a stuck finding does (every piece of its work, each at
 *     one of the call's), and a wrong count must be one a finding names.
 *   - A finding said of every call ("fails", "succeeds") must hold of each.
 *   - A finding with no example must have none among the arguments verify
 *     itself searches, within the budget its search gives one run; where
 *     only a larger budget shows it, that is a note, not a failure.
 * - Each finding must have an eligible world of verify's (finished, nothing
 *   of verify's own unresolved, no wait to bind what the matches made)
 *   that ends as it says, witness or not.
 * - Each finding's witness must end as the finding says, in the body (a
 *   rejection by the parameter's matches is no failure of the body); a
 *   stuck one must wait as one of the finding's worlds does, and a stuck
 *   finding must have such a world.
 * - Replay's mismatches, and its witness runs cut even with a larger budget.
 *
 * A run cut short (steps, the size of a step's text, nesting) is never
 * agreement: it is run again with a larger budget (src/testing/runs.ts),
 * and where it is still cut, it is a failure of its own for a "proved".
 *
 * Verify's claim is relative to its program. A second mode, "alloc-context",
 * adds an unused definition that mentions `alloc` to a proved function's
 * program, verifies that program again, and, where the function is proved
 * there too, runs its calls in it: a run's effect order depends on the
 * whole program, and so does verify's (docs/verify.md, "What proved
 * claims"). Every failure says which mode found it.
 *
 * Each failure keeps the program, the argument, verify's claim, the
 * Machine's result and a key, the disputed claim or blocker, which the
 * shrinker preserves. Used by the tests; it is not part of verify.
 */

import { mentionsReferences } from "../ast.ts";
import type { CheckEffect } from "../ast.ts";
import type { RunResult } from "../machine.ts";
import { parse } from "../parser.ts";
import type { SourceRange } from "../source.ts";
import { EXAMPLE_STEPS, checkedCallOf, farInteger, plainCallOf } from "../verify.examples.ts";
import { verify } from "../verify.ts";
import type { Finding, FunctionReport, Problem } from "../verify.ts";
import type { WorldOutcome } from "../verify.worlds.ts";
import { readerText } from "../world.ts";
import { argumentsFor, searchOrder } from "./differential.arguments.ts";
import { observe, observedText } from "./differential.observe.ts";
import type { BranchCall, Observed, Runnable, WaitRecord } from "./differential.observe.ts";
import { generate, render, simpler } from "./differential.programs.ts";
import type { Program } from "./differential.programs.ts";
import { definitionOf, replay } from "./replay.oracle.ts";
import { RERUN_STEPS, RERUN_TEXT_LIMIT, TEXT_LIMIT, runBounded } from "./runs.ts";

export type FailureKind =
  /** Proved, and a run is stuck or breaks the count. */
  | "proved-violated"
  /** Proved, and a run whose count per alternative the counting run cannot establish. */
  | "uncounted"
  /** Not proved, and a run is stuck or breaks the count in a way no finding accounts for. */
  | "unreported"
  /** A finding said of every call, and a run where it does not hold. */
  | "always"
  /** A finding no eligible world of verify's supports, witness or not. */
  | "unsupported-finding"
  /** A finding's witness does not end as the finding says, in the body. */
  | "witness-ending"
  /** A stuck finding's witness is stuck, but not as any world of it waits. */
  | "witness-site"
  /** A finding with no example, and one among the arguments verify searches, within its budget. */
  | "missed-example"
  /** A world's witness ran otherwise than the world says. */
  | "replay"
  /** A run cut short, even with a larger budget: unchecked. */
  | "cut"
  /** A generated program that does not parse. */
  | "unparsed"
  /** Verify, or an oracle, threw. */
  | "error";

/** Where the calls were run: in the verified program, or with `alloc` mentioned beside it. */
export type Mode = "program" | "alloc-context";

export interface Failure {
  readonly kind: FailureKind;
  readonly mode: Mode;
  readonly argument: string | null;
  /** The disputed claim or blocker: what a shrunk program must still dispute. */
  readonly key: string;
  /** What verify says. */
  readonly claim: string;
  /** What the Machine does. */
  readonly machine: string;
}

export interface Checked {
  readonly source: string;
  /** Null where the program does not parse, or verify threw. */
  readonly verdict: FunctionReport["verdict"] | null;
  readonly failures: readonly Failure[];
  /** Observations worth a look that are no failure: an example only past verify's search budget. */
  readonly notes: readonly string[];
  /** Arguments run in the sweep, and how many were cut even with the larger budget, in either mode. */
  readonly runs: number;
  readonly cut: number;
}

export interface CheckOptions {
  /**
   * Tuples of length 3 over the whole pool (and 4 over the smaller one);
   * otherwise length 3 over the smaller pool, and 4 over the literals.
   */
  readonly exhaustive?: boolean;
  /** Run only these arguments in the sweep (the shrinker's quick check, a known failure's own). */
  readonly only?: readonly string[];
}

/** Steps for one run, and for one on an argument far from zero (as the grid's). */
const STEPS = 20_000;
const FAR_STEPS = 1_000;
/** The budgets of verify's example search (src/verify.examples.ts): per run, far, and shared. */
const FAR_EXAMPLE_STEPS = 500;
const SEARCH_STEPS = 100_000;

/** Verify a program's `f` and hold its claims to the Machine. */
export function check(source: string, options: CheckOptions = {}): Checked {
  const none = (failures: readonly Failure[]): Checked => ({
    source,
    verdict: null,
    failures,
    notes: [],
    runs: 0,
    cut: 0,
  });
  try {
    parse(`${source}; 0`);
  } catch (error) {
    const message = error instanceof Error ? error.message : String(error);
    return none([failure("unparsed", null, "unparsed", "it parses", message)]);
  }
  try {
    return checkParsed(source, options);
  } catch (error) {
    const message = error instanceof Error ? error.message : String(error);
    return none([failure("error", null, message, "verify ran", message)]);
  }
}

function failure(
  kind: FailureKind,
  argument: string | null,
  key: string,
  claim: string,
  machine: string,
  mode: Mode = "program",
): Failure {
  return { kind, mode, argument, key, claim, machine };
}

function runnable(source: string): Runnable {
  const program = parse(`${source}; 0`);
  const lambda = definitionOf(program, "f");
  if (lambda === null) throw new Error("the program defines no f");
  return { program, lambda };
}

/** Observe f's calls in this program, each run once, again with a larger budget where cut. */
function observing(runner: Runnable): (argument: string) => Observed {
  const seen = new Map<string, Observed>();
  return (argument) => {
    const known = seen.get(argument);
    if (known !== undefined) return known;
    const far = farInteger.test(argument);
    let observed = observe(runner, argument, far ? FAR_STEPS : STEPS, TEXT_LIMIT);
    // A far argument a function counts down from finishes in no budget the
    // tests can afford: its rerun gets the ordinary budget only.
    if (observed.kind === "cut") {
      observed = observe(runner, argument, far ? STEPS : RERUN_STEPS, RERUN_TEXT_LIMIT);
    }
    seen.set(argument, observed);
    return observed;
  };
}

function checkParsed(source: string, options: CheckOptions): Checked {
  // main's replay has no list of cut witness runs (the branch's `cut`).
  const { report, mismatches } = replay(source, "f");
  const own = runnable(source);
  const effect = report.lambda.declared?.effect;
  if (effect === undefined) throw new Error("f has no declared effect");
  const observer = observing(own);
  const failures: Failure[] = mismatches.map((mismatch) =>
    failure("replay", argumentOf(mismatch), replayKey(mismatch), mismatch, mismatch),
  );
  for (const found of report.findings) {
    if (eligibleWorlds(report, found).length === 0) {
      failures.push(
        failure(
          "unsupported-finding",
          found.witness,
          found.message,
          found.message,
          "no eligible world of verify's has this ending",
        ),
      );
    }
    failures.push(...checkWitness(report, found, observer));
  }
  const notes: string[] = [];
  const sweeps =
    (report.verdict === "proved" || report.verdict === "violated" || report.verdict === "stuck") &&
    report.reliedOn.every((relied) => relied.verdict === "proved") &&
    !report.worlds.some((world) => world.callsType);
  if (!sweeps) {
    return { source, verdict: report.verdict, failures, notes, runs: 0, cut: 0 };
  }
  const witnesses = report.worlds.flatMap((world) => world.witness ?? []);
  const order = searchOrder(own);
  const searched = new Set(order);
  // A proved function, which every run must keep, is run on the whole
  // pool; another, whose runs are held to its findings, on a smaller one
  // in the fast run.
  const breadth =
    options.exhaustive === true ? "exhaustive" : report.verdict === "proved" ? "fast" : "narrow";
  const candidates = options.only ?? [
    ...new Set([...order, ...argumentsFor(own, witnesses, breadth)]),
  ];
  const proved = report.verdict === "proved";
  // A verdict with inconclusive worlds says nothing of the arguments they
  // stand for: a non-proved verdict's findings account for a run only
  // where every world spoke. "proved" claims every run, whatever else.
  const complete = report.inconclusive.length === 0;
  let cut = 0;
  let searchCost: ((argument: string) => number) | null = null;
  for (const argument of candidates) {
    const observed = observer(argument);
    if (observed.kind === "cut") {
      cut++;
      if (proved) failures.push(failure("cut", argument, "cut", "proved", "cut"));
      continue;
    }
    for (const branch of observed.kind === "ran" ? observed.branches : []) {
      const problems = problemsOf(branch, effect);
      if (proved && problems.length === 0 && uncounted(branch, effect)) {
        failures.push(
          failure("uncounted", argument, "uncounted", `proved <${effect}>`, observedText(observed)),
        );
      }
      for (const problem of problems) {
        const key = problemKey(problem, branch);
        if (proved) {
          failures.push(
            failure("proved-violated", argument, key, `proved <${effect}>`, observedText(observed)),
          );
        } else if (complete && !accountedFor(report, problem, branch)) {
          failures.push(
            failure(
              "unreported",
              argument,
              key,
              `${report.verdict}, with no finding that accounts for this run`,
              observedText(observed),
            ),
          );
        }
      }
    }
    for (const found of report.findings) {
      if (contradictsAlways(found.problem, observed)) {
        failures.push(
          failure("always", argument, found.message, found.message, observedText(observed)),
        );
      }
      if (found.witness !== null || !searched.has(argument) || !shows(report, found, observed)) {
        continue;
      }
      // Verify's search runs its arguments in order, each within a budget
      // of its own, all within one budget shared by the function's
      // findings (and the confirmation of its worlds' witnesses): a miss is
      // one it could reach.
      searchCost ??= searchCosts(own, order, report);
      const reached = searchCost(argument) <= SEARCH_STEPS;
      const far = farInteger.test(argument);
      const budgeted = observe(own, argument, far ? FAR_EXAMPLE_STEPS : EXAMPLE_STEPS, TEXT_LIMIT);
      if (reached && shows(report, found, budgeted)) {
        failures.push(
          failure("missed-example", argument, found.message, found.message, observedText(observed)),
        );
      } else {
        notes.push(`f[${argument}] shows "${found.message}" only past verify's search budget`);
      }
    }
  }
  // The same calls, in a program that mentions references. A verdict holds
  // relative to its program (docs/verify.md, "What proved claims"): the
  // larger program is verified again, and its calls are held to its own
  // verdict where that is still proved.
  const context = proved && !mentionsReferences(own.program) ? withAlloc(source) : null;
  if (context !== null) {
    const inContext = observing(context);
    for (const argument of candidates) {
      const observed = inContext(argument);
      if (observed.kind === "cut") {
        cut++;
        failures.push(failure("cut", argument, "cut", "proved", "cut", "alloc-context"));
        continue;
      }
      for (const branch of observed.kind === "ran" ? observed.branches : []) {
        for (const problem of problemsOf(branch, effect)) {
          failures.push(
            failure(
              "proved-violated",
              argument,
              problemKey(problem, branch),
              `proved <${effect}>, in its program`,
              observedText(observed),
              "alloc-context",
            ),
          );
        }
      }
    }
  }
  return {
    source,
    verdict: report.verdict,
    failures: distinctFailures(failures),
    notes,
    runs: candidates.length,
    cut,
  };
}

/** What the sweep of one proved function found. */
export interface Sweep {
  readonly failures: readonly Failure[];
  readonly runs: number;
  readonly cut: number;
}

/**
 * The sweep `check` makes of a proved f, for any function defined at top
 * level, by its report: every call on the arguments `check` runs (verify's
 * search order, the grid's, the program's boundaries, tuples over the pool)
 * must not be stuck, and must keep the count in each alternative of the
 * parameter's matches. Added on main for the clean-worlds experiment
 * (src/verify.clean.test.ts), which asks it of the functions proved on
 * clean worlds only.
 */
export function provedSweep(
  runner: Runnable,
  report: FunctionReport,
  options: CheckOptions = {},
): Sweep {
  const effect = runner.lambda.declared?.effect;
  if (effect === undefined) throw new Error("the function has no declared effect");
  const observer = observing(runner);
  const witnesses = report.worlds.flatMap((world) => world.witness ?? []);
  const breadth = options.exhaustive === true ? "exhaustive" : "fast";
  const candidates = options.only ?? [
    ...new Set([...searchOrder(runner), ...argumentsFor(runner, witnesses, breadth)]),
  ];
  const failures: Failure[] = [];
  let cut = 0;
  for (const argument of candidates) {
    const observed = observer(argument);
    if (observed.kind === "cut") {
      cut++;
      continue;
    }
    for (const branch of observed.kind === "ran" ? observed.branches : []) {
      const problems = problemsOf(branch, effect);
      if (problems.length === 0 && uncounted(branch, effect)) {
        failures.push(
          failure("uncounted", argument, "uncounted", `proved <${effect}>`, observedText(observed)),
        );
      }
      for (const problem of problems) {
        failures.push(
          failure(
            "proved-violated",
            argument,
            problemKey(problem, branch),
            `proved <${effect}>`,
            observedText(observed),
          ),
        );
      }
    }
  }
  return { failures: distinctFailures(failures), runs: candidates.length, cut };
}

/** The program with an unused `alloc` beside it, where f is proved there too; null otherwise. */
function withAlloc(source: string): Runnable | null {
  const context = runnable(`${allocContext(source)}; ${source}`);
  return verify(context.program).of(context.lambda)?.verdict === "proved" ? context : null;
}

/** An unused definition that mentions `alloc`, by a name the program does not use. */
function allocContext(source: string): string {
  let name = "mref";
  for (let index = 0; new RegExp(`\\b${name}\\b`).test(source); index++) name = `mref${index}`;
  return `${name}(n: any) := alloc(n)`;
}

/** The failures with a distinct kind, mode and key, the first of each. */
function distinctFailures(failures: readonly Failure[]): Failure[] {
  const seen = new Set<string>();
  return failures.filter((found) => {
    const identity = `${found.kind}|${found.mode}|${found.key}`;
    if (seen.has(identity)) return false;
    seen.add(identity);
    return true;
  });
}

/**
 * The steps verify's example search has spent by the time it has run an
 * argument: the confirmation of its worlds' witnesses, then every argument
 * before it in its order, each within its own budget (a plain run, and the
 * checked one where the plain one ends with results).
 */
function searchCosts(
  runner: Runnable,
  order: readonly string[],
  report: FunctionReport,
): (argument: string) => number {
  const costOf = (argument: string): number => {
    const budget = farInteger.test(argument) ? FAR_EXAMPLE_STEPS : EXAMPLE_STEPS;
    const plain = plainCallOf(runner.program, runner.lambda, argument);
    const ran = plain === null ? null : runBounded(plain, budget);
    let cost = ran?.snapshot.steps ?? budget;
    if (ran !== null && ran.status === "complete") {
      const checked = checkedCallOf(runner.program, runner.lambda, argument);
      const counted = checked === null ? null : runBounded(checked.program, budget);
      cost += counted?.snapshot.steps ?? budget;
    }
    return cost;
  };
  const witnesses = [...new Set(report.worlds.flatMap((world) => world.witness ?? []))];
  const confirming = witnesses.reduce((total, argument) => total + costOf(argument), 0);
  const spent = new Map<string, number>();
  let total = confirming;
  for (const argument of order) {
    total += costOf(argument);
    spent.set(argument, total);
    if (total > SEARCH_STEPS) break;
  }
  return (argument) => spent.get(argument) ?? Number.POSITIVE_INFINITY;
}

/** The problems a call in one branch of the program shows against the effect, as finding kinds. */
function problemsOf(branch: BranchCall, effect: CheckEffect): Problem["kind"][] {
  const found = new Set<Problem["kind"]>();
  if (branch.stuck !== null) found.add("stuck");
  // Any result of a call breaks <fails>, whichever alternative it came
  // from, and whatever else the call does.
  if (effect === "fails" && branch.total > 0) found.add("succeeds");
  for (const count of branch.counts ?? []) {
    if (effect === "succeeds" && count === 0) found.add("fails");
    if ((effect === "succeeds" || effect === "decides") && count > 1) found.add("several");
  }
  return [...found];
}

/**
 * Whether a call that ended with results has no count per alternative the
 * effect needs: the counting run could not say, and the total does not
 * settle it (it is the sum over the alternatives).
 */
function uncounted(branch: BranchCall, effect: CheckEffect): boolean {
  return branch.stuck === null && branch.counts === null && effect !== "fails";
}

function problemKey(problem: Problem["kind"], branch: BranchCall): string {
  return problem === "stuck" && branch.stuck !== null
    ? `stuck: ${blockersText(branch.stuck)}`
    : problem;
}

/** The program's own blockers of a stuck call (not the gates waiting behind them), as text. */
function blockersText(records: readonly WaitRecord[]): string {
  const blockers = records.filter(isBlocker);
  const shown = blockers.length > 0 ? blockers : records;
  return [...new Set(shown.map((record) => readerText(record.message)))].sort().join(" ");
}

/** A blocker of the program's own: an unsupported step, or a check with the wrong count. */
function isBlocker(work: { readonly reason: string }): boolean {
  return work.reason === "unsupported" || work.reason === "broken";
}

/**
 * Whether a finding accounts for a problem of a call: one of its kind, and
 * for a stuck call, one with an eligible world that waits as the call does
 * and whose work covers every blocker of the call's.
 */
function accountedFor(
  report: FunctionReport,
  problem: Problem["kind"],
  branch: BranchCall,
): boolean {
  return report.findings.some((found) => {
    if (found.problem.kind !== problem) return false;
    if (problem !== "stuck" || branch.stuck === null) return true;
    const records = branch.stuck;
    return eligibleWorlds(report, found).some(
      (world) =>
        waitsAs(world, records) &&
        records
          .filter(isBlocker)
          .every((record) => world.waiting.some((work) => sameRange(work.source, record.source))),
    );
  });
}

/** Whether a finding said of every call is contradicted by this one: a stuck call, or another count. */
function contradictsAlways(problem: Problem, observed: Observed): boolean {
  const always = (problem.kind === "fails" || problem.kind === "succeeds") && problem.always;
  if (!always || observed.kind !== "ran") return false;
  return observed.branches.some((branch) => {
    if (branch.stuck !== null) return true;
    if (problem.kind === "fails") {
      return (branch.counts ?? []).some((count) => count > 0) || branch.total > 0;
    }
    return (branch.counts ?? []).some((count) => count === 0);
  });
}

/** Whether a call shows the finding, in some branch of the program: ends as it says, and where stuck, as one of its worlds waits. */
function shows(report: FunctionReport, found: Finding, observed: Observed): boolean {
  if (observed.kind !== "ran") return false;
  const { problem } = found;
  return observed.branches.some((branch) => {
    switch (problem.kind) {
      case "stuck": {
        const records = branch.stuck;
        return (
          records !== null && eligibleWorlds(report, found).some((world) => waitsAs(world, records))
        );
      }
      case "fails":
        return (branch.counts ?? []).includes(0);
      case "succeeds":
        return branch.total > 0;
      case "several":
        return (branch.counts ?? []).some((count) => count > 1);
    }
  });
}

/**
 * The worlds that support a finding's claim: finished, with nothing of
 * verify's own unresolved and no wait to bind what the matches made (the
 * worlds verify reads a finding from), that end as the finding says: stuck
 * on its detail, or with a count of its kind.
 */
function eligibleWorlds(report: FunctionReport, found: Finding): WorldOutcome[] {
  const { problem } = found;
  return report.worlds.filter((world) => {
    // main's worlds have no `unresolved` or `readsOpenCapture` (the branch's).
    if (world.bindsAcrossCheck) return false;
    if (world.dropped !== null) return false;
    const results = world.check?.finished === true ? world.check.results : null;
    switch (problem.kind) {
      case "stuck":
        return world.status === "stuck" && waitsText(world) === problem.detail;
      case "fails":
        return (world.status === "failed" && world.failedIn === "check") || results === 0;
      case "succeeds":
        return results !== null && results > 0;
      case "several":
        return results !== null && results > 1;
    }
  });
}

/** A finding's witness, held to its run. */
function checkWitness(
  report: FunctionReport,
  found: Finding,
  observer: (argument: string) => Observed,
): Failure[] {
  const argument = found.witness;
  if (argument === null) return [];
  const observed = observer(argument);
  if (observed.kind === "cut") {
    return [failure("cut", argument, found.message, found.message, "cut")];
  }
  if (shows(report, found, observed)) return [];
  const stuckThere =
    found.problem.kind === "stuck" &&
    observed.kind === "ran" &&
    observed.branches.some((branch) => branch.stuck !== null);
  return [
    failure(
      stuckThere ? "witness-site" : "witness-ending",
      argument,
      found.message,
      found.message,
      observedText(observed),
    ),
  ];
}

function waitsText(world: WorldOutcome): string {
  return readerText(
    [...new Set(world.waiting.map((work) => work.message))].join(" ") || (world.diagnostic ?? ""),
  );
}

/**
 * Whether the call waits as the world does: each piece of the world's work
 * is one record of the call's, at the work's place, and, for a blocker of the program's own (an
 * unsupported step, a check with the wrong count), with the same reason
 * and, where the world's message names no unknown of its own (`⟨x.1⟩ is
 * neither a function nor a tuple`, which a run words for the value it
 * has), the same message. Gates (choice and effect order, a search's
 * unfinished round) are matched by place: their wording is the scheduler's.
 */
function waitsAs(world: WorldOutcome, records: readonly WaitRecord[]): boolean {
  return world.waiting.every((work) =>
    records.some(
      (record) =>
        // main's waiting work has one place and no for it waits inside.
        sameRange(work.source, record.source) &&
        (!isBlocker(work) ||
          (record.reason === work.reason &&
            (work.message.includes("⟨") || sameBlocker(record.message, work.message)))),
    ),
  );
}

/**
 * Whether a run's blocker is the world's: the same message, or one that
 * says more of the same (the world's `> only accepts integers.`, on a value
 * of unknown kind, is the run's `> only accepts integers, not characters.`).
 */
function sameBlocker(run: string, world: string): boolean {
  const said = readerText(run);
  const claimed = readerText(world);
  return said === claimed || said.startsWith(`${claimed.replace(/\.$/, "")},`);
}

function sameRange(left: SourceRange | null, right: SourceRange | null): boolean {
  return left === null || right === null
    ? left === right
    : left.start === right.start && left.end === right.end;
}

/** `f[argument]…` at the start of an oracle's message: the argument. */
function argumentOf(message: string): string | null {
  if (!message.startsWith("f[")) return null;
  // The argument's own brackets are balanced; it ends at the first `]` outside them.
  let depth = 0;
  let quoted: string | null = null;
  for (let index = 2; index < message.length; index++) {
    const character = message[index];
    if (quoted !== null) {
      if (character === "\\") index++;
      else if (character === quoted) quoted = null;
    } else if (character === '"' || character === "'") quoted = character;
    else if (character === "(" || character === "[") depth++;
    else if (character === ")") depth--;
    else if (character === "]") {
      if (depth === 0) return message.slice(2, index);
      depth--;
    }
  }
  return null;
}

/** A replay mismatch's disputed claim: "the world says …, the run …". */
function replayKey(mismatch: string): string {
  return /the world says .*$/.exec(mismatch)?.[0] ?? mismatch;
}

/** How the Machine runs `all{ f[argument] }` after the program: its status and answers. */
export function machineResult(source: string, argument: string): string {
  const result: RunResult | null = runBounded(
    parse(`${source}; all{f[${argument}]}`),
    RERUN_STEPS,
    RERUN_TEXT_LIMIT,
  );
  if (result === null) return "cut (too large)";
  return `${result.status} [${result.answers.map((answer) => answer.text).join(", ")}]`;
}

/**
 * The smallest program, by greedy steps (`simpler`), that still fails with
 * the same kind, mode and key as `failure` (the same disputed claim or
 * blocker), with that failure. Each step's sweep runs the failing argument
 * only: a failure from the sweep is kept on that argument, and the others
 * come from the witnesses and replay, which the sweep does not change.
 */
export function shrink(
  program: Program,
  failure: Failure,
): { readonly program: Program; readonly failure: Failure } {
  let current = program;
  let found = failure;
  const sameAs = (checked: Checked): Failure | undefined =>
    checked.failures.find(
      (other) => other.kind === found.kind && other.mode === found.mode && other.key === found.key,
    );
  const failsAlike = (candidate: Program): Failure | null =>
    sameAs(check(render(candidate), { only: found.argument === null ? [] : [found.argument] })) ??
    null;
  // Each step makes the program smaller; a bound keeps a slow one from running long.
  for (let steps = 0; steps < 200; steps++) {
    let advanced = false;
    for (const candidate of simpler(current)) {
      const kept = failsAlike(candidate);
      if (kept !== null) {
        current = candidate;
        found = kept;
        advanced = true;
        break;
      }
    }
    if (!advanced) break;
  }
  return { program: current, failure: found };
}

export interface FuzzFailure {
  readonly seed: number;
  /** The generated program. */
  readonly original: string;
  /** The shrunk one (the original where it was not shrunk), and how it fails. */
  readonly source: string;
  readonly failure: Failure;
}

export interface Fuzz {
  readonly programs: number;
  readonly verdicts: Readonly<Record<string, number>>;
  /** Programs whose verdict was proved and whose sweep ran some arguments. */
  readonly provedAndRun: number;
  /** Arguments run in sweeps, and how many were cut even with the larger budget. */
  readonly runs: number;
  readonly cut: number;
  readonly notes: readonly string[];
  readonly failures: readonly FuzzFailure[];
}

/** At most this many distinct failures of one program are shrunk; the others are kept as found. */
const SHRUNK_PER_PROGRAM = 4;

/**
 * Check the programs of seeds `first` to `first + count - 1`. Every
 * distinct failure of a program (by kind, mode and key) is reported, the
 * first few shrunk each on its own. `onFailure` sees each as found.
 */
export function fuzz(
  first: number,
  count: number,
  options: CheckOptions & { readonly onFailure?: (failure: FuzzFailure) => void } = {},
): Fuzz {
  let runs = 0;
  let cut = 0;
  let provedAndRun = 0;
  const verdicts: Record<string, number> = {};
  const notes: string[] = [];
  const failures: FuzzFailure[] = [];
  for (let seed = first; seed < first + count; seed++) {
    const program = generate(seed);
    const source = render(program);
    const checked = check(source, options);
    const verdict = checked.verdict ?? "none";
    verdicts[verdict] = (verdicts[verdict] ?? 0) + 1;
    runs += checked.runs;
    cut += checked.cut;
    notes.push(...checked.notes.map((note) => `seed ${seed}: ${note}`));
    if (checked.verdict === "proved" && checked.runs > 0) provedAndRun++;
    checked.failures.forEach((failed, index) => {
      const shrinks =
        index < SHRUNK_PER_PROGRAM && failed.kind !== "unparsed" && failed.kind !== "error";
      const shrunk = shrinks ? shrink(program, failed) : { program, failure: failed };
      const found: FuzzFailure = {
        seed,
        original: source,
        source: render(shrunk.program),
        failure: shrunk.failure,
      };
      failures.push(found);
      options.onFailure?.(found);
    });
  }
  return { programs: count, verdicts, provedAndRun, runs, cut, notes, failures };
}
