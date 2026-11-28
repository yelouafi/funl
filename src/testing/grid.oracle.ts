/*
 * The bounded argument grid, the second oracle for verify's machine mode
 * (docs/verify.md). Replay holds each world to runs on its
 * witnesses, but a world that took a call by its declaration has none: its
 * path speaks of a result no argument determines. So the verdict itself is
 * held to runs: a function reported `proved` is run on the ordinary machine
 * over a grid of concrete arguments, and every run that finishes must keep
 * the declared effect. Nor may a run get stuck: "proved" has no stuck
 * world, so a stuck run breaks the verdict as a wrong count does, be it
 * stuck in the checked body or in the parameter's matches (`x: nat` on a
 * tuple, with an untyped `nat`: the type is run where the call is). Used
 * by the tests; it is not part of verify.
 *
 * Each argument is run twice. The call as the program would run it says how
 * it ends (`endingOf` in src/verify.examples.ts): stuck, or with results.
 * A stuck call is a violation as it stands.
 * Where it ends with results, the function is run as verify reads it,
 * `matches; check<fx>{ rest }` (checkedBody), for the body's count in one
 * alternative of the matches: a count the effect does not allow is a
 * violation. Nothing else is taken from the checked run, since its check
 * may end a run another way (a check stuck on its count before a type
 * reaches its own, a body that cannot bind what the matches made, a check
 * the body breaks where the call had failed already): such a check is
 * listed apart, as what the checked run cannot establish
 * (`Grid.unestablished`).
 * For a stuck call it only says where: in the body, in the parameter's
 * matches, or in the matches with the body's results waiting behind them.
 * A run on an argument the matches never finish on is a call like any
 * other: with no result it breaks <succeeds>, and a check that breaks
 * inside the body is stuck wherever the matches stand.
 *
 * "proved" is modular: it takes each callee's declaration for granted. The
 * grid therefore applies only where every declaration the function relies
 * on, directly or through those, is itself proved.
 */
import { parameterPattern } from "../ast.ts";
import type { CheckEffect, Expression } from "../ast.ts";
import { parse } from "../parser.ts";
import type { Lambda } from "../runtime.ts";
import {
  GRID_ARGUMENTS,
  boundaryValues,
  boundedRun,
  brokenCheckInCall,
  checkedCallOf,
  countsBy,
  endingOf,
  farInteger,
  ownCheckBroken,
  plainCallOf,
  shownOn,
  stuckBehindCheck,
  stuckInBody,
  stuckInMatches,
} from "../verify.examples.ts";
import { definitionOf } from "./replay.oracle.ts";
import { verify } from "../verify.ts";
import type { VerifyOptions, VerifyReport } from "../verify.ts";

export { GRID_ARGUMENTS } from "../verify.examples.ts";

export interface Grid {
  /** Null when the grid applies; otherwise why the verdict is not held to runs. */
  readonly inapplicable: string | null;
  /** Arguments run. */
  readonly runs: number;
  /** Runs that ended, with answers, within the step budget. */
  readonly finished: number;
  /** Runs that broke the declared effect, or got stuck, described. */
  readonly violations: readonly string[];
  /**
   * Calls that end with results while their checked run is stuck on a
   * check other than the function's own count: what the checked run cannot
   * establish, since only the call says how it ends. Present when there
   * are some.
   */
  readonly unestablished?: readonly string[];
}

/** Whether a count effect allows a body this many results. */
function allows(effect: CheckEffect, results: number): boolean {
  switch (effect) {
    case "succeeds":
      return results === 1;
    case "decides":
      return results <= 1;
    case "fails":
      return results === 0;
    case "iterates":
      return true;
  }
}

/** Arguments at the boundaries of `definitions`, for the function they define as `name` (see boundaryValues). */
export function boundaryArguments(definitions: string, name: string): string[] {
  const program = parse(`${definitions}; 0`);
  const lambda = definitionOf(program, name);
  // A tuple parameter's parts are split by its MTup equations.
  return boundaryValues(program, lambda == null ? undefined : parameterPattern(lambda));
}

/** Steps for one run on the grid. */
const GRID_STEPS = 20_000;
/**
 * Steps for a run on an argument far from zero. A function that counts down
 * from it does not finish in any budget the tests can afford (the machine
 * nests a search per `f(n - 1)`), and one that does not is done in a few.
 */
const FAR_STEPS = 1_000;

/**
 * Hold the verdict on the function `definitions` define as `name` to runs
 * over the grid, the program's boundaries and `extra` arguments. A function
 * whose own parameter has a function type is run on `extra` only: verify
 * assumes the argument keeps that type, and integers and tuples do not.
 */
export function grid(
  definitions: string,
  name: string,
  extra: readonly string[] = [],
  options: VerifyOptions = {},
): Grid {
  const program = parse(`${definitions}; 0`);
  const lambda = definitionOf(program, name);
  const reports = verify(program, options);
  const report = lambda === null ? undefined : reports.of(lambda);
  if (report === undefined) throw new Error(`${name} is not a function with a declared effect.`);
  const none = (inapplicable: string): Grid => ({
    inapplicable,
    runs: 0,
    finished: 0,
    violations: [],
  });
  if (report.verdict !== "proved") return none(`its verdict is ${report.verdict}`);
  const relied = reliedOn(reports, report.lambda);
  if (relied === null) return none("it relies on a declaration that is not proved");
  const candidates = relied.typed
    ? extra
    : [...new Set([...extra, ...GRID_ARGUMENTS, ...boundaryArguments(definitions, name)])];
  if (candidates.length === 0) {
    return none("its parameter has a function type, and no argument keeping it is given");
  }
  return { inapplicable: null, ...runsOver(definitions, name, candidates) };
}

/**
 * Run the function on each argument, in its checked form, whatever verify
 * says of it: how many runs finished, and which broke the effect or got
 * stuck.
 */
export function runsOver(
  definitions: string,
  name: string,
  candidates: readonly string[],
): Pick<Grid, "runs" | "finished" | "violations" | "unestablished"> {
  let finished = 0;
  const violations: string[] = [];
  const unestablished: string[] = [];
  const definitionsOnly = parse(`${definitions}; 0`);
  const lambda = definitionOf(definitionsOnly, name);
  for (const argument of candidates) {
    const call = lambda === null ? null : checkedCallOf(definitionsOnly, lambda, argument);
    const plain = lambda === null ? null : plainCallOf(definitionsOnly, lambda, argument);
    const effect = lambda?.declared?.effect;
    if (call === null || plain === null || effect === undefined) {
      throw new Error(`${name} is not a function with a declared effect.`);
    }
    const { program, obligation } = call;
    const steps = farInteger.test(argument) ? FAR_STEPS : GRID_STEPS;
    // Bounded as an example's run is: a run the host cannot hold is passed over, as a cut one is.
    const ended = boundedRun(plain, steps);
    // How the call ends is the plain run's to say (endingOf): the checked
    // form's own check may end a run otherwise.
    const ending = ended === null ? null : endingOf(ended);
    if (ending === null) continue;
    const result = boundedRun(program, steps);
    if (ending.kind === "stuck") {
      // The checked run says where, when it is stuck too.
      const waits = result === null ? null : stuckInBody(result.snapshot, obligation);
      const inMatches = result === null ? null : stuckInMatches(result.snapshot, obligation);
      if (waits !== null) violations.push(`${name}[${argument}]: stuck in its body. ${waits}`);
      if (inMatches !== null) {
        violations.push(`${name}[${argument}]: stuck in its parameter's matches. ${inMatches}`);
      }
      if (result !== null && stuckBehindCheck(result.snapshot, obligation)) {
        violations.push(
          `${name}[${argument}]: stuck in its parameter's matches, with the body's results waiting.`,
        );
      } else if (waits === null && inMatches === null) {
        violations.push(`${name}[${argument}]: stuck. ${ending.waits}`);
      }
      continue;
    }
    // The call ends with results: the checked run counts them against the
    // effect, in each alternative of the matches. A checked run that does
    // not end, or is stuck where the plain one is not (its check is a
    // search the body cannot bind out of), says nothing of the function.
    // The machine's nesting limit, its one error, ends a run it could not finish.
    if (result === null || result.status === "limited" || result.status === "error") continue;
    // The checked form's own check, or one inside, stuck on its count.
    const broke = brokenCheckInCall(result.snapshot);
    finished++;
    // Only a count is taken from the checked run, and only one the call
    // has the results for (shownOn). Any result of a call breaks <fails>,
    // whichever alternative it came from.
    // Every alternative of the matches is counted: the one that breaks
    // the effect need not be the first.
    const miscounted = shownOn(ending, () => countsBy(result, obligation)).some(
      (shown) => shown.kind === "count" && !allows(effect, shown.results),
    );
    if (miscounted || (effect === "fails" && ending.total > 0)) {
      const says =
        ownCheckBroken(result.snapshot, obligation) ?? `${ending.total} results, against <fails>`;
      violations.push(`${name}[${argument}]: ${says}`);
    } else if (broke !== null) {
      // A check stuck on its count in the checked run, which the call ends
      // without: a check inside the body or the matches that only the
      // checked form reaches (the call ended first), or results its check
      // saw before a match rejected the argument. Not the function's, and
      // said apart.
      unestablished.push(
        `${name}[${argument}]: the checked run is stuck on a check, the call is not. ${broke}`,
      );
    }
  }
  return {
    runs: candidates.length,
    finished,
    violations,
    ...(unestablished.length > 0 ? { unestablished } : {}),
  };
}

/** The functions with a declared count effect that the definitions define at top level. */
export function declaredNames(definitions: string): string[] {
  const names: string[] = [];
  for (let node: Expression = parse(`${definitions}; 0`); ;) {
    if (node.kind === "exists") node = node.body;
    else if (node.kind === "sequence") {
      const { first } = node;
      if (
        first.kind === "equal" &&
        first.left.kind === "variable" &&
        first.right.kind === "lambda" &&
        first.right.declared?.effect !== undefined
      ) {
        names.push(first.left.name);
      }
      node = node.second;
    } else return names;
  }
}

/**
 * Whether every declaration a proved function relies on is proved too,
 * through the declarations those rely on; null when one is not. `typed`
 * says the function's own parameter has a function type, or a part of its
 * argument is called as a type, which it assumes its argument keeps. A
 * callee's function type is the callee's assumption:
 * a caller is never proved through it without showing it (the call is run
 * instead, src/declaration.ts), so it does not restrict the caller's
 * arguments.
 */
export function reliedOn(reports: VerifyReport, start: Lambda): { readonly typed: boolean } | null {
  const seen = new Set<Lambda>([start]);
  const pending = [start];
  // A call to a part of the argument that `type` holds of assumes that type
  // gives at most one result, as a function type assumes its declaration.
  let typed = reports.of(start)?.worlds.some((world) => world.callsType) ?? false;
  for (let lambda = pending.pop(); lambda !== undefined; lambda = pending.pop()) {
    for (const callee of reports.of(lambda)?.relies ?? []) {
      if (seen.has(callee)) continue;
      seen.add(callee);
      if (callee.declared?.contract === true) {
        // A parameter's type: nothing to prove here, but the argument must keep it.
        if (lambda === start) typed = true;
        continue;
      }
      if (reports.of(callee)?.verdict !== "proved") return null;
      pending.push(callee);
    }
  }
  return { typed };
}
