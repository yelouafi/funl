/*
 * The bounded argument grid, the second oracle for verify's machine mode
 * (docs/verify-machine.md). Replay holds each world to runs on its
 * witnesses, but a world that took a call by its declaration has none: its
 * path speaks of a result no argument determines. So the verdict itself is
 * held to runs: a function reported `proved` is run on the ordinary machine
 * over a grid of concrete arguments, and every run that finishes must keep
 * the declared effect. Nor may a run get stuck: "proved" has no stuck
 * world, so a run stuck in the checked body breaks the verdict as a wrong
 * count does. Used by the tests; it is not part of verify.
 *
 * A run is of the function as verify reads it, `matches; check<fx>{ rest }`
 * (checkedBody): an argument the parameter rejects fails quietly, and a body
 * with the wrong count breaks the check, which the run reports as an error.
 * One exception, as in the report: a run stuck while the parameter's matches
 * still wait is not a call (`x: nat` on a tuple), and is passed over, as a
 * run cut short by the step budget is.
 *
 * "proved" is modular: it takes each callee's declaration for granted. The
 * grid therefore applies only where every declaration the function relies
 * on, directly or through those, is itself proved.
 */
import { checkedBody } from "./ast.ts";
import type { Expression } from "./ast.ts";
import { DEPTH_LIMIT_MESSAGE, Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import type { Lambda } from "./runtime.ts";
import { GRID_ARGUMENTS, boundaryValues, farInteger, stuckInBody } from "./verify.examples.ts";
import { definitionOf } from "./verify.replay.ts";
import { verify } from "./verify.ts";
import type { VerifyOptions, VerifyReport } from "./verify.ts";

export { GRID_ARGUMENTS } from "./verify.examples.ts";

export interface Grid {
  /** Null when the grid applies; otherwise why the verdict is not held to runs. */
  readonly inapplicable: string | null;
  /** Arguments run. */
  readonly runs: number;
  /** Runs that ended, with answers or an error, within the step budget. */
  readonly finished: number;
  /** Runs that broke the declared effect, or got stuck in the checked body, described. */
  readonly violations: readonly string[];
}

/** Arguments at the boundaries of `definitions`, for the function they define as `name` (see boundaryValues). */
export function boundaryArguments(definitions: string, name: string): string[] {
  const program = parse(`${definitions}; 0`);
  return boundaryValues(program, definitionOf(program, name)?.parameter);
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
 * stuck in the checked body.
 */
export function runsOver(
  definitions: string,
  name: string,
  candidates: readonly string[],
): Pick<Grid, "runs" | "finished" | "violations"> {
  let finished = 0;
  const violations: string[] = [];
  for (const argument of candidates) {
    const { program, obligation } = checkedCall(definitions, name, argument);
    const result = new Machine(program).run(farInteger.test(argument) ? FAR_STEPS : GRID_STEPS);
    if (result.status === "limited") continue;
    if (result.status === "stuck") {
      const waits = stuckInBody(result.snapshot, obligation);
      if (waits !== null) violations.push(`${name}[${argument}]: stuck in its body. ${waits}`);
      continue;
    }
    const broke = result.snapshot.branches.find((branch) => branch.status === "error");
    // The machine's nesting limit ends a run it could not finish: no check broke.
    if (broke?.diagnostic === DEPTH_LIMIT_MESSAGE) continue;
    finished++;
    if (result.status === "error") {
      violations.push(`${name}[${argument}]: ${broke?.diagnostic ?? "a check broke"}`);
    }
  }
  return { runs: candidates.length, finished, violations };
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
 * says the function's own parameter has a function type, which it assumes
 * its argument keeps. A callee's function type is the callee's assumption:
 * a caller is never proved through it without showing it (the call is run
 * instead, src/declaration.ts), so it does not restrict the caller's
 * arguments.
 */
function reliedOn(reports: VerifyReport, start: Lambda): { readonly typed: boolean } | null {
  const seen = new Set<Lambda>([start]);
  const pending = [start];
  let typed = false;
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

/**
 * `definitions; all{ name[argument] }`, with name's body in its checked
 * form, and the `check<fx>` of that form.
 */
function checkedCall(
  definitions: string,
  name: string,
  argument: string,
): { readonly program: Expression; readonly obligation: Expression } {
  const program = parse(`${definitions}; all{${name}[${argument}]}`);
  const lambda = definitionOf(program, name);
  const checked = lambda === null ? null : checkedBody(lambda);
  if (lambda === null || checked === null) {
    throw new Error(`${name} is not a function with a declared effect.`);
  }
  const callee: Lambda = { ...lambda, body: checked.body };
  // The call is the program's last expression, at the end of its spine.
  const withCall = (node: Expression): Expression => {
    switch (node.kind) {
      case "exists":
        return { ...node, body: withCall(node.body) };
      case "sequence":
        return { ...node, second: withCall(node.second) };
      case "all":
        if (node.body.kind === "apply") return { ...node, body: { ...node.body, callee } };
        break;
      default:
        break;
    }
    throw new Error("The grid's call is not where it was written.");
  };
  return { program: withCall(program), obligation: checked.check };
}
