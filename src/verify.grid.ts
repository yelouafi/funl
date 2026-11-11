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
import { checkedBody, subexpressions } from "./ast.ts";
import type { Expression } from "./ast.ts";
import { DEPTH_LIMIT_MESSAGE, Machine } from "./machine.ts";
import type { BranchSnapshot, MachineSnapshot } from "./machine.ts";
import { parse } from "./parser.ts";
import type { Lambda } from "./runtime.ts";
import { definitionOf } from "./verify.replay.ts";
import { verify } from "./verify.ts";
import type { VerifyOptions, VerifyReport } from "./verify.ts";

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

const integers = Array.from({ length: 14 }, (_, index) => String(index - 4));
const few = ["-2", "0", "1", "3"];
/** Past any small constant a program compares with, and past 32 and 64 bits. */
const far = ["-1000000000000", "-1000", "-100", "-17", "17", "100", "1000", "1000000000000"];
/**
 * Integers from -4 to 9, some far from zero, and small tuples of them, one
 * nested. `grid` adds the values around each integer the program writes.
 */
export const GRID_ARGUMENTS: readonly string[] = [
  ...integers,
  ...far,
  "()",
  "(0,)",
  ...few.flatMap((left) => few.map((right) => `(${left}, ${right})`)),
  "(1, 2, 3)",
  "((1, 2), 3)",
  "(-1000, 1000)",
  "(100, -100)",
];

/**
 * Arguments at the program's own boundaries: each integer it writes, the
 * one below and the one above (a function that compares with 100 changes at
 * 100, not near zero). For a function whose parameter is a tuple pattern,
 * tuples of that length instead: a boundary value in every position, and in
 * each position with zeros around it.
 */
export function boundaryArguments(definitions: string, name: string): string[] {
  const program = parse(`${definitions}; 0`);
  const literals = new Set<bigint>();
  const visit = (node: Expression): void => {
    if (node.kind === "integer") literals.add(node.value);
    for (const part of subexpressions(node)) visit(part);
  };
  visit(program);
  const around = new Set<bigint>();
  for (const literal of literals) {
    for (const value of [literal - 1n, literal, literal + 1n]) around.add(value);
  }
  const values = [...around].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0)).map(String);
  const parameter = definitionOf(program, name)?.parameter;
  if (parameter?.kind !== "tuple" || parameter.items.length < 2) return values;
  const positions = parameter.items.map((_, position) => position);
  const tuple = (items: readonly string[]): string => `(${items.join(", ")})`;
  return values.flatMap((value) => [
    tuple(positions.map(() => value)),
    ...positions.map((at) => tuple(positions.map((position) => (position === at ? value : "0")))),
  ]);
}

/** Steps for one run on the grid. */
const GRID_STEPS = 20_000;
/**
 * Steps for a run on an argument far from zero. A function that counts down
 * from it does not finish in any budget the tests can afford (the machine
 * nests a search per `f(n - 1)`), and one that does not is done in a few.
 */
const FAR_STEPS = 1_000;
/** An integer of three digits or more: far from zero. */
const farInteger = /\d{3}/;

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

/**
 * For a stuck run of a checked call: what waits, when the call is stuck in
 * the function's checked body, that is, when the branch running the call
 * has no work left but the function's own check. Null when a parameter's
 * match (or anything else of the program) still waits: no call was made.
 */
function stuckInBody(snapshot: MachineSnapshot, obligation: Expression): string | null {
  // The call runs in the program's last search, `all{ name[argument] }`.
  const calls = snapshot.branches.flatMap(
    (branch) => branch.searches?.at(-1)?.snapshot.branches ?? [],
  );
  for (const call of calls) {
    if (call.status !== "stuck") continue;
    const check = call.searches?.find(
      (search) =>
        search.kind === "check" &&
        search.source?.start === obligation.source?.start &&
        search.source?.end === obligation.source?.end,
    );
    if (check === undefined || call.work.some((work) => work.id !== check.taskId)) continue;
    return waitingIn(check.snapshot.branches).join(" ") || "Its check waits.";
  }
  return null;
}

/** Why the stuck branches wait, down through the searches that wait with them. */
function waitingIn(branches: readonly BranchSnapshot[]): string[] {
  return branches
    .filter((branch) => branch.status === "stuck")
    .flatMap((branch) => {
      const inner = waitingIn(
        (branch.searches ?? []).flatMap((search) => search.snapshot.branches),
      );
      if (inner.length > 0) return inner;
      return branch.work.flatMap((work) => (work.waiting === null ? [] : [work.waiting.message]));
    });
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
