/*
 * Runs of a declared function on concrete arguments, in its checked form:
 * what the grid oracle holds a "proved" to (src/testing/grid.oracle.ts), and where
 * verify looks for an example of a finding whose world gave none
 * (docs/verify-machine.md, "An example for every finding").
 *
 * A world's path condition can be one no argument satisfies: the facts keep
 * only bounds of a product, so `y := x * x; y < 0` is a world. A finding from
 * such a world is a sound "may", but nothing shows it. And a witness the
 * solver does draw is the path condition's word only: where a step of the
 * world is not the run's (a call taken by a declaration the callee breaks),
 * the argument runs another way. So an example is always a run. A world's
 * witness is run on the ordinary machine, in the function's checked form,
 * and shown only if that run shows the finding; otherwise the function is
 * run over a bounded grid of arguments, and the first run that shows the
 * finding is its example. With none, the finding is unconfirmed. A function
 * that cannot be run this way (one not defined at top level, a function
 * type) has no example.
 *
 * This module does not depend on verify: verify uses it.
 */
import { checkedBody, subexpressions } from "./ast.ts";
import type { Expression, Pattern } from "./ast.ts";
import { DEPTH_LIMIT_MESSAGE, Machine } from "./machine.ts";
import type { BranchSnapshot, MachineSnapshot, RunResult } from "./machine.ts";
import { parse } from "./parser.ts";
import type { Lambda } from "./runtime.ts";

const integers = Array.from({ length: 14 }, (_, index) => String(index - 4));
const few = ["-2", "0", "1", "3"];
/** Past any small constant a program compares with, and past 32 and 64 bits. */
const far = ["-1000000000000", "-1000", "-100", "-17", "17", "100", "1000", "1000000000000"];
/**
 * Integers from -4 to 9, some far from zero, and small tuples of them, one
 * nested. The program's own boundaries are added to these (boundaryValues).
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
 * 100, not near zero). For a parameter that is a tuple pattern, tuples of
 * that length instead: a boundary value in every position, and in each
 * position with zeros around it.
 */
export function boundaryValues(program: Expression, parameter: Pattern | undefined): string[] {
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
  if (parameter?.kind !== "tuple" || parameter.items.length < 2) return values;
  const positions = parameter.items.map((_, position) => position);
  const tuple = (items: readonly string[]): string => `(${items.join(", ")})`;
  return values.flatMap((value) => [
    tuple(positions.map(() => value)),
    ...positions.map((at) => tuple(positions.map((position) => (position === at ? value : "0")))),
  ]);
}

/** An integer of three digits or more: far from zero. */
export const farInteger = /\d{3}/;

/**
 * For a stuck run of a checked call: what waits, when the call is stuck in
 * the function's checked body, that is, when the branch running the call
 * has no work left but the function's own check. Null when a parameter's
 * match (or anything else of the program) still waits: no call was made.
 */
export function stuckInBody(snapshot: MachineSnapshot, obligation: Expression): string | null {
  for (const { call, check, matched } of checkedCalls(snapshot, obligation)) {
    if (call.status !== "stuck" || !matched) continue;
    return waitingIn(check.snapshot.branches).join(" ") || "Its check waits.";
  }
  return null;
}

/**
 * Whether the run's error is the checked body's while a parameter's match
 * still waits: the check ended with a wrong count, or a check inside it
 * broke, on an argument the parameter neither takes nor rejects (`x: nat`
 * on a tuple). No call was made, as when the run is stuck there: without
 * the check the run would be.
 */
export function errorBesideMatches(snapshot: MachineSnapshot, obligation: Expression): boolean {
  return checkedCalls(snapshot, obligation).some(
    ({ call, check, matched }) =>
      call.status === "error" && !matched && check.snapshot.branches.length > 0,
  );
}

type SearchSnapshot = NonNullable<BranchSnapshot["searches"]>[number];

/**
 * The branches that run the checked call, each with the search of the
 * function's own `check<fx>`, once it has started one. The call runs in the
 * program's last search, `all{ name[argument] }`.
 */
function checkedCalls(
  snapshot: MachineSnapshot,
  obligation: Expression,
): {
  readonly call: BranchSnapshot;
  readonly check: SearchSnapshot;
  /** Whether the parameter's matches are done: no work is left beside the check. */
  readonly matched: boolean;
}[] {
  const calls = snapshot.branches.flatMap(
    (branch) => branch.searches?.at(-1)?.snapshot.branches ?? [],
  );
  return calls.flatMap((call) => {
    const check = call.searches?.find(
      (search) =>
        search.kind === "check" &&
        search.source?.start === obligation.source?.start &&
        search.source?.end === obligation.source?.end,
    );
    if (check === undefined) return [];
    return [{ call, check, matched: !call.work.some((work) => work.id !== check.taskId) }];
  });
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

/**
 * What a run of a checked call shows of the function, as a finding would
 * say it: it is stuck in the checked body, a check inside it broke, or the
 * body gave this many results. Null when the run shows nothing: it was cut
 * short, the parameter's matches rejected the argument or still wait (be
 * the run stuck there or ended by the check meanwhile), or the program
 * never got to the call.
 */
export type Shown =
  | { readonly kind: "stuck" }
  | { readonly kind: "broken" }
  | { readonly kind: "count"; readonly results: number };

export function shownBy(result: RunResult, obligation: Expression): Shown | null {
  if (result.status === "limited") return null;
  if (stuckInBody(result.snapshot, obligation) !== null) return { kind: "stuck" };
  for (const { call, check, matched } of checkedCalls(result.snapshot, obligation)) {
    // An error while a parameter's match still waits is not a call's (errorBesideMatches).
    if (call.status === "error" && !matched) continue;
    const inner = check.snapshot.branches;
    if (inner.every((branch) => branch.status === "succeeded" || branch.status === "failed")) {
      return {
        kind: "count",
        results: inner.filter((branch) => branch.status === "succeeded").length,
      };
    }
    const broken = firstBroken(inner);
    // The machine's nesting limit ends a run it could not finish: no check broke.
    if (broken !== null && broken.diagnostic !== DEPTH_LIMIT_MESSAGE) return { kind: "broken" };
  }
  return null;
}

/** The innermost branch with an error under these branches: where a check broke. */
function firstBroken(branches: readonly BranchSnapshot[]): BranchSnapshot | null {
  for (const branch of branches) {
    const inner = firstBroken(
      (branch.searches ?? []).flatMap((search) => search.snapshot.branches),
    );
    if (inner !== null) return inner;
    if (branch.status === "error") return branch;
  }
  return null;
}

/**
 * The program with its last expression replaced by `all{ lambda[argument] }`,
 * the lambda's body in its checked form, and the `check<fx>` of that form.
 * Null when the function is not one the program defines at top level
 * (`name := lambda`): only there is every name it captures in scope at the
 * end of the program, and bound as the program binds it.
 */
export function checkedCallOf(
  program: Expression,
  lambda: Lambda,
  argument: string,
): { readonly program: Expression; readonly obligation: Expression } | null {
  const checked = checkedBody(lambda);
  if (checked === null || !definedAtTopLevel(program, lambda)) return null;
  const callee: Lambda = { ...lambda, body: checked.body };
  // The parser writes the call, so the argument is read as source is.
  const call = withCallee(parse(`all{(q => q)[${argument}]}`), callee);
  if (call === null) return null;
  const atEnd = (node: Expression): Expression => {
    switch (node.kind) {
      case "exists":
        return { ...node, body: atEnd(node.body) };
      case "sequence":
        return { ...node, second: atEnd(node.second) };
      default:
        return call;
    }
  };
  return { program: atEnd(program), obligation: checked.check };
}

/** `all{ placeholder[argument] }` as parsed, calling `callee` instead. */
function withCallee(node: Expression, callee: Lambda): Expression | null {
  switch (node.kind) {
    case "exists": {
      const body = withCallee(node.body, callee);
      return body === null ? null : { ...node, body };
    }
    case "sequence": {
      const second = withCallee(node.second, callee);
      return second === null ? null : { ...node, second };
    }
    case "all":
      if (node.body.kind === "apply") return { ...node, body: { ...node.body, callee } };
      return null;
    default:
      return null;
  }
}

function definedAtTopLevel(program: Expression, lambda: Lambda): boolean {
  for (let node = program; ;) {
    if (node.kind === "exists") node = node.body;
    else if (node.kind === "sequence") {
      const { first } = node;
      if (first.kind === "equal" && first.left.kind === "variable" && first.right === lambda) {
        return true;
      }
      node = node.second;
    } else return false;
  }
}

/** Steps for one run of the search by default, and for an argument far from zero. */
export const EXAMPLE_STEPS = 5_000;
const FAR_EXAMPLE_STEPS = 500;
/**
 * The longest message a step of a concrete run may have before the run is
 * given up. A value that doubles at each call (`f[(x, x)]`) is printed in
 * full by every step that handles it, so its text grows geometrically and
 * the host runs out of memory long before the step budget does. Trace
 * messages of the programs this is for are a few hundred characters.
 */
const RUN_TEXT_LIMIT = 20_000;
/**
 * Machine steps for all the runs made of one function, over every finding
 * of it: some twenty full runs. Past it the function's remaining arguments
 * are not run. No bound is a clock's, so what a search finds depends on
 * the program alone.
 */
const SEARCH_STEPS = 100_000;

/**
 * A run of the ordinary machine that cannot take the host down with it:
 * bounded in steps and in the size of what a step prints. Null when the
 * size ends it, or the machine throws: such a run shows nothing. Both
 * bounds count what the machine does, never time, so the same program
 * gives the same run. The oracles run arguments through this too.
 */
export function boundedRun(program: Expression, steps: number): RunResult | null {
  try {
    const machine = new Machine(program);
    for (let count = 0; count < steps; count++) {
      const event = machine.step();
      if (event === null) break;
      if (event.message.length > RUN_TEXT_LIMIT) return null;
    }
    // No more steps: the status and the snapshot of the run as it stands.
    return machine.run(0);
  } catch {
    return null;
  }
}

/**
 * Examples of findings, each a concrete run: nothing is an example of a
 * finding unless the ordinary machine, run on it, shows the finding.
 */
export interface ExampleSearch {
  /** The first argument of the grid whose run shows what is asked; null when none does. */
  find(lambda: Lambda, shows: (shown: Shown) => boolean): string | null;
  /**
   * Whether the function's run on this argument shows what is asked. A
   * world's own witness is held to this before it is shown: a path
   * condition says which arguments take the world's path only as far as
   * every step of the world is the run's.
   */
  confirms(lambda: Lambda, argument: string, shows: (shown: Shown) => boolean): boolean;
}

/** No run is made, so nothing is an example. */
export const noExamples: ExampleSearch = { find: () => null, confirms: () => false };

/**
 * A search for examples over the grid, the program's boundaries first among
 * equals: small integers nearest zero first, so the example reads as one a
 * person would try. Each function is run once per argument, lazily, and the
 * runs are kept for the next finding of the same function.
 */
export function exampleSearch(program: Expression, steps: number = EXAMPLE_STEPS): ExampleSearch {
  const runs = new Map<Lambda, Map<string, Shown | null>>();
  /** The steps each function's runs have left (SEARCH_STEPS). */
  const left = new Map<Lambda, number>();
  /** What the function's run on one argument shows; undefined where it cannot be run at all. */
  const runOn = (lambda: Lambda, argument: string): Shown | null | undefined => {
    const known = runs.get(lambda) ?? new Map<string, Shown | null>();
    runs.set(lambda, known);
    if (known.has(argument)) return known.get(argument) ?? null;
    const call = checkedCallOf(program, lambda, argument);
    if (call === null) return undefined;
    const remaining = left.get(lambda) ?? SEARCH_STEPS;
    const budget = Math.min(
      remaining,
      farInteger.test(argument) ? Math.min(steps, FAR_EXAMPLE_STEPS) : steps,
    );
    const result = boundedRun(call.program, budget);
    // A run given up for its size is charged its whole budget.
    left.set(lambda, remaining - (result?.snapshot.steps ?? budget));
    const shown = result === null ? null : shownBy(result, call.obligation);
    known.set(argument, shown);
    return shown;
  };
  // A search never throws and never runs away: without an example the
  // finding stands as a "may" (no example found).
  return {
    find: (lambda, shows) => {
      try {
        for (const argument of candidates(program, lambda)) {
          const shown = runOn(lambda, argument);
          if (shown === undefined) return null;
          if (shown !== null && shows(shown)) return argument;
          if ((left.get(lambda) ?? SEARCH_STEPS) <= 0) return null;
        }
        return null;
      } catch {
        return null;
      }
    },
    confirms: (lambda, argument, shows) => {
      try {
        const shown = runOn(lambda, argument);
        return shown !== null && shown !== undefined && shows(shown);
      } catch {
        return false;
      }
    },
  };
}

function candidates(program: Expression, lambda: Lambda): string[] {
  const all = [...new Set([...GRID_ARGUMENTS, ...boundaryValues(program, lambda.parameter)])];
  const size = (argument: string): bigint | null => {
    if (!/^-?\d+$/.test(argument)) return null;
    const value = BigInt(argument);
    return value < 0n ? -value : value;
  };
  // Integers nearest zero first, a positive one before its negative; then the tuples as listed.
  return all
    .map((argument, index) => ({ argument, index, size: size(argument) }))
    .sort((left, right) => {
      if (left.size === null || right.size === null) {
        return left.size === right.size ? left.index - right.index : left.size === null ? 1 : -1;
      }
      if (left.size !== right.size) return left.size < right.size ? -1 : 1;
      return left.argument.startsWith("-") === right.argument.startsWith("-")
        ? 0
        : left.argument.startsWith("-")
          ? 1
          : -1;
    })
    .map(({ argument }) => argument);
}
