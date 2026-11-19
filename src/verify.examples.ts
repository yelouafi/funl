/*
 * Runs of a declared function on concrete arguments, in its checked form:
 * what the grid oracle holds a "proved" to (src/testing/grid.oracle.ts), and where
 * verify looks for an example of a finding whose world gave none
 * (docs/verify.md, "An example for every finding").
 *
 * A world's path condition can be one no argument satisfies: the facts keep
 * only bounds of a product, so `y := x * x; y < 0` is a world. A finding from
 * such a world is a sound "may", but nothing shows it. And a witness the
 * solver does draw is the path condition's word only: where a step of the
 * world is not the run's (a call taken by a declaration the callee breaks),
 * the argument runs another way. So an example is always a run. A world's
 * witness is run on the ordinary machine and shown only if that run shows
 * the finding; otherwise the function is run over a bounded grid of
 * arguments, and the first run that shows the finding is its example. With
 * none, the finding is unconfirmed. A function that cannot be run this way
 * (one not defined at top level, a function type) has no example.
 *
 * How a call ends (stuck, with an error, or with results) is read from the
 * call as the program would run it, with no check added (`endingOf`). The
 * checked form `matches; check<fx>{ rest }` is verify's reading, and its
 * check changes how a run ends: it errors on a count before a parameter's
 * type reaches its own error, it stops a sibling alternative whose body
 * would break a check, and it puts the body inside a search that may not
 * bind what the matches made. So the checked run is used only for what the
 * plain one cannot say: the body's count in one alternative of the matches,
 * and whether the matches rejected the argument (`shownOn`).
 *
 * This module does not depend on verify: verify uses it.
 */
import { bodySpine, checkedBody, parameterPattern, subexpressions } from "./ast.ts";
import type { Expression, Pattern } from "./ast.ts";
import { Machine } from "./machine.ts";
import type { BranchSnapshot, MachineSnapshot, RunResult } from "./machine.ts";
import { charText } from "./lexer.ts";
import { parse } from "./parser.ts";
import type { Lambda } from "./runtime.ts";
import type { SourceRange } from "./source.ts";

const integers = Array.from({ length: 14 }, (_, index) => String(index - 4));
const few = ["-2", "0", "1", "3"];
/** Past any small constant a program compares with, and past 32 and 64 bits. */
const far = ["-1000000000000", "-1000", "-100", "-17", "17", "100", "1000", "1000000000000"];
/**
 * Integers from -4 to 9, some far from zero, and small tuples of them, one
 * nested, then a character, strings (tuples of characters), and tuples
 * that mix strings with other kinds. The program's own boundaries are added
 * to these (boundaryValues).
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
  "'a'",
  '"ab"',
  // Strings and tuples mixing kinds, for parameters of unknown length.
  '"abc"',
  "('a', 1)",
  '("a", "")',
  '("ab", "c")',
  '("ab", 1)',
];

/**
 * Arguments at the program's own boundaries: each integer it writes, the
 * one below and the one above (a function that compares with 100 changes at
 * 100, not near zero), and each character it writes. For a parameter that is a tuple pattern, tuples of
 * that length instead: a boundary value in every position, and in each
 * position with zeros around it.
 */
export function boundaryValues(program: Expression, parameter: Pattern | undefined): string[] {
  const literals = new Set<bigint>();
  const characters = new Set<string>();
  const visit = (node: Expression): void => {
    if (node.kind === "integer") literals.add(node.value);
    if (node.kind === "char") characters.add(node.value);
    for (const part of subexpressions(node)) visit(part);
  };
  visit(program);
  const around = new Set<bigint>();
  for (const literal of literals) {
    for (const value of [literal - 1n, literal, literal + 1n]) around.add(value);
  }
  const values = [
    ...[...around].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0)).map(String),
    ...[...characters].map(charText),
  ];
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
 * match still waits (stuckInMatches).
 */
export function stuckInBody(snapshot: MachineSnapshot, obligation: Expression): string | null {
  for (const { call, check, matched } of checkedCalls(snapshot, obligation)) {
    // Stuck on the checked form's own count is that form's: countsBy reads it.
    if (call.status !== "stuck" || !matched || checkBroke(call, check)) continue;
    return waitingIn(check.snapshot.branches).join(" ") || "Its check waits.";
  }
  return null;
}

/**
 * For a stuck run of a checked call: what waits, when the call is stuck
 * while a parameter's match still waits (`x: nat` on a tuple, with `nat`
 * an untyped function that compares). The type is run where the call is,
 * so the call is stuck, as it is when a callee run inline gets stuck. Null
 * when the matches are done (stuckInBody) or the run is not stuck.
 *
 * A run has no held check (WorldOutcome.checkHeld): where the function's
 * own check ends with a wrong count while a match waits, that is the
 * checked form's, not the call's, and is read apart (stuckBehindCheck).
 */
export function stuckInMatches(snapshot: MachineSnapshot, obligation: Expression): string | null {
  const body = new Set(
    checkedCalls(snapshot, obligation).flatMap(({ call, matched }) => (matched ? [call] : [])),
  );
  const ownCheckBroke = new Set(
    checkedCalls(snapshot, obligation).flatMap(({ call, check }) =>
      checkBroke(call, check) ? [call] : [],
    ),
  );
  for (const call of callBranches(snapshot)) {
    if (call.status !== "stuck" || body.has(call) || ownCheckBroke.has(call)) continue;
    const waits = call.work.flatMap((work) => {
      const search = call.searches?.find((found) => found.taskId === work.id);
      const inner = search === undefined ? [] : waitingIn(search.snapshot.branches);
      if (inner.length > 0) return inner;
      return work.waiting === null ? [] : [work.waiting.message];
    });
    return waits.join(" ") || "Its parameter's matches wait.";
  }
  return null;
}

/**
 * For a stuck run of a checked call: whether the function's own check saw
 * results while a parameter's match still waits, and is stuck on their
 * count, on an argument the parameter neither takes nor rejects (`x: nat`
 * on a tuple). That check is verify's: a run has none, and each of the
 * body's results waits on the matches there, so the run is stuck in them.
 * (With no result the check's count is the run's: it fails, a call with
 * none.)
 */
export function stuckBehindCheck(snapshot: MachineSnapshot, obligation: Expression): boolean {
  return checkedCalls(snapshot, obligation).some(
    ({ call, check, matched }) =>
      checkBroke(call, check) &&
      !matched &&
      check.snapshot.branches.some((branch) => branch.status === "succeeded"),
  );
}

/**
 * The first check stuck on its count in a run of the injected call, by its
 * message (the program's own searches around the call are not the call's);
 * null when none is.
 */
export function brokenCheckInCall(snapshot: MachineSnapshot): string | null {
  return brokenCheckOf(callBranches(snapshot));
}

/**
 * The first check stuck on its count under these branches, by its
 * message, down through the searches of the stuck ones; null when none is.
 */
function brokenCheckOf(branches: readonly BranchSnapshot[]): string | null {
  for (const branch of branches) {
    if (branch.status !== "stuck") continue;
    for (const work of branch.work) {
      if (work.waiting?.reason === "broken") return work.waiting.message;
    }
    const inner = brokenCheckOf(
      (branch.searches ?? []).flatMap((search) => search.snapshot.branches),
    );
    if (inner !== null) return inner;
  }
  return null;
}

/**
 * The message of the checked form's own check where it is stuck on its
 * count in a run of the injected call; null where it is not.
 */
export function ownCheckBroken(snapshot: MachineSnapshot, obligation: Expression): string | null {
  for (const { call, check } of checkedCalls(snapshot, obligation)) {
    const work = call.work.find((found) => found.id === check.taskId);
    if (work?.waiting?.reason === "broken") return work.waiting.message;
  }
  return null;
}

/** Whether the function's own check, in the checked form, is stuck on its count. */
function checkBroke(call: BranchSnapshot, check: SearchSnapshot): boolean {
  return call.work.some((work) => work.id === check.taskId && work.waiting?.reason === "broken");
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
  return callBranches(snapshot).flatMap((call) => {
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

/**
 * Where the `all` of an injected call says it is: nowhere in any source,
 * so no search of the program's own is taken for it (a top-level `one{ … }`
 * that errors before the call starts is not the call).
 */
const CALL_SOURCE: SourceRange = { start: -1, end: -1 };

/**
 * The branches that run the injected call: those of its `all`, known by
 * its mark. None where the run never started it.
 */
function callBranches(snapshot: MachineSnapshot): BranchSnapshot[] {
  return snapshot.branches.flatMap((branch) =>
    (branch.searches ?? [])
      .filter(
        (search) =>
          search.kind === "all" &&
          search.source?.start === CALL_SOURCE.start &&
          search.source.end === CALL_SOURCE.end,
      )
      .flatMap((search) => search.snapshot.branches),
  );
}

/** Why the stuck branches wait, down through the searches that wait with them. */
function waitingIn(branches: readonly BranchSnapshot[]): string[] {
  return waitingWorkIn(branches).map((work) => work.message);
}

/** The work the stuck branches wait on, down through the searches that wait with them. */
function waitingWorkIn(
  branches: readonly BranchSnapshot[],
): { readonly message: string; readonly source: SourceRange | null }[] {
  return branches
    .filter((branch) => branch.status === "stuck")
    .flatMap((branch) => {
      const inner = waitingWorkIn(
        (branch.searches ?? []).flatMap((search) => search.snapshot.branches),
      );
      if (inner.length > 0) return inner;
      return branch.work.flatMap((work) =>
        work.waiting === null ? [] : [{ message: work.waiting.message, source: work.source }],
      );
    });
}

/**
 * Where the stuck branches wait, each piece of work with what it waits
 * inside (`StuckAt`): the work a branch waits on directly, and the work the
 * searches it runs wait on, each.
 */
function stuckAtIn(
  branches: readonly BranchSnapshot[],
  around: readonly (SourceRange | null)[] = [],
): StuckAt[] {
  return branches
    .filter((branch) => branch.status === "stuck")
    .flatMap((branch) => {
      // A for's result waits for its rounds' bodies: work of those rounds
      // runs inside that for. Work beside it does not.
      const fors = branch.work.filter((work) => work.waiting !== null && work.owns.length > 0);
      const inside = (work: BranchSnapshot["work"][number]): (SourceRange | null)[] => [
        ...around,
        ...fors
          .filter((owner) => owner.owns.some((round) => work.rounds.includes(round)))
          .map((owner) => owner.source),
      ];
      // A search that waits where its own branches do is read through them.
      const inner = (branch.searches ?? []).map((search) => {
        const task = branch.work.find((work) => work.id === search.taskId);
        const base = task === undefined ? [...around] : inside(task);
        return {
          taskId: search.taskId,
          at: stuckAtIn(search.snapshot.branches, [...base, search.source]),
        };
      });
      const direct = branch.work.filter(
        (work) =>
          work.waiting !== null &&
          !inner.some((search) => search.taskId === work.id && search.at.length > 0),
      );
      return [
        ...direct.map((work) => ({ source: work.source, inside: inside(work) })),
        ...inner.flatMap((search) => search.at),
      ];
    });
}

/**
 * Where a run waits: the work's source, and the sources of what it runs
 * inside (the searches around it, and the fors whose rounds it belongs
 * to), so a finding about a for confirms only a run that waits inside that
 * for, not in a helper it calls that is also called elsewhere.
 */
export interface StuckAt {
  readonly source: SourceRange | null;
  readonly inside: readonly (SourceRange | null)[];
}

/**
 * What a run of a call shows of the function, as a finding would say it: it
 * is stuck, in the body or in the parameter's matches (a check with the
 * wrong count there among the reasons), or the body gave this many results. Null when the run shows nothing: it was cut short, the
 * parameter's matches rejected the argument, or the program never got to
 * the call.
 */
export type Shown =
  | {
      readonly kind: "stuck";
      /**
       * Where the work the call waits on is written, where the call's own
       * run says (`shownOn`): a function may get stuck in several places,
       * and a call is an example of the one it is stuck in.
       */
      readonly at: readonly StuckAt[];
    }
  | { readonly kind: "count"; readonly results: number };

/**
 * How a call ends as the program runs it, read from a run of `plainCallOf`:
 * stuck, or with this many results in all, over every
 * alternative of the parameter's matches. Null when the run does not say:
 * it was cut short (by the step budget or the machine's nesting limit), or
 * the program never got to the call.
 */
export type Ending =
  | {
      readonly kind: "stuck";
      readonly waits: string;
      /** Where each piece of work it waits on is written. */
      readonly at: readonly StuckAt[];
    }
  | { readonly kind: "results"; readonly total: number };

export function endingOf(result: RunResult): Ending | null {
  if (result.status === "limited") return null;
  const calls = callBranches(result.snapshot);
  // The only error is the machine's nesting limit, which cut the run short.
  if (calls.some((call) => call.status === "error")) return null;
  if (calls.some((call) => call.status === "stuck")) {
    return {
      kind: "stuck",
      waits: waitingWorkIn(calls)
        .map((work) => work.message)
        .join(" "),
      at: stuckAtIn(calls),
    };
  }
  if (calls.length === 0) return null;
  if (!calls.every((call) => call.status === "succeeded" || call.status === "failed")) return null;
  return { kind: "results", total: calls.filter((call) => call.status === "succeeded").length };
}

/**
 * What a call shows of the function, from its two runs. The plain run says
 * how the call ends, and nothing else does: a stuck call is one the
 * program's own run leaves stuck. Where the plain run ends
 * with results, the checked run says how many the body gave in one
 * alternative of the matches (the plain run's total is the sum over them,
 * and none at all is also what a rejected argument gives). The matches
 * may choose, and then the call shows one count per alternative: all of
 * them, since the one that breaks the effect need not be the first (`t(n) :=
 * (0 | 1)` with a body that gives one result on 0 and two on 1). A
 * count is shown only if the plain run has that many results to show for
 * it. `counts` is asked for only then (`countsBy`).
 */
export function shownOn(ending: Ending | null, counts: () => readonly number[]): Shown[] {
  if (ending === null) return [];
  switch (ending.kind) {
    case "stuck":
      return [{ kind: "stuck", at: ending.at }];
    case "results":
      return [...new Set(counts())]
        .filter((results) => results <= ending.total)
        .map((results) => ({ kind: "count", results }));
  }
}

/**
 * The body's count in each alternative of the matches whose check ended
 * counting, in a run of the checked call, and whose matches were done by
 * then. A count beside matches that were not done is no call's: they may
 * go on to reject the argument (the plain run's "no result" is then a
 * rejection, not a body with none), or never finish, and what a call does
 * then is not the checked form's to say.
 */
export function countsBy(result: RunResult, obligation: Expression): number[] {
  if (result.status === "limited") return [];
  return checkedCalls(result.snapshot, obligation).flatMap(({ check, matched }) => {
    if (!matched) return [];
    const inner = check.snapshot.branches;
    return inner.every((branch) => branch.status === "succeeded" || branch.status === "failed")
      ? [inner.filter((branch) => branch.status === "succeeded").length]
      : [];
  });
}

/**
 * The program with `all{ lambda[argument] }` at its end, the lambda's body
 * in its checked form, and the `check<fx>` of that form. Null when the
 * function is not one the program defines at top level (`name := lambda`):
 * only there is every name it captures in scope at the end of the program,
 * and bound as the program binds it.
 */
export function checkedCallOf(
  program: Expression,
  lambda: Lambda,
  argument: string,
): { readonly program: Expression; readonly obligation: Expression } | null {
  const checked = checkedBody(lambda);
  if (checked === null) return null;
  const call = callAtEnd(program, lambda, { ...lambda, body: checked.body }, argument);
  return call === null ? null : { program: call, obligation: checked.check };
}

/**
 * The program with `all{ lambda[argument] }` at its end, the function as it
 * is written: the call as the program would run it. Null where
 * `checkedCallOf` is.
 */
export function plainCallOf(
  program: Expression,
  lambda: Lambda,
  argument: string,
): Expression | null {
  return callAtEnd(program, lambda, lambda, argument);
}

/**
 * A name no source can write (the parser's own made-up names start with a
 * quote too), for the closure an injected call calls.
 */
const CALLEE_NAME = "'called";

/**
 * The program with `all{ 'called[argument] }` at its end, where it defines
 * `lambda` at top level, with `'called := callee` right after that
 * definition. The closure called is so made where the function's own is,
 * and captures what it captures: made at the end, it would capture what a
 * later binding there shadows (`k := 1; f := …k…; exists k { k = 0; … }`
 * would run the function with k = 0), and the function's own name may be
 * shadowed there as well. The alias is declared around the whole program.
 */
function callAtEnd(
  program: Expression,
  lambda: Lambda,
  callee: Lambda,
  argument: string,
): Expression | null {
  if (!definedAtTopLevel(program, lambda)) return null;
  const alias: Expression & { readonly kind: "variable" } = { kind: "variable", name: CALLEE_NAME };
  // The parser writes the call, so the argument is read as source is.
  const call = withCallee(parse(`all{((q: any) => q)[${argument}]}`), alias);
  if (call === null) return null;
  const atEnd = (node: Expression): Expression => {
    switch (node.kind) {
      case "exists":
        return { ...node, body: atEnd(node.body) };
      case "sequence": {
        const { first } = node;
        const defines =
          first.kind === "equal" && first.left.kind === "variable" && first.right === lambda;
        const second = atEnd(node.second);
        return {
          ...node,
          second: defines
            ? { kind: "sequence", first: { kind: "equal", left: alias, right: callee }, second }
            : second,
        };
      }
      default:
        // The program's last expression is run before the call: it may
        // bind what the function captures (`exists c { f := …c…; c = 0
        // }`), and a call made without it is not the program's. Where it
        // has no result, no branch is left to call in, and the run shows
        // nothing: what it bound before failing may matter all the same.
        return { kind: "sequence", first: node, second: call };
    }
  };
  return { kind: "exists", name: CALLEE_NAME, body: atEnd(program) };
}

/** `all{ placeholder[argument] }` as parsed, calling `callee` instead. */
function withCallee(
  node: Expression,
  callee: Expression & { readonly kind: "variable" },
): Expression | null {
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
      if (node.body.kind === "apply") {
        return { ...node, source: CALL_SOURCE, body: { ...node.body, callee } };
      }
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
  const runs = new Map<Lambda, Map<string, readonly Shown[]>>();
  /** The steps each function's runs have left (SEARCH_STEPS). */
  const left = new Map<Lambda, number>();
  /** All that the function's call on one argument shows; undefined where it cannot be run at all. */
  const runOn = (lambda: Lambda, argument: string): readonly Shown[] | undefined => {
    const known = runs.get(lambda) ?? new Map<string, readonly Shown[]>();
    runs.set(lambda, known);
    const before = known.get(argument);
    if (before !== undefined) return before;
    const call = checkedCallOf(program, lambda, argument);
    const plain = plainCallOf(program, lambda, argument);
    if (call === null || plain === null) return undefined;
    /** One run, within what the function's runs have left; a run given up for its size is charged its whole budget. */
    const run = (callProgram: Expression): RunResult | null => {
      const remaining = left.get(lambda) ?? SEARCH_STEPS;
      const budget = Math.max(
        0,
        Math.min(remaining, farInteger.test(argument) ? Math.min(steps, FAR_EXAMPLE_STEPS) : steps),
      );
      const result = boundedRun(callProgram, budget);
      left.set(lambda, remaining - (result?.snapshot.steps ?? budget));
      return result;
    };
    const ended = run(plain);
    const shown = shownOn(ended === null ? null : endingOf(ended), () => {
      const result = run(call.program);
      return result === null ? [] : countsBy(result, call.obligation);
    });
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
          if (shown.some(shows)) return argument;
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
        return shown !== undefined && shown.some(shows);
      } catch {
        return false;
      }
    },
  };
}

function candidates(program: Expression, lambda: Lambda): string[] {
  const all = [
    ...new Set([
      ...typeArguments(lambda),
      ...GRID_ARGUMENTS,
      ...boundaryValues(program, parameterPattern(lambda)),
    ]),
  ];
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

/**
 * Arguments for a parameter with parts annotated `: type`: `int` or `tuple`
 * there, and `0` or `()` elsewhere, so that a call to the type can reject
 * its argument (`f[int, ()]`). The grid holds no function, and a type is
 * one. Only for a single type, or a tuple pattern of up to 3 parts.
 */
function typeArguments(lambda: Lambda): string[] {
  const parameter = parameterPattern(lambda);
  const items = parameter.kind === "tuple" ? parameter.items : [parameter];
  if (items.length > 3) return [];
  const { matches } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  const typed = new Set<string>();
  for (const match of matches) {
    const check = match.kind === "equal" ? match.right : match;
    if (
      check.kind === "apply" &&
      check.typeCheck === true &&
      check.callee.kind === "builtin" &&
      check.callee.name === "type" &&
      check.argument.kind === "variable"
    ) {
      typed.add(check.argument.name);
    }
  }
  const choices = items.map((item) =>
    item.kind !== "tuple" && typed.has(item.name) ? ["int", "tuple"] : ["0", "()"],
  );
  if (!items.some((item) => item.kind !== "tuple" && typed.has(item.name))) return [];
  const combinations = choices.reduce<string[][]>(
    (partial, options) => partial.flatMap((prefix) => options.map((option) => [...prefix, option])),
    [[]],
  );
  return combinations.map((parts) =>
    parameter.kind === "tuple"
      ? `(${parts.join(", ")}${parts.length === 1 ? "," : ""})`
      : parts.join(""),
  );
}
