/*
 * A verification as the machine holds it, read for verify (src/verify.ts):
 * each branch of a `verify` search is a world, and this module says how a
 * world ended, what a stuck one waits on, and when a verification and the
 * assumption of a declared range end. The machine runs the searches; nothing
 * here changes one (docs/verify-machine.md).
 */
import { checkedBody } from "./ast.ts";
import { reachesUnknown } from "./declaration.ts";
import { codeSnippet } from "./describe.ts";
import type { AbandonCause, Branch, BranchStatus, SearchState, Task } from "./machine.state.ts";
import type { Blocker, Lambda, SearchRequest, Transition, Value } from "./runtime.ts";
import type { SourceRange } from "./source.ts";
import { answerImporter, formatValue } from "./store.ts";
import type { Store } from "./store.ts";
import { trustsOpenResult, witness } from "./world.ts";
import type { World } from "./world.ts";

/** One world of a verification, as it stands. */
export interface WorldOutcome {
  readonly id: string;
  readonly status: BranchStatus;
  readonly dropped: Branch["dropped"];
  /** For an abandoned world: a budget ran out, or verify does not model a step. */
  readonly abandonedFor: AbandonCause | null;
  readonly diagnostic: string | null;
  /** The path condition, in the order assumed. */
  readonly assumptions: readonly string[];
  /** An argument the path condition allows, as source; null when none was found. */
  readonly witness: string | null;
  /** What the world assumes, for drawing more witnesses from it; null outside a verification. */
  readonly world: World | null;
  /**
   * Whether the parameter's matches made a choice on the way here, as a
   * type `(n => (n | n))` does. The effect is checked for each alternative
   * on its own, so a call's count is the sum over the worlds of its argument.
   */
  readonly forked: boolean;
  /** The function terms whose declarations the world took for granted at a call. */
  readonly relies: readonly Lambda[];
  /**
   * Whether the world took the result of an unknown function behind a
   * function type for a known value though the type allows a tuple or a
   * function, which may hold unknowns (see trustsOpenResult).
   */
  readonly trustsOpenResult: boolean;
  /**
   * The function's `check<fx>`, once the world reached it: how many results
   * its body gave, and whether it could finish counting them. Null for a
   * world that stopped in the parameter's matches, which is not a call.
   */
  readonly check: {
    readonly finished: boolean;
    readonly results: number;
    /** Where each alternative without a result failed. */
    readonly failures: readonly (SourceRange | null)[];
    /** The alternative each result came from. */
    readonly successes: readonly (SourceRange | null)[];
    /**
     * Whether a result holds an unknown (or a function capturing one). A
     * caller that took the call by declaration would take it as a known value.
     */
    readonly open: boolean;
  } | null;
  /** The check inside the world that broke, with its message; null when none did. */
  readonly broken: { readonly message: string; readonly source: SourceRange | null } | null;
  /**
   * For a world that ended in an error: whether the function's own check
   * gave it (a wrong count, or a check that broke inside the body), or the
   * parameter's matches did (a check that broke inside a type).
   */
  readonly errorIn: "check" | "matches" | null;
  /**
   * Whether the parameter's matches are done, so only the check is left. A
   * world stuck with a match still waiting, as `x: nat` waits on a tuple, is
   * an argument the parameter neither takes nor rejects: not the body's doing.
   */
  readonly matched: boolean;
  /**
   * Whether the check has ended, with a wrong count or a broken check
   * inside, and is held back because a parameter's match is not done (the
   * machine does not end the world on it). A run on such an argument has
   * no check to end it: it fails, errors or is stuck, and is not a call.
   */
  readonly checkHeld: boolean;
  /** For a stuck world: the work that waits, and why. */
  readonly waiting: readonly Waiting[];
}

/** One piece of work a stuck world waits on. */
export interface Waiting {
  readonly message: string;
  readonly source: SourceRange | null;
  readonly reason: Blocker["reason"];
  /** The work is a call taken by declaration, or its range: verify's own waiting, not a run's. */
  readonly declared: boolean;
}

/** One verification a run started: the function term, and its worlds so far. */
export interface Verification {
  readonly lambda: Lambda;
  /** Whether it ended: every world finished, was discharged or was abandoned. */
  readonly ended: boolean;
  readonly worlds: readonly WorldOutcome[];
}

/**
 * A fork copies its branch's searches, verifications included. A copy that
 * found the same as one already reported is the same verification, known by
 * the request they share, and is reported once; copies that differ, as when
 * the branches bind a capture differently, are each reported.
 */
export function verificationsIn(
  state: SearchState,
  seen: Map<SearchRequest, (readonly WorldOutcome[])[]> = new Map(),
): Verification[] {
  const found: Verification[] = [];
  for (const branch of state.branches) {
    for (const entry of branch.searches.values()) {
      if (entry.request.kind !== "verify") {
        found.push(...verificationsIn(entry.state, seen));
        continue;
      }
      const { lambda } = entry.request;
      const worlds = entry.state.branches.map((world) => worldOutcome(lambda, world));
      const reported = seen.get(entry.request) ?? [];
      if (reported.some((other) => foundTheSame(other, worlds))) continue;
      seen.set(entry.request, [...reported, worlds]);
      found.push({ lambda, ended: entry.decidedAt !== null, worlds });
    }
  }
  return found;
}

/** Whether two copies of a verification have the same worlds, ended the same way. */
function foundTheSame(left: readonly WorldOutcome[], right: readonly WorldOutcome[]): boolean {
  return (
    left.length === right.length &&
    left.every((world, index) => {
      const other = right[index];
      return (
        other !== undefined &&
        world.id === other.id &&
        world.status === other.status &&
        world.check?.results === other.check?.results &&
        world.assumptions.length === other.assumptions.length &&
        world.assumptions.every((assumption, at) => assumption === other.assumptions[at])
      );
    })
  );
}

function worldOutcome(lambda: Lambda, world: Branch): WorldOutcome {
  const obligation = checkedBody(lambda)?.check;
  const [checkTask, check] = [...world.searches].find(
    ([, entry]) =>
      entry.request.kind === "check" &&
      obligation !== undefined &&
      entry.request.body === obligation.body,
  ) ?? [undefined, undefined];
  const inner = check?.state.branches ?? [];
  const broken = firstBroken(world);
  const beside = world.work.filter((task) => task.id !== checkTask);
  const checkHolder = world.work.find((task) => task.id === checkTask);
  const checkHeld =
    checkHolder !== undefined &&
    checkHolder.waiting !== null &&
    beside.length > 0 &&
    inner.length > 0 &&
    inner.every((branch) => branch.status !== "running" && branch.status !== "stuck");
  return {
    id: world.id,
    status: world.status,
    dropped: world.dropped,
    abandonedFor: world.abandonedFor,
    diagnostic: world.diagnostic,
    assumptions: world.store.world?.current.assumed ?? [],
    witness: world.store.world === null ? null : witness(world.store.world.current),
    world: world.store.world?.current ?? null,
    forked: world.choices.some((choice) => choice.assumption !== true),
    relies: [...(world.store.world?.current.relies ?? [])],
    trustsOpenResult:
      world.store.world !== null &&
      world.dropped !== "discharged" &&
      trustsOpenResult(world.store.world.current),
    check:
      check === undefined
        ? null
        : {
            finished: inner.every(
              (branch) => branch.status === "succeeded" || branch.status === "failed",
            ),
            results: inner.filter((branch) => branch.status === "succeeded").length,
            failures: inner
              .filter((branch) => branch.status === "failed")
              .map((branch) => branch.lastStep?.source ?? null),
            successes: inner
              .filter((branch) => branch.status === "succeeded")
              .map((branch) => branch.choices.at(-1)?.source ?? null),
            open: inner.some(
              (branch) =>
                branch.status === "succeeded" && reachesUnknown(branch.store, branch.output),
            ),
          },
    broken:
      broken === null
        ? null
        : {
            message: broken.diagnostic ?? "A check broke.",
            source: broken.lastStep?.source ?? null,
          },
    errorIn:
      world.status !== "error"
        ? null
        : errorTask(world) === checkTask && checkTask !== undefined
          ? "check"
          : "matches",
    matched: beside.length === 0,
    checkHeld,
    // What a held check waits on is the matches: its own wait says nothing more.
    waiting: world.status === "stuck" ? waitingWork(world, checkHeld ? beside : world.work) : [],
  };
}

/**
 * The task of an errored branch that the error came from: the one whose
 * search holds the branch that broke, or else the one whose step ended the
 * branch.
 */
function errorTask(branch: Branch): number | null {
  for (const [task, entry] of branch.searches) {
    if (entry.state.branches.some((inner) => firstBroken(inner) !== null)) return task;
  }
  return branch.lastStep?.taskId ?? null;
}

/** The innermost branch with an error under a branch: where a check broke. */
function firstBroken(branch: Branch): Branch | null {
  for (const entry of branch.searches.values()) {
    for (const inner of entry.state.branches) {
      const found = firstBroken(inner);
      if (found !== null) return found;
    }
  }
  return branch.status === "error" ? branch : null;
}

/** The work a stuck branch waits on, down through the searches that wait with it. */
function waitingWork(branch: Branch, tasks: readonly Task[] = branch.work): Waiting[] {
  const found: Waiting[] = [];
  for (const task of tasks) {
    if (task.waiting === null) continue;
    const declared =
      task.operation.kind === "opaque" ||
      task.operation.kind === "assume" ||
      (task.operation.kind === "apply" && task.operation.late === true);
    const entry = branch.searches.get(task.id);
    const inner =
      task.waiting.blocker.reason === "search" && entry !== undefined
        ? entry.state.branches
            .filter((child) => child.status === "stuck")
            .flatMap((child) => waitingWork(child))
        : [];
    if (inner.length > 0) {
      found.push(...inner.map((work) => (declared ? { ...work, declared } : work)));
    } else {
      const { message, reason } = task.waiting.blocker;
      found.push({ message, source: task.source, reason, declared });
    }
  }
  return found;
}

/**
 * A verification ends when no world can run. It gives the program nothing:
 * what its worlds found is read from them (Machine.verifications). A stuck
 * world may only be waiting for a definition later in the program, so the
 * verification waits with it.
 */
export function verifiedInto(
  state: SearchState,
): Extract<Transition, { kind: "progress" | "blocked" }> {
  if (state.branches.some((branch) => branch.status === "stuck")) {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "verify waits: one of its worlds is blocked.",
      },
    };
  }
  const worlds = state.branches.filter((branch) => branch.dropped !== "discharged").length;
  return {
    kind: "progress",
    message: `Verification ends: ${worlds} ${worlds === 1 ? "world" : "worlds"}.`,
    operations: [],
  };
}

/** Whether a stuck branch waits on something no binding can supply, here or in a search it runs. */
function waitsForever(branch: Branch): boolean {
  return waitingWork(branch).some((work) => work.reason === "unsupported");
}

/**
 * A declared range, run on the unknown result of a call taken by
 * declaration. The call returned, so its body's own match of the result
 * against the range succeeded: the result is one the range accepts, and what
 * the range's checks ask of it holds here. Where the range has no result for
 * this world's result (it fails, or is stuck for good, as `n >= 0` on a
 * result that is not an integer), no finished run of the callee returned it,
 * and the world is discharged. A range with several results, or one that
 * still waits, is not modelled.
 */
export function assumedInto(
  state: SearchState,
  store: Store,
  request: Extract<SearchRequest, { kind: "assume" }>,
  destination: Value,
): Extract<Transition, { kind: "progress" | "blocked" | "discharge" | "unmodelled" }> {
  // A range is written as a type, and its match is that type applied to the result.
  const { body } = request;
  const range = codeSnippet(body.kind === "apply" && body.typeCheck === true ? body.callee : body);
  const stuck = state.branches.filter((branch) => branch.status === "stuck");
  if (stuck.length > 0) {
    if (stuck.every(waitsForever)) {
      return {
        kind: "discharge",
        message: `the range ${range} cannot accept this result: its check never finishes on it.`,
        declaration: `${request.callee}'s declared range`,
      };
    }
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "A declared range waits: an inner branch is blocked.",
      },
    };
  }
  const successes = state.branches.filter((branch) => branch.status === "succeeded");
  const [winner, ...others] = successes;
  if (winner === undefined) {
    return {
      kind: "discharge",
      message: `the range ${range} rejects this result.`,
      declaration: `${request.callee}'s declared range`,
    };
  }
  if (others.length > 0) {
    return {
      kind: "unmodelled",
      message: `Verify does not model a declared range with several results (${range}).`,
    };
  }
  const value = answerImporter(winner.store, store).importValue(winner.output);
  return {
    kind: "progress",
    message: `The range accepts the unknown result under this world's assumptions, giving ${formatValue(winner.store, winner.output)}.`,
    operations: [{ kind: "unify", left: destination, right: value }],
  };
}
