/*
 * A verification as the machine holds it, read for verify (src/verify.ts):
 * each branch of a `verify` search is a world, and this module says how a
 * world ended, what a stuck one waits on, and when a verification and the
 * assumption of a declared range end. The machine runs the searches; nothing
 * here changes one (docs/verify.md).
 */
import { checkedBody } from "./ast.ts";
import { reachesUnknown } from "./declaration.ts";
import { codeSnippet } from "./describe.ts";
import type { AbandonCause, Branch, BranchStatus, SearchState, Task } from "./machine.state.ts";
import type {
  Blocker,
  Call,
  CallChain,
  Lambda,
  SearchRequest,
  Transition,
  Value,
} from "./runtime.ts";
import type { SourceRange } from "./source.ts";
import { answerImporter, inspect, formatValue } from "./store.ts";
import type { Store } from "./store.ts";
import type { World } from "./world.state.ts";
import { witness } from "./world.witnesses.ts";
import { trustsOpenResult } from "./world.ts";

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
   * Whether the world summarises a tuple of unknown length (World.summarised):
   * it may describe no argument, so a finding from it stands only with a
   * concrete example (src/verify.ts).
   */
  readonly summarised: boolean;
  /**
   * Whether the world took a call to an unknown function of the argument
   * that `type` holds of as <decides> (World.typeResults): its path speaks
   * of a result no argument determines.
   */
  readonly callsType: boolean;
  /**
   * The function's `check<fx>`, once the world reached it: how many results
   * its body gave, and whether it could finish counting them. Null for a
   * world that stopped in the parameter's matches before the check began.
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
  /**
   * For a world that failed: whether the function's own check failed it (a
   * `check<decides>` or `<fails>` with no result), or the parameter's
   * matches did, which is then not a call.
   */
  readonly failedIn: "check" | "matches" | null;
  /**
   * Whether the parameter's matches are done, so only the check is left. A
   * world stuck with a match still waiting, as `x: nat` waits on a tuple
   * where `nat` is an untyped function, is stuck in the type, which is run
   * where the call is: a stuck world of the function all the same
   * (readWorlds in src/verify.ts).
   */
  readonly matched: boolean;
  /**
   * Whether the check has ended with a wrong count, and is held back
   * because a parameter's match is not done (the machine does not end the
   * world on it). A run on such an argument has no check to end it: it
   * fails or is stuck as the body leaves it, and only results that wait on
   * the matches are read from the world (heldEnding in src/verify.ts).
   */
  readonly checkHeld: boolean;
  /**
   * Whether the body has waited to bind an unknown the parameter's matches
   * made and the world never bound (`t(n: int) := exists y { y >= 0; y
   * }` gives `x: t` such a `y`, and the body's `x = 0` binds it). Only the
   * verification makes that wait: it runs the body inside the function's
   * `check<fx>`, a search, which may read the unknowns around it and not
   * bind them; a call runs the body beside the matches, in one branch, and
   * binds it. So whatever the world went on to do, stuck, failed or
   * counted, it did without a binding every call makes, and it says nothing
   * of a call (readWorlds in src/verify.ts).
   */
  readonly bindsAcrossCheck: boolean;
  /**
   * Whether the world ended (in any way: failed, discharged, stuck, or with
   * results) while some of verify's own approximations in it was
   * unresolved (pendingIn): what a run does past that work is not known,
   * so the world says nothing (readWorlds in src/verify.ts).
   */
  readonly unresolved: boolean;
  /**
   * Whether a step of the world read a cell the function captures while it
   * was unbound (WorldHolder.readsOpen): the verification runs once the
   * branch that made the function can step no more, so the program has not
   * bound it by then, and a call that reads it bound may go otherwise. The
   * world says nothing (readWorlds in src/verify.ts).
   */
  readonly readsOpenCapture: boolean;
  /** For a stuck world: the work that waits, and why. */
  readonly waiting: readonly Waiting[];
}

/** One piece of work a stuck world waits on. */
export interface Waiting {
  readonly message: string;
  readonly source: SourceRange | null;
  readonly reason: Blocker["reason"];
  /**
   * The work is a call taken by declaration, or its range, or a call to an
   * unknown type: verify's own waiting, not a run's.
   */
  readonly declared: boolean;
  /** Of those, a call to an unknown type (callToType in src/declaration.ts). */
  readonly typeCall: boolean;
  /**
   * The work is, or waits inside, a for checked per item kind (src/each.ts)
   * whose body waits: verify's own waiting, since a run over () does not.
   */
  readonly each: boolean;
  /**
   * Where a run that waits as this work says may wait: its own source, or,
   * for a for stuck for good on items of kinds whose rounds wait on
   * different things (alike), the places its rounds wait at.
   */
  readonly sites: readonly (SourceRange | null)[];
  /**
   * For work that stands for a for checked per item kind (its own generic
   * wait, or its rounds' work): the for's source, inside whose run a run's
   * wait at one of the sites must be (a helper the rounds call may also be
   * called from elsewhere). Null for any other work.
   */
  readonly inside: SourceRange | null;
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
 * found the same as one already reported, in every part of every world's
 * outcome, is the same verification, known by the request they share, and
 * is reported once; copies that differ in anything, as when the branches
 * bind a capture differently, are each reported.
 */
export function verificationsIn(
  state: SearchState,
  seen: Map<SearchRequest, (readonly WorldOutcome[])[]> = new Map(),
): Verification[] {
  const found: Verification[] = [];
  for (const branch of reached(state)) {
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

/**
 * The branches a search has run up to now. all and check run head-first
 * (nextBranch in src/machine.ts): an alternative behind one that is stuck or
 * broke a check has not run since its fork, so its copies of verifications
 * are what they were there, waiting on what the alternative would supply,
 * and say nothing of the run.
 */
function reached(state: SearchState): readonly Branch[] {
  if (state.kind !== "all" && state.kind !== "check") return state.branches;
  const first = state.branches.findIndex(
    (branch) =>
      branch.status !== "succeeded" && branch.status !== "failed" && branch.status !== "pruned",
  );
  return first === -1 ? state.branches : state.branches.slice(0, first + 1);
}

/**
 * Whether two copies of a verification have the same worlds, read the same
 * way. Everything a world's outcome says is compared, not a chosen few of
 * its fields: a copy may differ from another only in what the reading
 * rests on (with a capture bound differently by two branches, one copy's
 * body waited to bind what the matches made and the other's did not, and
 * both ended "failed"), and a field added to the outcome later is compared
 * without being named here.
 */
function foundTheSame(left: readonly WorldOutcome[], right: readonly WorldOutcome[]): boolean {
  return (
    left.length === right.length &&
    left.every((world, index) => {
      const other = right[index];
      return (
        other !== undefined &&
        world.relies.length === other.relies.length &&
        world.relies.every((callee, at) => callee === other.relies[at]) &&
        outcomeText(world) === outcomeText(other)
      );
    })
  );
}

/**
 * A world's outcome as text, for comparing two: all of it but the function
 * terms it relies on, which are compared by identity, and the solver's own
 * state, of which the assumptions and the witness are the text.
 */
function outcomeText(outcome: WorldOutcome): string {
  const { world: _world, relies: _relies, ...rest } = outcome;
  return JSON.stringify(rest);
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
  const beside = world.work.filter((task) => task.id !== checkTask);
  const checkHolder = world.work.find((task) => task.id === checkTask);
  const checkHeld =
    checkHolder !== undefined &&
    checkHolder.waiting !== null &&
    beside.length > 0 &&
    inner.length > 0 &&
    // Every alternative has ended (a check broken inside one leaves it stuck).
    inner.every((branch) => branch.status !== "running" && branch.status !== "stuck");
  // A world that ran on a fact the solver could not hold (World.lost) is
  // abandoned, wherever it stopped: the machine abandons it as it splits, and
  // this reads any that was not.
  const lost =
    world.dropped === null && world.store.world !== null ? world.store.world.current.lost : null;
  return {
    id: world.id,
    status: lost === null ? world.status : "pruned",
    dropped: lost === null ? world.dropped : "abandoned",
    abandonedFor: lost === null ? world.abandonedFor : "unmodelled",
    diagnostic: lost ?? world.diagnostic,
    assumptions: world.store.world?.current.assumed ?? [],
    witness: world.store.world === null ? null : witness(world.store.world.current),
    world: world.store.world?.current ?? null,
    forked: world.choices.some((choice) => choice.assumption !== true),
    relies: [...(world.store.world?.current.relies ?? [])],
    trustsOpenResult:
      world.store.world !== null &&
      world.dropped !== "discharged" &&
      trustsOpenResult(world.store.world.current),
    callsType: (world.store.world?.current.typeResults.size ?? 0) > 0,
    summarised: world.store.world?.current.summarised ?? false,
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
    failedIn:
      world.status !== "failed"
        ? null
        : world.lastStep?.taskId === checkTask && checkTask !== undefined
          ? "check"
          : "matches",
    matched: beside.length === 0,
    checkHeld,
    bindsAcrossCheck: inner.some((branch) => bindsMadeByMatches(world, branch)),
    // A world that failed or was discharged says at that moment
    // (Branch.tainted); one left stuck or with results, now.
    unresolved:
      world.status === "failed" || world.status === "pruned" ? world.tainted : pendingIn(world),
    readsOpenCapture: world.store.world?.readsOpen === true,
    // What a held check waits on is the matches: its own wait says nothing more.
    waiting: world.status === "stuck" ? waitingWork(world, checkHeld ? beside : world.work) : [],
  };
}

/**
 * Whether a branch of the function's check has waited to bind a variable
 * that belongs to the world itself and that the world never bound: one the
 * world's store does not hold as a proxy of the program's, so one the
 * parameter's matches made (nothing else runs in a world outside its
 * check), and still unknown there. A capture is the program's to bind, a
 * variable the matches went on to bind was only read early, and a variable
 * a search inside the body may not bind is rigid in a call too: none of
 * these is asked here. The wait is asked, not the branch's end
 * (Branch.rigidWaits): a branch that then failed or broke a check did so
 * without the binding a call makes.
 */
function bindsMadeByMatches(world: Branch, inCheck: Branch): boolean {
  return inCheck.rigidWaits.some((variable) => {
    const outer = inCheck.store.outerVariables.get(variable);
    if (outer === undefined || world.store.outerVariables.has(outer)) return false;
    const now = inspect(world.store, { kind: "variable", id: outer });
    return now.kind === "variable" && !world.store.outerVariables.has(now.id);
  });
}

/**
 * Whether a piece of work is one of verify's own approximations, still
 * unresolved: work verify stands in for where a run would carry on, which
 * has not finished or been decided (docs/verify.md, "Verify's own
 * approximations are never evidence"). Read from the work's own state,
 * never from how it was last scheduled:
 *
 * - a call taken by its declaration, its declared range, or a call to an
 *   unknown type (its `opaque`, `assume`, `type-call` or late call work):
 *   a run runs the body, which may fail, return or hold where verify
 *   waits, on the parameter's matches or as its body may fork;
 * - Skolemise of an ascription: the step of one inside a function verify
 *   runs (`opaque`), or an ascription or `:t` of the function's own code
 *   that waits to be skolemised: a run runs it as written;
 * - a for checked per item kind (src/each.ts) not yet decided, unless it
 *   ended stuck for good where no run gets past it (EachState.ended): one
 *   that waits on its rounds (for-waits), or stuck only as a "may";
 * - any other search but a verification, a branch of which ended with
 *   such work unresolved, or waits on some: a run's search goes on there.
 *
 * A call's own matches run for real, before its body: where they end the
 * branch (`ending`, a task inside the call) before its `opaque` step was
 * ever reached (never attempted, so no work before it ever waited), a
 * run's body, which starts only once the work before it waits, never ran
 * either, and the call stands for nothing a run carries on.
 */
function approximationPending(branch: Branch, task: Task, ending?: Task): boolean {
  const { operation } = task;
  if (
    operation.kind === "opaque" &&
    task.waiting === null &&
    ending !== undefined &&
    within(ending.calls, operation.call)
  ) {
    return false;
  }
  if (
    operation.kind === "opaque" ||
    operation.kind === "assume" ||
    operation.kind === "type-call" ||
    (operation.kind === "apply" && operation.late === true)
  ) {
    return true;
  }
  if (
    operation.kind === "evaluate" &&
    (operation.expression.kind === "ofType" || operation.expression.kind === "ascription") &&
    branch.store.world !== null &&
    task.waiting !== null
  ) {
    return true;
  }
  const entry = branch.searches.get(task.id);
  if (entry === undefined || entry.request.kind === "verify") return false;
  if (entry.request.kind === "each") {
    // Stuck for good, it still counts while a round of a cell some item may
    // lie in ended with, or waits on, such work (EachState.taint).
    const each = entry.state.each;
    return entry.decidedAt === null && (each?.ended !== "stuck" || each.taint);
  }
  return searchTainted(entry.state);
}

/**
 * Whether a branch has one of verify's own approximations unresolved
 * (approximationPending), but the work that ends it, or ended with one
 * (Branch.tainted).
 */
export function pendingIn(branch: Branch, ending?: Task): boolean {
  return (
    branch.tainted ||
    branch.work.some((task) => task !== ending && approximationPending(branch, task, ending))
  );
}

/** Whether work in these calls runs inside this one. */
export function within(calls: CallChain | null, call: Call): boolean {
  return calls !== null && (calls.call === call || within(calls.outer, call));
}

/** Whether some branch of a search ended with, or waits on, one of verify's own approximations. */
export function searchTainted(state: SearchState): boolean {
  return state.branches.some(
    (branch) =>
      branch.tainted ||
      ((branch.status === "stuck" || branch.status === "running") && pendingIn(branch)),
  );
}

/**
 * Whether stuck branches wait on the same work, in the same places and
 * words: a for stuck for good on an item's kind waits where its stuck
 * rounds do only then. Where they differ, which of them a run reaches first
 * is the items' order, which verify does not know, so the for's own words
 * stand (stuckFor in src/each.ts).
 */
function alike(branches: readonly Branch[]): boolean {
  const waits = new Set(
    branches.map((branch) =>
      [
        ...new Set(
          waitingWork(branch).map(
            (work) =>
              `${work.sites.map((site) => `${site?.start}:${site?.end}`).join(",")} ${work.reason}: ${work.message}`,
          ),
        ),
      ]
        .sort()
        .join("\n"),
    ),
  );
  return waits.size === 1;
}

/** The work a stuck branch waits on, down through the searches that wait with it. */
export function waitingWork(branch: Branch, tasks: readonly Task[] = branch.work): Waiting[] {
  const found: Waiting[] = [];
  for (const task of tasks) {
    if (task.waiting === null) continue;
    const { operation } = task;
    // A late call with a skolem callee is a call to a type held back.
    const typeCall =
      operation.kind === "type-call" ||
      (operation.kind === "apply" &&
        operation.late === true &&
        inspect(branch.store, operation.callee).kind === "skolem");
    const declared =
      typeCall ||
      operation.kind === "opaque" ||
      operation.kind === "assume" ||
      (operation.kind === "apply" && operation.late === true);
    const entry = branch.searches.get(task.id);
    const { reason, message } = task.waiting.blocker;
    // Only a for that waits on its rounds is verify's own waiting; one
    // stuck for good on an item's kind is stuck as a run is (eachInto).
    const each = entry?.request.kind === "each" && reason === "search";
    const stuck = entry?.state.branches.filter((child) => child.status === "stuck") ?? [];
    const inner =
      reason === "search" || entry?.request.kind === "each"
        ? stuck.flatMap((child) => waitingWork(child))
        : [];
    // A for stuck for good on an item's kind waits where its stuck rounds
    // do, as a run's for waits in those rounds' bodies, where they agree.
    if (inner.length > 0 && (reason === "search" || alike(stuck))) {
      // Work a for's rounds wait on stands for that for: a run waits there
      // inside it (Waiting.inside), as a call is an example only then.
      const forSource = entry?.request.kind === "each" ? task.source : null;
      found.push(
        ...inner.map((work) => ({
          ...work,
          ...(declared ? { declared, typeCall } : {}),
          each: work.each || each,
          inside: work.inside ?? forSource,
        })),
      );
      continue;
    }
    // Otherwise its own words; a run on such an item waits at one of the
    // places its rounds wait at, inside the for.
    const rounds = inner.length > 0;
    found.push({
      message,
      source: task.source,
      sites: rounds ? inner.flatMap((work) => work.sites) : [task.source],
      inside: rounds ? task.source : null,
      reason,
      declared,
      typeCall,
      each,
    });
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
  const range = codeSnippet(
    body.kind === "apply" && body.typeCheck === true
      ? body.callee
      : body.kind === "ofType"
        ? body.type
        : body,
  );
  const stuck = state.branches.filter((branch) => branch.status === "stuck");
  if (stuck.length > 0) {
    if (stuck.every(waitsForever)) {
      return {
        kind: "discharge",
        message: `the range ${range} cannot accept this result: its check never finishes on it.`,
        declaration: request.ruledOutBy ?? `${request.callee}'s declared range`,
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
      declaration: request.ruledOutBy ?? `${request.callee}'s declared range`,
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
