import { freeVariables, unreachable, validateScope } from "./ast.ts";
import { searchesCondition } from "./runtime.ts";
import type { CheckEffect, Expression } from "./ast.ts";
import {
  EARLIER_WORK_WAIT,
  executeOperation,
  mayChoose,
  mayUseReferences,
  runsBeforeFork,
} from "./evaluator.ts";
import type {
  Blocker,
  Environment,
  Operation,
  SearchKind,
  SearchRequest,
  Transition,
  Value,
  Variable,
  VariableId,
} from "./runtime.ts";
import {
  captureEnvironment,
  cloneStore,
  createStore,
  dereference,
  formatValue,
  freshVariable,
  answerImporter,
  assignFrame,
  captureHeap,
  handOverHeap,
  rebaseHeap,
  resolveValue,
  refName,
  refreshOuterBindings,
} from "./store.ts";
import type { Store } from "./store.ts";
import type { SourceRange } from "./source.ts";
import { codeSnippet, describeAlternative, describeOperation } from "./describe.ts";
import { isBookkeeping } from "./bookkeeping.ts";

/** An error, such as a broken check, stops a branch without being a failure. */
type BranchStatus = "running" | "succeeded" | "failed" | "stuck" | "error" | "pruned";

interface Task {
  readonly id: number;
  /** The step (in this search's numbering) whose transition created the task; 0 initially. */
  readonly created: number;
  readonly operation: Operation;
  readonly source: SourceRange | null;
  /** The body an if selected; its first transition pauses a step, like an alternative's start. */
  readonly opensBody: boolean;
  /** The function call this work belongs to, like `fact(2)`; null outside any call. */
  readonly frame: string | null;
  /** The fork (by step) whose alternative this work descends from; null before any fork. */
  readonly origin: number | null;
  waiting: { readonly revision: number; readonly blocker: Blocker } | null;
}

/** One fork on the path from the search root to a branch. */
export interface ChoiceStep {
  /** The step that forked; together with depth it identifies the tree node. */
  readonly step: number;
  /** Source of the forking choice or lookup. */
  readonly forkSource: SourceRange | null;
  readonly alternative: number;
  readonly count: number;
  /** Source-like text for the alternative this branch took. */
  readonly label: string;
  readonly source: SourceRange | null;
  /**
   * The fork (by step) whose alternative produced the forking work, as in
   * `a | (b | c)` or a generator's recursive call; null for work that was
   * already pending, such as a later expression or a for's next body.
   */
  readonly within: number | null;
}

interface Branch {
  readonly id: string;
  /** Forks from the search root to this branch, outermost first. */
  readonly choices: readonly ChoiceStep[];
  readonly store: Store;
  readonly output: Variable;
  readonly work: Task[];
  /** Keyed by the id of the task that started the search. */
  readonly searches: Map<number, SearchEntry>;
  revision: number;
  status: BranchStatus;
  diagnostic: string | null;
  lastStep: StepEvent | null;
  lastVisibleStep: StepEvent | null;
  /** The branch has had its turn with the heap, so its heap is final. */
  settled: boolean;
  /** The search's success count when this branch's heap was last set. */
  heapAt: number;
  /** The success count this branch's success made, if it succeeded in its turn. */
  successAt: number | null;
}

export interface StepEvent {
  readonly step: number;
  readonly branchId: string;
  readonly kind:
    | "commit"
    | "progress"
    | "suspend"
    | "fork"
    | "succeeded"
    | "failed"
    | "stuck"
    | "error"
    | "search";
  /** A child transition belongs to its local branch, not the enclosing branch. */
  readonly searchEvent?: StepEvent;
  readonly searchKind?: SearchKind;
  readonly operation: Operation["kind"] | null;
  readonly resumed: boolean;
  readonly message: string;
  /** Origin of the executed task; branch-wide completion/stuck events have none. */
  readonly source: SourceRange | null;
  /** Identity of the attempted task; null for branch-wide transitions. */
  readonly taskId: number | null;
  readonly internal: boolean;
  /** Variables of this branch's store that acquired a binding during this step. */
  readonly bound: readonly { readonly id: number; readonly name: string }[];
  /** The branch's own first transition: the root's first step or an alternative starting. */
  readonly branchStart: boolean;
  /** The first transition of the body an if selected, so it can be seen pending first. */
  readonly bodyStart: boolean;
  /** The function call the executed task belongs to, like `fact(2)`; null outside calls. */
  readonly frame: string | null;
}

export interface Answer {
  readonly branchId: string;
  readonly value: Value;
  readonly text: string;
}

export interface BranchSnapshot {
  readonly id: string;
  readonly choices: readonly ChoiceStep[];
  readonly status: BranchStatus;
  readonly output: string;
  readonly diagnostic: string | null;
  /** Retained independently of the UI's bounded trace. Children inherit the fork event. */
  readonly lastStep: StepEvent | null;
  readonly lastVisibleStep: StepEvent | null;
  readonly searches?: readonly {
    readonly taskId: number;
    readonly kind: SearchKind;
    readonly source: SourceRange | null;
    readonly frame: string | null;
    /** The step, in the enclosing search, at which this search's result replaced its task. */
    readonly decidedAt: number | null;
    readonly snapshot: MachineSnapshot;
  }[];
  /** The branch's heap: each reference and its current value. */
  readonly references: readonly { readonly name: string; readonly value: string }[];
  readonly bindings: readonly {
    readonly id: number;
    readonly name: string;
    readonly binding: string | null;
    readonly aliasOf: number | null;
    readonly frame: string | null;
    readonly outerId?: number;
  }[];
  readonly work: readonly {
    readonly id: number;
    readonly created: number;
    readonly internal: boolean;
    readonly operation: Operation["kind"];
    readonly description: string;
    readonly waiting: Blocker | null;
    readonly source: SourceRange | null;
    readonly frame: string | null;
  }[];
}

export interface MachineSnapshot {
  readonly steps: number;
  readonly branches: readonly BranchSnapshot[];
  readonly nextStep:
    | { readonly kind: "attempt"; readonly branchId: string; readonly taskId: number }
    | { readonly kind: "complete" | "stuck"; readonly branchId: string }
    | null;
}

export interface RunResult {
  readonly status: "complete" | "stuck" | "error" | "limited";
  /** Only the ordered prefix before any unresolved branch is published. */
  readonly answers: readonly Answer[];
  readonly events: readonly StepEvent[];
  readonly snapshot: MachineSnapshot;
}

interface SearchEntry {
  readonly source: SourceRange | null;
  /** The call whose work started the search, so nested searches can say which call they serve. */
  readonly frame: string | null;
  readonly state: SearchState;
  /** The step at which the search's result replaced its task; null until then. */
  decidedAt: number | null;
  /** A for's items so far, one per success taken, in this branch's store. */
  readonly items: Variable[];
  /**
   * Whether the remaining condition alternatives run on this branch's current
   * heap. Taking a success clears it: they must first see its body's writes.
   */
  ready: boolean;
}

interface SearchState {
  readonly kind: SearchKind;
  /** An if's condition variables, created in the root store; forks keep their ids. */
  readonly declared: ReadonlyMap<string, VariableId>;
  readonly branches: Branch[];
  steps: number;
  nextTaskId: number;
  /** Successes so far that had their turn with the heap, to order handoffs. */
  successes: number;
  /** A for's alternatives before this index are done: failed, or taken by the for. */
  taken: number;
  /** How many searches enclose this one; the program's own search is 0. */
  readonly depth: number;
}

/**
 * The deepest nesting of searches the machine runs, like a call stack's limit.
 * Each f(x) is a check, a search, so recursion through f(x) nests one per
 * call; the machine walks nested searches recursively, and beyond this depth
 * that would overflow the host's stack.
 */
export const MAX_SEARCH_DEPTH = 200;

function needsAttempt(task: Task, revision: number): boolean {
  return task.waiting?.revision !== revision;
}

/** Public execution API; each nested search owns the same plain state shape. */
export class Machine {
  private readonly state: SearchState;

  constructor(expression: Expression) {
    validateScope(expression);
    this.state = createSearch({ kind: "all", body: expression });
  }

  /** Perform one observable transition, including at most one inner transition. */
  step(): StepEvent | null {
    return stepSearch(this.state);
  }

  /**
   * The event the next step() would produce, computed on a copy of the state.
   * Execution is deterministic, so this is exactly what will happen next; the
   * copy uses the same cloning as forks, so the real state is untouched.
   */
  peek(): StepEvent | null {
    // The copy shares the machine's reference numbering; restore it after.
    const refs = this.state.branches[0]?.store.refs;
    const next = refs?.next;
    try {
      return stepSearch(cloneSearch(this.state));
    } finally {
      if (refs && next !== undefined) refs.next = next;
    }
  }

  /** The budget is additional steps for this call; a limited machine can resume. */
  run(maxSteps = 10_000): RunResult {
    if (!Number.isSafeInteger(maxSteps) || maxSteps < 0) {
      throw new Error("The step budget must be a non-negative safe integer.");
    }
    const events: StepEvent[] = [];
    for (let count = 0; count < maxSteps; count++) {
      const event = this.step();
      if (event === null) break;
      events.push(event);
    }
    const status = this.state.branches.some((branch) => branch.status === "running")
      ? "limited"
      : this.state.branches.some((branch) => branch.status === "error")
        ? "error"
        : this.state.branches.some((branch) => branch.status === "stuck")
          ? "stuck"
          : "complete";
    return { status, answers: this.answers(), events, snapshot: this.snapshot() };
  }

  answers(): readonly Answer[] {
    return searchAnswers(this.state);
  }

  snapshot(): MachineSnapshot {
    return snapshotSearch(this.state);
  }
}

function createSearch(
  request: SearchRequest,
  outerStore?: Store,
  outerEnvironment: Environment = new Map(),
  frame: string | null = null,
  depth = 0,
): SearchState {
  const expression = request.body;
  const declaredNames = request.kind === "if" || request.kind === "for" ? request.declared : [];
  const store = createStore(outerStore?.refs);
  if (outerStore) captureHeap(outerStore, store);
  const output = freshVariable(store, "$result", frame);
  const names = freeVariables(expression);
  const captures = new Map(
    [...outerEnvironment].filter(([name]) => names.has(name) && !declaredNames.includes(name)),
  );
  const environment = new Map(
    outerStore ? captureEnvironment(outerStore, store, captures) : new Map<string, number>(),
  );
  const declared = new Map(
    declaredNames.map((name) => [name, freshVariable(store, name, frame).id] as const),
  );
  for (const [name, id] of declared) environment.set(name, id);
  const state: SearchState = {
    kind: request.kind,
    declared,
    branches: [],
    steps: 0,
    nextTaskId: 0,
    successes: 0,
    taken: 0,
    depth,
  };
  state.branches.push({
    id: "root",
    choices: [],
    store,
    output,
    work: [
      createTask(
        state,
        0,
        { kind: "evaluate", expression, environment, destination: output },
        { source: null, frame, origin: null },
      ),
    ],
    revision: 0,
    status: "running",
    diagnostic: null,
    searches: new Map(),
    lastStep: null,
    lastVisibleStep: null,
    settled: true,
    heapAt: 0,
    successAt: null,
  });
  return state;
}

/** Refresh information only from the immediate parent. A stuck branch becomes
 * runnable only when a captured cell actually acquires a binding. */
function refreshSearch(state: SearchState, outerStore: Store): void {
  for (const branch of state.branches) {
    if (isFinished(branch)) continue;
    if (!refreshOuterBindings(outerStore, branch.store)) continue;
    branch.revision++;
    if (branch.status === "stuck") {
      branch.status = "running";
      branch.diagnostic = null;
    }
  }
}

function innermostMessage(event: StepEvent): string {
  let inner = event;
  while (inner.searchEvent) inner = inner.searchEvent;
  return inner.message;
}

/** Failed, broken and pruned branches never run or change again. */
function isFinished(branch: Branch): boolean {
  return branch.status === "failed" || branch.status === "error" || branch.status === "pruned";
}

function cloneSearches(branch: Branch): Branch["searches"] {
  return new Map(
    [...branch.searches].map(([id, search]) => [
      id,
      {
        source: search.source,
        frame: search.frame,
        state: cloneSearch(search.state),
        decidedAt: search.decidedAt,
        items: [...search.items],
        ready: search.ready,
      },
    ]),
  );
}

function cloneSearch(state: SearchState): SearchState {
  return {
    kind: state.kind,
    declared: state.declared,
    steps: state.steps,
    nextTaskId: state.nextTaskId,
    successes: state.successes,
    taken: state.taken,
    depth: state.depth,
    branches: state.branches.map((branch) => ({
      ...branch,
      store: cloneStore(branch.store),
      work: branch.work.map((task) => ({ ...task })),
      searches: cloneSearches(branch),
    })),
  };
}

function outerBindingInfo(store: Store, id: number): { readonly outerId?: number } {
  const outerId = store.outerVariables.get(id);
  return outerId === undefined ? {} : { outerId };
}

/**
 * `outerTurn` is whether the branch running this search may use the heap; a
 * search inherits it, so its work waits too while an earlier alternative of
 * the enclosing search is unfinished.
 */
function stepSearch(state: SearchState, outerTurn = true): StepEvent | null {
  const branch = nextBranch(state);
  if (branch === undefined) return null;
  const event = stepBranch(state, branch, outerTurn);
  if (branch.status === "succeeded" && branch.settled) branch.successAt = ++state.successes;
  if (branch.status === "succeeded" || branch.status === "failed" || branch.status === "error") {
    wakeNext(state, branch);
  }
  return event;
}

/**
 * Alternatives share one heap in turn, as VC's store rules thread it (Appendix
 * F): an alternative's reference operations wait until every alternative before
 * it has finished, and it then runs on the heap of the latest one that
 * succeeded. A failed alternative's writes are dropped with its branch.
 */
function earlierResolved(state: SearchState, branch: Branch): boolean {
  for (const other of state.branches) {
    if (other === branch) return true;
    if (other.status === "running" || other.status === "stuck") return false;
  }
  return true;
}

const EARLIER_ALTERNATIVE_WAIT =
  "waits for earlier alternatives to finish: a success hands its heap on to the next.";

/**
 * When its turn comes, a branch takes the heap of the nearest earlier
 * alternative that succeeded in its own turn, if that happened after this
 * branch's heap was set; otherwise the heap it was forked with is current. A
 * branch that succeeded without its turn never touched the heap and would pass
 * on what it received, so it is skipped. Taking the heap once, when needed,
 * keeps a run of successes from recopying the heap of every later branch.
 */
function takeTurn(state: SearchState, branch: Branch): void {
  for (let index = state.branches.indexOf(branch) - 1; index >= 0; index--) {
    const earlier = state.branches[index];
    if (earlier?.status !== "succeeded" || earlier.successAt === null) continue;
    if (earlier.successAt > branch.heapAt) {
      handOverHeap(earlier.store, branch.store);
      rebaseSearches(branch);
    }
    break;
  }
  branch.settled = true;
  branch.heapAt = state.successes;
}

/**
 * Searches a branch started before its fork captured the old heap. Each takes
 * the new one, with its own writes on top: they belong to this branch's copy
 * of the search, so they come after the earlier alternatives' writes.
 */
function rebaseSearches(branch: Branch): void {
  for (const search of branch.searches.values()) {
    if (search.decidedAt !== null) continue;
    for (const child of search.state.branches) {
      if (isFinished(child)) continue;
      rebaseHeap(branch.store, child.store);
      rebaseSearches(child);
    }
  }
}

/**
 * After a for's body, its condition's remaining alternatives continue on the
 * heap the body left. The for steps only its first open alternative, and not
 * between taking a success and this point, so each remaining alternative is
 * an unstepped copy of the computation that led to that success: whatever it
 * wrote is in that success's history, already committed and perhaps changed
 * by the body since, so none of it is kept. Searches it started keep their own
 * writes, which are still pending. The alternatives count as having the heap
 * already, so their turn does not hand them the heap of the success before
 * the body.
 */
function resumeAfterBody(state: SearchState, outerStore: Store): void {
  for (const branch of state.branches.slice(state.taken)) {
    if (isFinished(branch)) continue;
    branch.store.written.clear();
    rebaseHeap(outerStore, branch.store);
    rebaseSearches(branch);
    branch.heapAt = state.successes;
    // Work waiting on the old heap tries again on the new one.
    branch.revision++;
    if (branch.status === "stuck") {
      branch.status = "running";
      branch.diagnostic = null;
    }
  }
}

/**
 * A finished alternative may give the next unfinished one its turn, so work
 * there waiting on the heap tries again, including in a stuck branch.
 */
function wakeNext(state: SearchState, finished: Branch): void {
  const later = state.branches.slice(state.branches.indexOf(finished) + 1);
  const next = later.find((branch) => branch.status === "running" || branch.status === "stuck");
  if (next) wakeForHeap(next);
}

/** Retry work held back for the heap, here and in the searches this branch runs. */
function wakeForHeap(branch: Branch): boolean {
  let woke = branch.work.some((task) => task.waiting?.blocker.reason === "effect-order");
  for (const search of branch.searches.values()) {
    for (const child of search.state.branches) {
      if ((child.status === "running" || child.status === "stuck") && wakeForHeap(child)) {
        woke = true;
      }
    }
  }
  if (woke) {
    branch.revision++;
    if (branch.status === "stuck") {
      branch.status = "running";
      branch.diagnostic = null;
    }
  }
  return woke;
}

function stepBranch(state: SearchState, branch: Branch, outerTurn: boolean): StepEvent {
  const branchIndex = state.branches.indexOf(branch);
  // Two orders hold reference operations back: earlier alternatives of this
  // search (ownTurn), and earlier work in this branch (effectAllowed below).
  const ownTurn = outerTurn && earlierResolved(state, branch);
  if (ownTurn && !branch.settled) takeTurn(state, branch);

  if (branch.work.length === 0) {
    branch.status = "succeeded";
    return recordEvent(state, branch, {
      kind: "succeeded",
      operation: null,
      resumed: false,
      message: `Branch succeeds with ${formatValue(branch.store, branch.output)}.`,
    });
  }

  // Inner searches never bind cells of the enclosing branch, and refreshed rigid
  // proxies are synchronized before this point, so only this step's work is reported.
  const unboundBefore = unboundCells(branch.store);
  let choiceAllowed = true;
  // Only actual heap operations wait for the turn; work that merely might use
  // references, such as starting a search, runs as it would without it.
  let effectAllowed = true;
  // Waiting work keeps later choices and reference operations in program order.
  const passWaiting = (operation: Operation): void => {
    choiceAllowed = choiceAllowed && !mayChoose(branch.store, operation);
    effectAllowed = effectAllowed && !mayUseReferences(branch.store, operation);
  };
  for (const [index, current] of branch.work.entries()) {
    const previousWait = current.waiting;
    if (!needsAttempt(current, branch.revision)) {
      passWaiting(current.operation);
      continue;
    }

    const internal = isBookkeeping(branch.store, current.operation);
    const entry = branch.searches.get(current.id);
    let committed = false;
    let selectsBody = false;
    let decidedSearch: { decidedAt: number | null } | undefined;
    const firstNewCell = branch.store.nextId;
    let transition = executeOperation(branch.store, current.operation, {
      choiceAllowed,
      effectAllowed: effectAllowed && ownTurn,
      effectWait: effectAllowed ? EARLIER_ALTERNATIVE_WAIT : EARLIER_WORK_WAIT,
    });
    if (
      transition.kind === "collect" &&
      (entry === undefined || !entry.ready) &&
      !effectAllowed &&
      mayUseReferences(branch.store, current.operation)
    ) {
      // A search starts from this branch's heap, so it must not start early
      // either, and a for's next alternatives must see its last body's writes.
      transition = {
        kind: "blocked",
        blocker: {
          reason: "effect-order",
          message: `${transition.search.kind} ${EARLIER_WORK_WAIT}`,
          variables: [],
        },
      };
    }
    if (transition.kind === "collect" && !entry && state.depth >= MAX_SEARCH_DEPTH) {
      // Not a failure of the program: the machine cannot go deeper.
      transition = {
        kind: "error",
        message: `Searches nest more than ${MAX_SEARCH_DEPTH} deep, the machine's limit: each f(x), all, one, if and for inside another adds one. Use f[x] for deep recursion.`,
      };
    }
    if (transition.kind === "collect") {
      if (!entry) {
        branch.searches.set(current.id, {
          source: current.source,
          frame: current.frame,
          decidedAt: null,
          state: createSearch(
            transition.search,
            branch.store,
            transition.environment,
            current.frame,
            state.depth + 1,
          ),
          items: [],
          ready: true,
        });
        branch.revision++;
        return recordEvent(state, branch, {
          kind: "progress",
          operation: "evaluate",
          resumed: false,
          message: startMessage(transition.search),
          source: current.source,
          taskId: current.id,
          bodyStart: current.opensBody,
          frame: current.frame,
        });
      }
      const search = entry.state;
      if (!entry.ready) {
        resumeAfterBody(search, branch.store);
        entry.ready = true;
      }
      // Advance only one child transition. A divergent search must remain
      // interruptible, including when nested under several all boundaries.
      refreshSearch(search, branch.store);
      // A broken search can give no result, so the rest of it is not run.
      const event = brokenBranch(search) === undefined ? stepSearch(search, ownTurn) : null;
      if (event) {
        current.waiting = null;
        branch.revision++;
        return recordEvent(state, branch, {
          kind: "search",
          operation: current.operation.kind,
          resumed: previousWait !== null || event.resumed,
          // Name only this search and the innermost step: deep recursion
          // through f(x) nests a check per call, and a prefix per level
          // would grow each message with the depth.
          message: `${search.kind} · ${event.branchId}: ${innermostMessage(event)}`,
          source: event.source,
          taskId: current.id,
          bodyStart: current.opensBody,
          frame: current.frame,
          internal: event.internal,
          searchEvent: event,
          searchKind: search.kind,
        });
      }
      const request = transition.search;
      const { environment, destination } = transition;
      const broken = brokenBranch(search);
      // Successes a for has taken have already committed their writes.
      const carriesWrites = search.branches
        .slice(search.taken)
        .some(
          (inner) =>
            inner.status !== "failed" && inner.status !== "pruned" && inner.store.written.size > 0,
        );
      if (broken !== undefined) {
        // The innermost error says what broke; the searches around it pass it on.
        transition = {
          kind: "error",
          message: broken.diagnostic ?? "An inner branch has an error.",
        };
      } else if (!ownTurn && carriesWrites) {
        // Its result could replace this branch's heap, which an earlier
        // alternative may still hand on, so it waits like any write.
        transition = {
          kind: "blocked",
          blocker: {
            reason: "effect-order",
            message: `${request.kind} ${EARLIER_ALTERNATIVE_WAIT}`,
            variables: [],
          },
        };
      } else {
        switch (request.kind) {
          case "if":
            transition = decideInto(search, branch.store, request, environment, destination);
            break;
          case "for":
            transition = iterateInto(entry, branch.store, request, destination, {
              environment,
              frame: current.frame,
              expression: forExpression(current.operation),
            });
            break;
          case "one":
            transition = commitInto(search, branch.store, destination);
            break;
          case "all":
            transition = collectInto(search, branch.store, destination);
            break;
          case "check":
            transition = checkInto(search, branch.store, request, destination);
            break;
          default:
            unreachable(request);
        }
      }
      // A for is decided once its condition has no more successes to give.
      if (
        transition.kind === "progress" &&
        !transition.operations.some((operation) => operation.kind === "for-next")
      ) {
        decidedSearch = entry;
      }
      committed =
        request.kind !== "all" && request.kind !== "check" && transition.kind === "progress";
      selectsBody = committed && searchesCondition(request.kind);
    }
    assignFrame(branch.store, firstNewCell, current.frame);
    if (transition.kind === "blocked") {
      current.waiting = { revision: branch.revision, blocker: transition.blocker };
      if (previousWait === null) {
        return recordEvent(state, branch, {
          kind: "suspend",
          operation: current.operation.kind,
          resumed: false,
          message: transition.blocker.message,
          source: current.source,
          taskId: current.id,
          bodyStart: current.opensBody,
          frame: current.frame,
        });
      }
      passWaiting(current.operation);
      continue;
    }

    if (transition.kind === "failure") {
      branch.status = "failed";
      branch.diagnostic = transition.message;
      return recordEvent(state, branch, {
        kind: "failed",
        operation: current.operation.kind,
        resumed: previousWait !== null,
        message: transition.message,
        source: current.source,
        taskId: current.id,
        bodyStart: current.opensBody,
        frame: current.frame,
      });
    }

    if (transition.kind === "error") {
      branch.status = "error";
      branch.diagnostic = transition.message;
      return recordEvent(state, branch, {
        kind: "error",
        operation: current.operation.kind,
        resumed: previousWait !== null,
        message: transition.message,
        source: current.source,
        taskId: current.id,
        bodyStart: current.opensBody,
        frame: current.frame,
      });
    }

    if (transition.kind === "fork") {
      const doomed = failureAhead(branch, index);
      if (doomed) {
        branch.status = "failed";
        branch.diagnostic = doomed.message;
        return recordEvent(state, branch, {
          kind: "failed",
          operation: current.operation.kind,
          resumed: previousWait !== null,
          message: `Fork skipped: a later check fails in every alternative. ${doomed.message}`,
          source: doomed.source,
          taskId: current.id,
          bodyStart: current.opensBody,
          frame: current.frame,
        });
      }
      const event = recordEvent(state, branch, {
        kind: "fork",
        operation: current.operation.kind,
        resumed: previousWait !== null,
        message: `Fork into ${transition.alternatives
          .map((alternative) => describeAlternative(branch.store, alternative).label)
          .join(" | ")}.`,
        source: current.source,
        taskId: current.id,
        bodyStart: current.opensBody,
        frame: current.frame,
      });
      const children = transition.alternatives.map((alternative, position): Branch => ({
        id: `${branch.id}.${position}`,
        choices: [
          ...branch.choices,
          {
            step: event.step,
            forkSource: current.source,
            alternative: position,
            count: transition.alternatives.length,
            within: current.origin,
            ...describeAlternative(branch.store, alternative),
          },
        ],
        store: cloneStore(branch.store),
        searches: cloneSearches(branch),
        output: branch.output,
        work: [
          ...branch.work.slice(0, index).map((pending) => ({ ...pending })),
          // The fork event is already recorded, so it carries the current step number.
          ...alternative.map((operation) =>
            createTask(state, event.step, operation, { ...current, origin: event.step }),
          ),
          ...branch.work.slice(index + 1).map((pending) => ({ ...pending })),
        ],
        // Every child must reconsider inherited suspension, including choice barriers.
        revision: branch.revision + 1,
        status: "running",
        diagnostic: null,
        lastStep: event,
        lastVisibleStep: event,
        // Only the first alternative may already have the heap's turn.
        settled: position === 0 && branch.settled,
        heapAt: branch.heapAt,
        successAt: null,
      }));
      state.branches.splice(branchIndex, 1, ...children);
      return event;
    }

    branch.work.splice(
      index,
      1,
      // Recorded just below, as the next step.
      ...transition.operations.map((operation) => {
        const task = createTask(
          state,
          state.steps + 1,
          operation,
          current,
          selectsBody && operation.kind === "evaluate",
        );
        // A for's continuation is the same for, still running its search.
        return operation.kind === "for-next" ? { ...task, id: current.id } : task;
      }),
    );
    branch.revision++;
    const event = recordEvent(state, branch, {
      kind: committed ? "commit" : "progress",
      operation: current.operation.kind,
      resumed: previousWait !== null,
      message: transition.message,
      source: current.source,
      taskId: current.id,
      bodyStart: current.opensBody,
      frame: current.frame,
      internal,
      unboundBefore,
    });
    if (decidedSearch) decidedSearch.decidedAt = event.step;
    return event;
  }

  branch.status = "stuck";
  branch.diagnostic = "No runnable work remains; required computations are still blocked.";
  return recordEvent(state, branch, {
    kind: "stuck",
    operation: null,
    resumed: false,
    message: branch.diagnostic,
  });
}

/**
 * Before a fork, try the later work that cannot fork, call a function or start
 * a search on a scratch copy of the store. The fork would copy that work into
 * every alternative, and alternatives only add bindings, so if it fails here
 * it fails in each of them: the branch can fail now instead of exploring them.
 * Without this, `w = append(a, b)` keeps unfolding the recursive call before
 * reaching the check that rejects a list longer than w. The copy is discarded
 * either way, so a passing check leaves the order of work exactly as it was.
 */
function failureAhead(
  branch: Branch,
  forkIndex: number,
): { readonly message: string; readonly source: SourceRange | null } | null {
  const store = cloneStore(branch.store);
  type Item = { readonly operation: Operation; readonly source: SourceRange | null };
  // A call whose callee is still unknown is kept: later work here may reveal a type.
  const unknownCallee = (operation: Operation): boolean =>
    operation.kind === "apply" && dereference(store, operation.callee).kind === "variable";
  const ahead = (operation: Operation, source: SourceRange | null): Item[] =>
    runsBeforeFork(store, operation) || unknownCallee(operation)
      ? [
          {
            operation,
            source:
              operation.kind === "evaluate" ? (operation.expression.source ?? source) : source,
          },
        ]
      : [];
  const pending = branch.work
    .slice(forkIndex + 1)
    .flatMap((task) => ahead(task.operation, task.source));
  // Leftmost first, as the scheduler does; blocked work is retried after progress.
  let progressed = true;
  while (progressed) {
    progressed = false;
    for (const [position, item] of pending.entries()) {
      // Until its callee is known to be a type, a kept call waits like blocked work.
      if (!runsBeforeFork(store, item.operation)) continue;
      const transition = executeOperation(store, item.operation, {
        choiceAllowed: false,
        effectAllowed: false,
      });
      if (transition.kind === "failure")
        return { message: transition.message, source: item.source };
      if (transition.kind === "blocked") continue;
      const next =
        transition.kind === "progress"
          ? transition.operations.flatMap((operation) => ahead(operation, item.source))
          : [];
      pending.splice(position, 1, ...next);
      progressed = true;
      break;
    }
  }
  return null;
}

function searchAnswers(state: SearchState): readonly Answer[] {
  const answers: Answer[] = [];
  for (const branch of state.branches) {
    // An error, like an unresolved branch, ends the answers known so far.
    if (branch.status === "running" || branch.status === "stuck" || branch.status === "error")
      break;
    if (branch.status === "succeeded") {
      answers.push({
        branchId: branch.id,
        value: resolveValue(branch.store, branch.output),
        text: formatValue(branch.store, branch.output),
      });
    }
  }
  return answers;
}

function snapshotSearch(state: SearchState): MachineSnapshot {
  return {
    steps: state.steps,
    nextStep: nextStep(state),
    branches: state.branches.map((branch) => ({
      id: branch.id,
      choices: branch.choices,
      status: branch.status,
      output: formatValue(branch.store, branch.output),
      diagnostic: branch.diagnostic,
      lastStep: branch.lastStep,
      lastVisibleStep: branch.lastVisibleStep,
      ...(branch.searches.size === 0
        ? {}
        : {
            searches: [...branch.searches].map(([taskId, search]) => ({
              taskId,
              kind: search.state.kind,
              source: search.source,
              frame: search.frame,
              decidedAt: search.decidedAt,
              snapshot: snapshotSearch(search.state),
            })),
          }),
      references: [...branch.store.heap].map(([id, value]) => ({
        name: refName(id),
        value: formatValue(branch.store, value),
      })),
      bindings: [...branch.store.cells].map(([id, cell]) => ({
        id,
        name: cell.name,
        binding: cell.binding === null ? null : formatValue(branch.store, cell.binding),
        aliasOf: cell.binding?.kind === "variable" ? cell.binding.id : null,
        frame: cell.frame,
        ...outerBindingInfo(branch.store, id),
      })),
      work: branch.work.map((pending) => ({
        id: pending.id,
        created: pending.created,
        internal: isBookkeeping(branch.store, pending.operation),
        operation: pending.operation.kind,
        description: describeOperation(branch.store, pending.operation),
        waiting: pending.waiting?.blocker ?? null,
        source: pending.source,
        frame: pending.frame,
      })),
    })),
  };
}

/** one cannot pass an unresolved earlier alternative. In particular, waiting
 * must yield to the enclosing computation, not run a possibly divergent fallback. */
function nextBranch(state: SearchState): Branch | undefined {
  if (state.kind === "all" || state.kind === "check") {
    return state.branches.find((branch) => branch.status === "running");
  }
  // A for looks for one success at a time, like one, and its body runs before
  // the alternatives after that success start.
  const first = firstOpen(state);
  return first?.status === "running" ? first : undefined;
}

/**
 * The inner branch whose error the search must stop with, if any. all and
 * check need every alternative, so any error breaks them; one, if and for
 * only reach an error when every alternative before it has failed.
 */
function brokenBranch(state: SearchState): Branch | undefined {
  if (state.kind === "all" || state.kind === "check") {
    return state.branches.find((branch) => branch.status === "error");
  }
  const first = firstOpen(state);
  return first?.status === "error" ? first : undefined;
}

/** Retain discarded work for inspection, but never schedule or refresh it again. */
function pruneBranch(branch: Branch, reason: string): void {
  branch.status = "pruned";
  branch.diagnostic = reason;
  for (const search of branch.searches.values()) {
    for (const child of search.state.branches) {
      if (child.status === "running" || child.status === "stuck") pruneBranch(child, reason);
    }
  }
}

/**
 * The first alternative that has not failed or been pruned: the one that
 * decides. For a for, the first after the successes it has taken.
 */
function firstOpen(state: SearchState): Branch | undefined {
  return state.branches
    .slice(state.taken)
    .find((branch) => branch.status !== "failed" && branch.status !== "pruned");
}

function startMessage(request: SearchRequest): string {
  switch (request.kind) {
    case "all":
    case "one":
      return `Start search ${codeSnippet(request)}.`;
    case "check":
      return `${codeSnippet(request)}: collect the results of ${codeSnippet(request.body)}, which must ${checkNeeds(request.effect)}.`;
    case "if":
    case "for": {
      const declared =
        request.declared.length > 0 ? `, declaring ${request.declared.join(", ")}` : "";
      const condition = `the condition ${codeSnippet(request.body)}`;
      return request.kind === "if"
        ? `if: check ${condition}${declared}.`
        : `for: search ${condition} one success at a time${declared}.`;
    }
    default:
      return unreachable(request);
  }
}

/** A committed alternative's allocations and writes become the enclosing branch's. */
function keptWrites(winner: Branch): string {
  return winner.store.written.size > 0 ? ", keeping its writes" : "";
}

/** Name discarded alternatives by their code: `; prunes 3` or `; prunes 2, 3`. */
function prunedLabels(discarded: readonly Branch[]): string {
  if (discarded.length === 0) return "";
  const labels = discarded.map((branch) => branch.choices.at(-1)?.label ?? branch.id);
  return `; prunes ${labels.join(", ")}`;
}

function commitInto(
  state: SearchState,
  store: Store,
  destination: Value,
): Extract<Transition, { kind: "progress" | "blocked" | "failure" }> {
  const winner = firstOpen(state);
  if (winner === undefined)
    return { kind: "failure", message: "one failed: no alternative succeeded." };
  if (winner.status !== "succeeded") {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "one waits: an earlier alternative is unresolved.",
      },
    };
  }
  const discarded = state.branches.slice(state.branches.indexOf(winner) + 1);
  for (const branch of discarded) {
    pruneBranch(branch, "Discarded after one committed to an earlier result.");
  }
  const importer = answerImporter(winner.store, store);
  const value = importer.importValue(winner.output);
  if (winner.store.written.size > 0) importer.commitHeap();
  return {
    kind: "progress",
    message: `one commits to ${formatValue(winner.store, winner.output)}${keptWrites(winner)}${prunedLabels(discarded)}.`,
    operations: [{ kind: "unify", left: destination, right: value }],
  };
}

/**
 * An if commits like one, but to a body rather than a value. The condition's
 * first success selects then, with the variables it declared copied out of that
 * alternative; a condition with no success selects else. Either way the chosen
 * body runs in this branch, so its own choices and failures are not undone by
 * the if: a failing then body does not fall back to else.
 */
function decideInto(
  state: SearchState,
  store: Store,
  request: Extract<SearchRequest, { kind: "if" }>,
  environment: Environment,
  destination: Value,
): Extract<Transition, { kind: "progress" | "blocked" }> {
  const winner = firstOpen(state);
  if (winner === undefined) {
    const undone = state.branches.some((branch) => branch.store.written.size > 0)
      ? "; its writes are undone"
      : "";
    return {
      kind: "progress",
      message: `Condition fails${undone}, so if runs else: ${codeSnippet(request.elseBody)}.`,
      operations: [{ kind: "evaluate", expression: request.elseBody, environment, destination }],
    };
  }
  if (winner.status !== "succeeded") {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "if waits: its condition is unresolved.",
      },
    };
  }
  for (const branch of state.branches.slice(state.branches.indexOf(winner) + 1)) {
    pruneBranch(branch, "Discarded after the condition held on an earlier alternative.");
  }
  const thenEnvironment = new Map(environment);
  const values: string[] = [];
  // One importer for all condition variables keeps the sharing between them.
  const importer = answerImporter(winner.store, store);
  for (const [name, innerId] of state.declared) {
    const variable = importer.importNamed(innerId, name);
    thenEnvironment.set(name, variable.id);
    values.push(`${name} = ${formatValue(store, variable)}`);
  }
  if (winner.store.written.size > 0) importer.commitHeap();
  const holds = values.length > 0 ? `holds with ${values.join(", ")}` : "holds";
  return {
    kind: "progress",
    message: `Condition ${holds}${keptWrites(winner)}, so if runs then: ${codeSnippet(request.thenBody)}.`,
    operations: [
      {
        kind: "evaluate",
        expression: request.thenBody,
        environment: thenEnvironment,
        destination,
      },
    ],
  };
}

/** The for expression a for task or its continuation runs. */
function forExpression(operation: Operation): Extract<Expression, { readonly kind: "for" }> {
  if (operation.kind === "for-next") return operation.expression;
  if (operation.kind === "evaluate" && operation.expression.kind === "for") {
    return operation.expression;
  }
  throw new Error(`A for search belongs to a for, not ${operation.kind} work.`);
}

/**
 * for(∃x. d) do e follows VC's desugaring through split (Appendix F): the
 * condition is searched until its next success; that success's variables and
 * writes pass to this branch, where its body runs into the next item; and only
 * then does a continuation look for the success after it. So the body's writes
 * are visible to the rest of the condition, and failed alternatives' writes are
 * lost. When no success remains, the items so far are the result.
 * Each body is evaluated, as VC's map does, rather than flattened: a body with
 * several results forks this branch (one tuple per combination), each fork
 * continuing the condition on its own heap, and a failing body fails the for.
 */
function iterateInto(
  entry: SearchEntry,
  store: Store,
  request: Extract<SearchRequest, { kind: "for" }>,
  destination: Value,
  context: {
    readonly environment: Environment;
    readonly frame: string | null;
    readonly expression: Extract<Expression, { readonly kind: "for" }>;
  },
): Extract<Transition, { kind: "progress" | "blocked" }> {
  const state = entry.state;
  const next = firstOpen(state);
  if (next === undefined) {
    const items = entry.items;
    return {
      kind: "progress",
      message:
        items.length === 0
          ? "Condition never holds, so for gives ()."
          : `Condition has no more successes, so for gives its ${items.length === 1 ? "item" : `${items.length} items`}.`,
      operations: [{ kind: "unify", left: destination, right: { kind: "tuple", items } }],
    };
  }
  if (next.status !== "succeeded") {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "for waits: its next condition alternative is unresolved.",
      },
    };
  }
  state.taken = state.branches.indexOf(next) + 1;
  // One round per success: its variables, item and body work carry its label.
  const round = `for #${entry.items.length + 1}`;
  const frame = context.frame === null ? round : `${context.frame} › ${round}`;
  // Each success has its own variables, so each gets its own importer.
  const importer = answerImporter(next.store, store, frame);
  const bodyEnvironment = new Map(context.environment);
  const values: string[] = [];
  for (const [name, innerId] of state.declared) {
    const variable = importer.importNamed(innerId, name);
    bodyEnvironment.set(name, variable.id);
    values.push(`${name} = ${formatValue(store, variable)}`);
  }
  // As VC's st-split: the success's heap becomes this branch's, before its body.
  if (next.store.written.size > 0) importer.commitHeap();
  const item = freshVariable(store, `$item${entry.items.length + 1}`, frame);
  entry.items.push(item);
  entry.ready = false;
  const holds = values.length > 0 ? `holds with ${values.join(", ")}` : "holds";
  return {
    kind: "progress",
    message: `Condition ${holds}${keptWrites(next)}, so for runs ${codeSnippet(request.each)} as ${round}, then looks for the next success.`,
    operations: [
      {
        kind: "evaluate",
        expression: request.each,
        environment: bodyEnvironment,
        destination: item,
        frame,
      },
      {
        kind: "for-next",
        expression: context.expression,
        environment: context.environment,
        destination,
      },
    ],
  };
}

function collectInto(
  state: SearchState,
  store: Store,
  destination: Value,
): Extract<Transition, { kind: "progress" | "blocked" }> {
  if (state.branches.some((branch) => branch.status === "stuck")) {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "all waits: an inner branch is blocked, so its results are not complete yet.",
      },
    };
  }
  const successes = state.branches.filter((branch) => branch.status === "succeeded");
  // The last success that had its turn: later ones never touched the heap.
  const last = [...successes].reverse().find((branch) => branch.settled);
  let kept = "";
  const items = successes.map((branch) => {
    const importer = answerImporter(branch.store, store);
    const item = importer.importValue(branch.output);
    // As VC's st-split: the last success's heap, which every earlier success
    // handed on to, replaces this branch's. Failed alternatives' writes are gone.
    if (branch === last && branch.store.written.size > 0) {
      importer.commitHeap();
      kept = ", keeping their writes";
    }
    return item;
  });
  return {
    kind: "progress",
    message: `Collect ${items.length} results into one tuple${kept}.`,
    operations: [{ kind: "unify", left: destination, right: { kind: "tuple", items } }],
  };
}

/** What check<effect> requires of its body's results. */
function checkNeeds(effect: CheckEffect): string {
  switch (effect) {
    case "succeeds":
      return "be exactly one";
    case "decides":
      return "be at most one";
    case "fails":
      return "be none";
    default:
      return unreachable(effect);
  }
}

function countAllowed(effect: CheckEffect, count: number): boolean {
  switch (effect) {
    case "succeeds":
      return count === 1;
    case "decides":
      return count <= 1;
    case "fails":
      return count === 0;
    default:
      return unreachable(effect);
  }
}

/**
 * Essential Verse's check<fx>{e}: e's results are collected as all collects
 * them, and the count must suit fx. No result is a failure (allowed by
 * decides and fails); one result is the check's value, with its writes; any
 * other count is an error, as a stuck check is in the authors' rewriter.
 */
function checkInto(
  state: SearchState,
  store: Store,
  request: Extract<SearchRequest, { kind: "check" }>,
  destination: Value,
): Extract<Transition, { kind: "progress" | "blocked" | "failure" | "error" }> {
  if (state.branches.some((branch) => branch.status === "stuck")) {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "check waits: an inner branch is blocked, so its results are not complete yet.",
      },
    };
  }
  const successes = state.branches.filter((branch) => branch.status === "succeeded");
  const count = successes.length;
  const checked = codeSnippet(request);
  if (!countAllowed(request.effect, count)) {
    const results = successes.map((branch) => formatValue(branch.store, branch.output));
    const gave =
      count === 0
        ? "no result"
        : `${count} ${count === 1 ? "result" : "results"} (${results.join(", ")})`;
    return {
      kind: "error",
      message: `${checked} gave ${gave}, but its results must ${checkNeeds(request.effect)}.`,
    };
  }
  const [winner] = successes;
  if (winner === undefined) {
    return { kind: "failure", message: `${checked} has no result, so it fails.` };
  }
  const importer = answerImporter(winner.store, store);
  const value = importer.importValue(winner.output);
  if (winner.store.written.size > 0) importer.commitHeap();
  return {
    kind: "progress",
    message: `${checked} gives its one result, ${formatValue(winner.store, winner.output)}${keptWrites(winner)}.`,
    operations: [{ kind: "unify", left: destination, right: value }],
  };
}

function createTask(
  state: SearchState,
  created: number,
  operation: Operation,
  parent: Pick<Task, "source" | "frame" | "origin">,
  opensBody = false,
): Task {
  // New work receives a new identity even if it shares a source range with its parent.
  // Copied pending work keeps its identity, qualified by the containing branch's ID.
  const source =
    operation.kind === "evaluate" ? (operation.expression.source ?? null) : parent.source;
  // A function body starts a new frame; any other work stays in its parent's.
  const frame = operation.kind === "evaluate" && operation.frame ? operation.frame : parent.frame;
  return {
    id: state.nextTaskId++,
    created,
    operation,
    source,
    frame,
    origin: parent.origin,
    opensBody,
    waiting: null,
  };
}

function nextStep(state: SearchState): MachineSnapshot["nextStep"] {
  const branch = nextBranch(state);
  if (!branch) return null;
  if (branch.work.length === 0) return { kind: "complete", branchId: branch.id };
  // Inspect only: do not execute work to predict whether an attempt will succeed.
  const candidate = branch.work.find((pending) => needsAttempt(pending, branch.revision));
  return candidate
    ? { kind: "attempt", branchId: branch.id, taskId: candidate.id }
    : { kind: "stuck", branchId: branch.id };
}

interface EventDetails {
  readonly kind: StepEvent["kind"];
  readonly operation: StepEvent["operation"];
  readonly resumed: boolean;
  readonly message: string;
  readonly source?: SourceRange | null;
  readonly taskId?: number | null;
  readonly internal?: boolean;
  readonly searchEvent?: StepEvent;
  readonly searchKind?: SearchKind;
  readonly bodyStart?: boolean;
  readonly frame?: string | null;
  /** Unbound cells before the step; any of them now bound is reported. */
  readonly unboundBefore?: ReadonlySet<number>;
}

function recordEvent(state: SearchState, branch: Branch, details: EventDetails): StepEvent {
  state.steps++;
  const internal = details.internal ?? false;
  const event = {
    step: state.steps,
    branchId: branch.id,
    kind: details.kind,
    operation: details.operation,
    resumed: details.resumed,
    // Truncated code at the end of a message already ends in an ellipsis.
    message: details.message.replace(/…\.$/, "…"),
    source: details.source ?? null,
    taskId: details.taskId ?? null,
    internal,
    bound: newlyBound(branch.store, details.unboundBefore),
    // Fork children inherit the parent's fork event as their last step.
    branchStart: branch.lastStep === null || branch.lastStep.branchId !== branch.id,
    bodyStart: details.bodyStart ?? false,
    frame: details.frame ?? null,
    ...(details.searchEvent ? { searchEvent: details.searchEvent } : {}),
    ...(details.searchKind ? { searchKind: details.searchKind } : {}),
  };
  branch.lastStep = event;
  if (!internal) branch.lastVisibleStep = event;
  return event;
}

function unboundCells(store: Store): ReadonlySet<number> {
  return new Set([...store.cells].flatMap(([id, cell]) => (cell.binding === null ? [id] : [])));
}

function newlyBound(
  store: Store,
  unboundBefore: ReadonlySet<number> | undefined,
): StepEvent["bound"] {
  if (unboundBefore === undefined) return [];
  return [...unboundBefore].flatMap((id) => {
    const cell = store.cells.get(id);
    return cell && cell.binding !== null ? [{ id, name: cell.name }] : [];
  });
}
