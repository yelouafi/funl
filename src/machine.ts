import { freeVariables, validateScope } from "./ast.ts";
import type { Expression } from "./ast.ts";
import { executeOperation, mayChoose } from "./evaluator.ts";
import type { Blocker, Environment, Operation, Transition, Value, Variable } from "./runtime.ts";
import {
  captureEnvironment,
  cloneStore,
  createStore,
  formatValue,
  freshVariable,
  importValue,
  resolveValue,
  refreshOuterBindings,
} from "./store.ts";
import type { Store } from "./store.ts";
import type { SourceRange } from "./source.ts";
import { describeOperation } from "./describe.ts";
import { isBookkeeping } from "./bookkeeping.ts";

type BranchStatus = "running" | "succeeded" | "failed" | "stuck";

interface Task {
  readonly id: number;
  readonly operation: Operation;
  readonly source: SourceRange | null;
  waiting: { readonly revision: number; readonly blocker: Blocker } | null;
}

interface Branch {
  readonly id: string;
  readonly store: Store;
  readonly output: Variable;
  readonly work: Task[];
  readonly searches: Map<
    number,
    { readonly source: SourceRange | null; readonly state: SearchState }
  >;
  revision: number;
  status: BranchStatus;
  diagnostic: string | null;
  lastStep: StepEvent | null;
  lastVisibleStep: StepEvent | null;
}

export interface StepEvent {
  readonly step: number;
  readonly branchId: string;
  readonly kind: "progress" | "suspend" | "fork" | "succeeded" | "failed" | "stuck" | "search";
  /** A child transition belongs to its local branch, not the enclosing branch. */
  readonly searchEvent?: StepEvent;
  readonly operation: Operation["kind"] | null;
  readonly resumed: boolean;
  readonly message: string;
  /** Origin of the executed task; branch-wide completion/stuck events have none. */
  readonly source: SourceRange | null;
  /** Identity of the attempted task; null for branch-wide transitions. */
  readonly taskId: number | null;
  readonly internal: boolean;
}

export interface Answer {
  readonly branchId: string;
  readonly value: Value;
  readonly text: string;
}

export interface BranchSnapshot {
  readonly id: string;
  readonly status: BranchStatus;
  readonly output: string;
  readonly diagnostic: string | null;
  /** Retained independently of the UI's bounded trace. Children inherit the fork event. */
  readonly lastStep: StepEvent | null;
  readonly lastVisibleStep: StepEvent | null;
  readonly searches?: readonly {
    readonly taskId: number;
    readonly source: SourceRange | null;
    readonly snapshot: MachineSnapshot;
  }[];
  readonly bindings: readonly {
    readonly id: number;
    readonly name: string;
    readonly binding: string | null;
    readonly aliasOf: number | null;
    readonly outerId?: number;
  }[];
  readonly work: readonly {
    readonly id: number;
    readonly internal: boolean;
    readonly operation: Operation["kind"];
    readonly description: string;
    readonly waiting: Blocker | null;
    readonly source: SourceRange | null;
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
  readonly status: "complete" | "stuck" | "limited";
  /** Only the ordered prefix before any unresolved branch is published. */
  readonly answers: readonly Answer[];
  readonly events: readonly StepEvent[];
  readonly snapshot: MachineSnapshot;
}

interface SearchState {
  readonly branches: Branch[];
  steps: number;
  nextTaskId: number;
}

function needsAttempt(task: Task, revision: number): boolean {
  return task.waiting?.revision !== revision;
}

/** Public execution API; each nested search owns the same plain state shape. */
export class Machine {
  private readonly state: SearchState;

  constructor(expression: Expression) {
    validateScope(expression);
    this.state = createSearch(expression);
  }

  /** Perform one observable transition, including at most one inner transition. */
  step(): StepEvent | null {
    return stepSearch(this.state);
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
  expression: Expression,
  outerStore?: Store,
  outerEnvironment: Environment = new Map(),
): SearchState {
  const state: SearchState = { branches: [], steps: 0, nextTaskId: 0 };
  const store = createStore();
  const output = freshVariable(store, "$result");
  const names = freeVariables(expression);
  const captures = new Map([...outerEnvironment].filter(([name]) => names.has(name)));
  const environment = outerStore
    ? captureEnvironment(outerStore, store, captures)
    : new Map<string, number>();
  state.branches.push({
    id: "root",
    store,
    output,
    work: [createTask(state, { kind: "evaluate", expression, environment, destination: output })],
    revision: 0,
    status: "running",
    diagnostic: null,
    searches: new Map(),
    lastStep: null,
    lastVisibleStep: null,
  });
  return state;
}

/** Refresh information only from the immediate parent. A stuck branch becomes
 * runnable only when a captured cell actually acquires a binding. */
function refreshSearch(state: SearchState, outerStore: Store): void {
  for (const branch of state.branches) {
    if (branch.status === "failed") continue;
    if (!refreshOuterBindings(outerStore, branch.store)) continue;
    branch.revision++;
    if (branch.status === "stuck") {
      branch.status = "running";
      branch.diagnostic = null;
    }
  }
}

function cloneSearches(branch: Branch): Branch["searches"] {
  return new Map(
    [...branch.searches].map(([id, search]) => [
      id,
      {
        source: search.source,
        state: cloneSearch(search.state),
      },
    ]),
  );
}

function cloneSearch(state: SearchState): SearchState {
  return {
    steps: state.steps,
    nextTaskId: state.nextTaskId,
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

function stepSearch(state: SearchState): StepEvent | null {
  const branchIndex = state.branches.findIndex((branch) => branch.status === "running");
  const branch = state.branches[branchIndex];
  if (branch === undefined) return null;

  if (branch.work.length === 0) {
    branch.status = "succeeded";
    return recordEvent(
      state,
      branch,
      "succeeded",
      null,
      false,
      `Return ${formatValue(branch.store, branch.output)}.`,
    );
  }

  let choiceAllowed = true;
  for (const [index, current] of branch.work.entries()) {
    const previousWait = current.waiting;
    if (!needsAttempt(current, branch.revision)) {
      choiceAllowed = choiceAllowed && !mayChoose(current.operation);
      continue;
    }

    const internal = isBookkeeping(branch.store, current.operation);
    let transition = executeOperation(branch.store, current.operation, choiceAllowed);
    if (transition.kind === "collect") {
      const search = branch.searches.get(current.id)?.state;
      if (!search) {
        branch.searches.set(current.id, {
          source: current.source,
          state: createSearch(transition.body, branch.store, transition.environment),
        });
        branch.revision++;
        return recordEvent(
          state,
          branch,
          "progress",
          "evaluate",
          false,
          "Start a local all search.",
          current.source,
          current.id,
        );
      }
      // Advance only one child transition. A divergent search must remain
      // interruptible, including when nested under several all boundaries.
      refreshSearch(search, branch.store);
      const event = stepSearch(search);
      if (event) {
        current.waiting = null;
        branch.revision++;
        return recordEvent(
          state,
          branch,
          "search",
          "evaluate",
          previousWait !== null || event.resumed,
          `all · ${event.branchId}: ${event.message}`,
          event.source,
          current.id,
          event.internal,
          event,
        );
      }
      transition = collectInto(search, branch.store, transition.destination);
    }
    if (transition.kind === "blocked") {
      current.waiting = { revision: branch.revision, blocker: transition.blocker };
      if (previousWait === null) {
        return recordEvent(
          state,
          branch,
          "suspend",
          current.operation.kind,
          false,
          transition.blocker.message,
          current.source,
          current.id,
        );
      }
      choiceAllowed = choiceAllowed && !mayChoose(current.operation);
      continue;
    }

    if (transition.kind === "failure") {
      branch.status = "failed";
      branch.diagnostic = transition.message;
      return recordEvent(
        state,
        branch,
        "failed",
        current.operation.kind,
        previousWait !== null,
        transition.message,
        current.source,
        current.id,
      );
    }

    if (transition.kind === "fork") {
      const event = recordEvent(
        state,
        branch,
        "fork",
        current.operation.kind,
        previousWait !== null,
        `Fork into ${transition.alternatives.length} ordered alternatives.`,
        current.source,
        current.id,
      );
      const children = transition.alternatives.map((alternative, position): Branch => ({
        id: `${branch.id}.${position}`,
        store: cloneStore(branch.store),
        searches: cloneSearches(branch),
        output: branch.output,
        work: [
          ...branch.work.slice(0, index).map((pending) => ({ ...pending })),
          ...alternative.map((operation) => createTask(state, operation, current.source)),
          ...branch.work.slice(index + 1).map((pending) => ({ ...pending })),
        ],
        // Every child must reconsider inherited suspension, including choice barriers.
        revision: branch.revision + 1,
        status: "running",
        diagnostic: null,
        lastStep: event,
        lastVisibleStep: event,
      }));
      state.branches.splice(branchIndex, 1, ...children);
      return event;
    }

    branch.work.splice(
      index,
      1,
      ...transition.operations.map((operation) => createTask(state, operation, current.source)),
    );
    branch.revision++;
    return recordEvent(
      state,
      branch,
      "progress",
      current.operation.kind,
      previousWait !== null,
      transition.message,
      current.source,
      current.id,
      internal,
    );
  }

  branch.status = "stuck";
  branch.diagnostic = "No runnable work remains; required computations are still blocked.";
  return recordEvent(state, branch, "stuck", null, false, branch.diagnostic);
}

function searchAnswers(state: SearchState): readonly Answer[] {
  const answers: Answer[] = [];
  for (const branch of state.branches) {
    if (branch.status === "running" || branch.status === "stuck") break;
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
              source: search.source,
              snapshot: snapshotSearch(search.state),
            })),
          }),
      bindings: [...branch.store.cells].map(([id, cell]) => ({
        id,
        name: cell.name,
        binding: cell.binding === null ? null : formatValue(branch.store, cell.binding),
        aliasOf: cell.binding?.kind === "variable" ? cell.binding.id : null,
        ...outerBindingInfo(branch.store, id),
      })),
      work: branch.work.map((pending) => ({
        id: pending.id,
        internal: isBookkeeping(branch.store, pending.operation),
        operation: pending.operation.kind,
        description: describeOperation(branch.store, pending.operation),
        waiting: pending.waiting?.blocker ?? null,
        source: pending.source,
      })),
    })),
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
        message: "all is waiting for a stuck inner branch; its results are not complete.",
      },
    };
  }
  const items = state.branches
    .filter((branch) => branch.status === "succeeded")
    .map((branch) => importValue(branch.store, store, branch.output));
  return {
    kind: "progress",
    message: `Collect ${items.length} results into one tuple.`,
    operations: [{ kind: "unify", left: destination, right: { kind: "tuple", items } }],
  };
}

function createTask(
  state: SearchState,
  operation: Operation,
  origin: SourceRange | null = null,
): Task {
  // New work receives a new identity even if it shares a source range with its parent.
  // Copied pending work keeps its identity, qualified by the containing branch's ID.
  const source = operation.kind === "evaluate" ? (operation.expression.source ?? null) : origin;
  return { id: state.nextTaskId++, operation, source, waiting: null };
}

function nextStep(state: SearchState): MachineSnapshot["nextStep"] {
  const branch = state.branches.find((candidate) => candidate.status === "running");
  if (!branch) return null;
  if (branch.work.length === 0) return { kind: "complete", branchId: branch.id };
  // Inspect only: do not execute work to predict whether an attempt will succeed.
  const candidate = branch.work.find((pending) => needsAttempt(pending, branch.revision));
  return candidate
    ? { kind: "attempt", branchId: branch.id, taskId: candidate.id }
    : { kind: "stuck", branchId: branch.id };
}

function recordEvent(
  state: SearchState,
  branch: Branch,
  kind: StepEvent["kind"],
  operation: StepEvent["operation"],
  resumed: boolean,
  message: string,
  source: SourceRange | null = null,
  taskId: number | null = null,
  internal = false,
  searchEvent?: StepEvent,
): StepEvent {
  state.steps++;
  const event = {
    step: state.steps,
    branchId: branch.id,
    kind,
    operation,
    resumed,
    message,
    source,
    taskId,
    internal,
    ...(searchEvent ? { searchEvent } : {}),
  };
  branch.lastStep = event;
  if (!internal) branch.lastVisibleStep = event;
  return event;
}
