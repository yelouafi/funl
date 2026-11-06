import { validateScope } from "./ast.ts";
import type { Expression } from "./ast.ts";
import { executeOperation, mayChoose } from "./evaluator.ts";
import type { Blocker, Operation, Value, Variable } from "./runtime.ts";
import { cloneStore, createStore, formatValue, freshVariable, resolveValue } from "./store.ts";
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
  revision: number;
  status: BranchStatus;
  diagnostic: string | null;
  lastStep: StepEvent | null;
  lastVisibleStep: StepEvent | null;
}

export interface StepEvent {
  readonly step: number;
  readonly branchId: string;
  readonly kind: "progress" | "suspend" | "fork" | "succeeded" | "failed" | "stuck";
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
  readonly bindings: readonly {
    readonly id: number;
    readonly name: string;
    readonly binding: string | null;
    readonly aliasOf: number | null;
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

function needsAttempt(task: Task, revision: number): boolean {
  return task.waiting?.revision !== revision;
}

/**
 * A small, mutable machine with immutable syntax/values and branch-owned stores.
 * Work stays in source order even when earlier operations suspend.
 */
export class Machine {
  private readonly branches: Branch[];
  private steps = 0;
  private nextTaskId = 0;

  constructor(expression: Expression) {
    validateScope(expression);
    const store = createStore();
    const output = freshVariable(store, "$result");
    this.branches = [
      {
        id: "root",
        store,
        output,
        work: [
          this.createTask({
            kind: "evaluate",
            expression,
            environment: new Map(),
            destination: output,
          }),
        ],
        revision: 0,
        status: "running",
        diagnostic: null,
        lastStep: null,
        lastVisibleStep: null,
      },
    ];
  }

  /** Perform one observable transition. Null means that no branch can run. */
  step(): StepEvent | null {
    const branchIndex = this.branches.findIndex((branch) => branch.status === "running");
    const branch = this.branches[branchIndex];
    if (branch === undefined) return null;

    if (branch.work.length === 0) {
      branch.status = "succeeded";
      return this.event(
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
      const transition = executeOperation(branch.store, current.operation, choiceAllowed);
      if (transition.kind === "blocked") {
        current.waiting = { revision: branch.revision, blocker: transition.blocker };
        if (previousWait === null) {
          return this.event(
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
        return this.event(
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
        const event = this.event(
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
          output: branch.output,
          work: [
            ...branch.work.slice(0, index).map((pending) => ({ ...pending })),
            ...alternative.map((operation) => this.createTask(operation, current.source)),
            ...branch.work.slice(index + 1).map((pending) => ({ ...pending })),
          ],
          // Every child must reconsider inherited suspension, including choice barriers.
          revision: branch.revision + 1,
          status: "running",
          diagnostic: null,
          lastStep: event,
          lastVisibleStep: event,
        }));
        this.branches.splice(branchIndex, 1, ...children);
        return event;
      }

      branch.work.splice(
        index,
        1,
        ...transition.operations.map((operation) => this.createTask(operation, current.source)),
      );
      branch.revision++;
      return this.event(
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
    return this.event(branch, "stuck", null, false, branch.diagnostic);
  }

  /** The budget is additional steps for this call; a limited machine can be resumed. */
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
    const status = this.branches.some((branch) => branch.status === "running")
      ? "limited"
      : this.branches.some((branch) => branch.status === "stuck")
        ? "stuck"
        : "complete";
    return { status, answers: this.answers(), events, snapshot: this.snapshot() };
  }

  /** Completed branches after a stuck branch remain inspectable but are not an ordered prefix. */
  answers(): readonly Answer[] {
    const answers: Answer[] = [];
    for (const branch of this.branches) {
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

  snapshot(): MachineSnapshot {
    return {
      steps: this.steps,
      nextStep: this.nextStep(),
      branches: this.branches.map((branch) => ({
        id: branch.id,
        status: branch.status,
        output: formatValue(branch.store, branch.output),
        diagnostic: branch.diagnostic,
        lastStep: branch.lastStep,
        lastVisibleStep: branch.lastVisibleStep,
        bindings: [...branch.store.cells].map(([id, cell]) => ({
          id,
          name: cell.name,
          binding: cell.binding === null ? null : formatValue(branch.store, cell.binding),
          aliasOf: cell.binding?.kind === "variable" ? cell.binding.id : null,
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

  private createTask(operation: Operation, origin: SourceRange | null = null): Task {
    // New work receives a new identity even if it shares a source range with its parent.
    // Copied pending work keeps its identity, qualified by the containing branch's ID.
    const source = operation.kind === "evaluate" ? (operation.expression.source ?? null) : origin;
    return { id: this.nextTaskId++, operation, source, waiting: null };
  }

  private nextStep(): MachineSnapshot["nextStep"] {
    const branch = this.branches.find((candidate) => candidate.status === "running");
    if (!branch) return null;
    if (branch.work.length === 0) return { kind: "complete", branchId: branch.id };
    // Inspect only: do not execute work to predict whether an attempt will succeed.
    const candidate = branch.work.find((pending) => needsAttempt(pending, branch.revision));
    return candidate
      ? { kind: "attempt", branchId: branch.id, taskId: candidate.id }
      : { kind: "stuck", branchId: branch.id };
  }

  private event(
    branch: Branch,
    kind: StepEvent["kind"],
    operation: StepEvent["operation"],
    resumed: boolean,
    message: string,
    source: SourceRange | null = null,
    taskId: number | null = null,
    internal = false,
  ): StepEvent {
    this.steps++;
    const event = {
      step: this.steps,
      branchId: branch.id,
      kind,
      operation,
      resumed,
      message,
      source,
      taskId,
      internal,
    };
    branch.lastStep = event;
    if (!internal) branch.lastVisibleStep = event;
    return event;
  }
}
