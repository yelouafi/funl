import { validateScope } from "./ast.ts";
import type { Expression } from "./ast.ts";
import { executeOperation, mayChoose } from "./evaluator.ts";
import type { Blocker, Operation, Value, Variable } from "./runtime.ts";
import { cloneStore, createStore, formatValue, freshVariable, resolveValue } from "./store.ts";
import type { Store } from "./store.ts";

type BranchStatus = "running" | "succeeded" | "failed" | "stuck";

interface Task {
  readonly operation: Operation;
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
}

export interface StepEvent {
  readonly step: number;
  readonly branchId: string;
  readonly kind: "progress" | "suspend" | "fork" | "succeeded" | "failed" | "stuck";
  readonly operation: Operation["kind"] | null;
  readonly resumed: boolean;
  readonly message: string;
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
  readonly bindings: readonly {
    readonly id: number;
    readonly name: string;
    readonly binding: string | null;
    readonly aliasOf: number | null;
  }[];
  readonly work: readonly {
    readonly operation: Operation["kind"];
    readonly description: string;
    readonly waiting: Blocker | null;
  }[];
}

export interface MachineSnapshot {
  readonly steps: number;
  readonly branches: readonly BranchSnapshot[];
}

export interface RunResult {
  readonly status: "complete" | "stuck" | "limited";
  /** Only the ordered prefix before any unresolved branch is published. */
  readonly answers: readonly Answer[];
  readonly events: readonly StepEvent[];
  readonly snapshot: MachineSnapshot;
}

function task(operation: Operation): Task {
  return { operation, waiting: null };
}

/**
 * A small, mutable machine with immutable syntax/values and branch-owned stores.
 * Work stays in source order even when earlier operations suspend.
 */
export class Machine {
  private readonly branches: Branch[];
  private steps = 0;

  constructor(expression: Expression) {
    validateScope(expression);
    const store = createStore();
    const output = freshVariable(store, "$result");
    this.branches = [
      {
        id: "root",
        store,
        output,
        work: [task({ kind: "evaluate", expression, environment: new Map(), destination: output })],
        revision: 0,
        status: "running",
        diagnostic: null,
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
      if (previousWait?.revision === branch.revision) {
        choiceAllowed = choiceAllowed && !mayChoose(current.operation);
        continue;
      }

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
        );
      }

      if (transition.kind === "fork") {
        const children = transition.alternatives.map((alternative, position): Branch => ({
          id: `${branch.id}.${position}`,
          store: cloneStore(branch.store),
          output: branch.output,
          work: [
            ...branch.work.slice(0, index).map((pending) => ({ ...pending })),
            ...alternative.map(task),
            ...branch.work.slice(index + 1).map((pending) => ({ ...pending })),
          ],
          // Every child must reconsider inherited suspension, including choice barriers.
          revision: branch.revision + 1,
          status: "running",
          diagnostic: null,
        }));
        this.branches.splice(branchIndex, 1, ...children);
        return this.event(
          branch,
          "fork",
          current.operation.kind,
          previousWait !== null,
          `Fork into ${children.length} ordered alternatives.`,
        );
      }

      branch.work.splice(index, 1, ...transition.operations.map(task));
      branch.revision++;
      return this.event(
        branch,
        "progress",
        current.operation.kind,
        previousWait !== null,
        transition.message,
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
      branches: this.branches.map((branch) => ({
        id: branch.id,
        status: branch.status,
        output: formatValue(branch.store, branch.output),
        diagnostic: branch.diagnostic,
        bindings: [...branch.store.cells].map(([id, cell]) => ({
          id,
          name: cell.name,
          binding: cell.binding === null ? null : formatValue(branch.store, cell.binding),
          aliasOf: cell.binding?.kind === "variable" ? cell.binding.id : null,
        })),
        work: branch.work.map((pending) => ({
          operation: pending.operation.kind,
          description: describeOperation(branch.store, pending.operation),
          waiting: pending.waiting?.blocker ?? null,
        })),
      })),
    };
  }

  private event(
    branch: Branch,
    kind: StepEvent["kind"],
    operation: StepEvent["operation"],
    resumed: boolean,
    message: string,
  ): StepEvent {
    this.steps++;
    return { step: this.steps, branchId: branch.id, kind, operation, resumed, message };
  }
}

function describeOperation(store: Store, operation: Operation): string {
  const show = (value: Value): string => formatValue(store, value);
  switch (operation.kind) {
    case "evaluate":
      return `Evaluate ${operation.expression.kind} into ${show(operation.destination)}`;
    case "unify":
      return `${show(operation.left)} = ${show(operation.right)}`;
    case "arithmetic":
    case "compare":
      return `${show(operation.left)} ${operation.operator} ${show(operation.right)} → ${show(operation.destination)}`;
    case "apply":
      return `${show(operation.callee)}(${show(operation.argument)}) → ${show(operation.destination)}`;
    case "choose":
      return `${operation.alternatives.length} ordered alternatives`;
  }
}
