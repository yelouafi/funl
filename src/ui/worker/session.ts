import type { Expression } from "../../ast.ts";
import { Machine } from "../../machine.ts";
import type { RunResult, StepEvent } from "../../machine.ts";
import { parse } from "../../parser.ts";
import { findExample, initialExampleId } from "../catalog.ts";
import type { ExampleId } from "../catalog.ts";
import { isKeyEvent } from "../eventSignificance.ts";
import type { Command, DebuggerState, HistoryState } from "./protocol.ts";

/** The worker owns the machine. React receives printable snapshots and event deltas only. */
export class DebuggerSession {
  private machine: Machine | null = null;
  private program: Expression | null = null;
  private exampleId: ExampleId = initialExampleId;

  execute(command: Command): DebuggerState {
    if (command.kind === "reset") {
      this.program = parse(findExample(command.exampleId).source);
      this.machine = new Machine(this.program);
      this.exampleId = command.exampleId;
      return {
        exampleId: this.exampleId,
        status: "ready",
        snapshot: this.machine.snapshot(),
        next: this.machine.peek(),
        events: [],
        answers: [],
      };
    }
    if (this.machine === null) throw new Error("Select an example before execution.");
    if (
      command.kind === "run" &&
      (!Number.isSafeInteger(command.budget) || command.budget < 1 || command.budget > 10_000)
    ) {
      throw new Error("Run budget must be between 1 and 10,000 steps.");
    }

    let result: RunResult;
    let skipLimitReached = false;
    if (command.kind === "run") {
      result = this.machine.run(command.budget);
    } else {
      const events: StepEvent[] = [];
      const stopsBefore = (event: StepEvent): boolean =>
        command.granularity === "key"
          ? isKeyEvent(event)
          : command.showInternalSteps === true || !event.internal;
      // Like a conventional debugger, stop *before* the transition of interest, so
      // the next pending task is the one the following Step executes. Always run
      // the pending transition, then continue while the next one is not a stop.
      // Bound automatic work so a Step remains interruptible via worker reset.
      for (let count = 0; count < 10_000; count++) {
        const event = this.machine.step();
        if (event === null) break;
        events.push(event);
        const next = this.machine.peek();
        if (next === null || stopsBefore(next)) break;
        if (count === 9_999) skipLimitReached = true;
      }
      result = { ...this.machine.run(0), events };
    }
    return {
      exampleId: this.exampleId,
      status:
        result.status === "limited" && command.kind === "step" && !skipLimitReached
          ? "paused"
          : result.status,
      snapshot: result.snapshot,
      next: this.machine.peek(),
      events: result.events,
      answers: result.answers.map(({ branchId, text }) => ({ branchId, text })),
    };
  }

  /**
   * Machines are deterministic, so replaying a fresh machine for `step`
   * transitions reproduces the state after that step exactly. Replay keeps the
   * live machine untouched and avoids retaining a snapshot for every step.
   */
  inspect(step: number): HistoryState {
    if (this.machine === null || this.program === null) {
      throw new Error("Select an example before inspecting history.");
    }
    const live = this.machine.snapshot().steps;
    if (!Number.isSafeInteger(step) || step < 0 || step > live) {
      throw new Error(`History step must be between 0 and ${live}.`);
    }
    const machine = new Machine(this.program);
    const replay = machine.run(step);
    return {
      next: machine.peek(),
      exampleId: this.exampleId,
      status: replay.status === "limited" ? (step === 0 ? "ready" : "paused") : replay.status,
      snapshot: replay.snapshot,
      answers: replay.answers.map(({ branchId, text }) => ({ branchId, text })),
    };
  }
}
