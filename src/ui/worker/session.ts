import { Machine } from "../../machine.ts";
import type { RunResult, StepEvent } from "../../machine.ts";
import { parse } from "../../parser.ts";
import { findExample, initialExampleId } from "../catalog.ts";
import type { ExampleId } from "../catalog.ts";
import { isKeyEvent } from "../eventSignificance.ts";
import type { Command, DebuggerState } from "./protocol.ts";

/** The worker owns the machine. React receives printable snapshots and event deltas only. */
export class DebuggerSession {
  private machine: Machine | null = null;
  private exampleId: ExampleId = initialExampleId;

  execute(command: Command): DebuggerState {
    if (command.kind === "reset") {
      this.machine = new Machine(parse(findExample(command.exampleId).source));
      this.exampleId = command.exampleId;
      return {
        exampleId: this.exampleId,
        status: "ready",
        snapshot: this.machine.snapshot(),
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
      const stopsAt = (event: StepEvent): boolean =>
        command.granularity === "key"
          ? isKeyEvent(event)
          : command.showInternalSteps === true || !event.internal;
      // Keep every raw event for inspection, but stop at the requested transition.
      // Bound automatic work so a Step remains interruptible via worker reset.
      for (let count = 0; count < 10_000; count++) {
        const event = this.machine.step();
        if (event === null) break;
        events.push(event);
        if (stopsAt(event)) break;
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
      events: result.events,
      answers: result.answers.map(({ branchId, text }) => ({ branchId, text })),
    };
  }
}
