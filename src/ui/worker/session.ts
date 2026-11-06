import { examples } from "../../examples.ts";
import { Machine } from "../../machine.ts";
import type { ExampleId } from "../catalog.ts";
import type { Command, DebuggerState } from "./protocol.ts";

/** The worker owns the machine. React receives printable snapshots and event deltas only. */
export class DebuggerSession {
  private machine: Machine | null = null;
  private exampleId: ExampleId = "constrainedSum";

  execute(command: Command): DebuggerState {
    if (command.kind === "reset") {
      this.machine = new Machine(examples[command.exampleId]);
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

    const result = this.machine.run(command.kind === "step" ? 1 : command.budget);
    return {
      exampleId: this.exampleId,
      status: result.status === "limited" && command.kind === "step" ? "paused" : result.status,
      snapshot: result.snapshot,
      events: result.events,
      answers: result.answers.map(({ branchId, text }) => ({ branchId, text })),
    };
  }
}
