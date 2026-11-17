import type { Expression } from "../../ast.ts";
import { infer } from "../../infer.ts";
import type { Inference } from "../../infer.ts";
import { Machine } from "../../machine.ts";
import type { RunResult, StepEvent } from "../../machine.ts";
import { parse } from "../../parser.ts";
import { VERDICT_LIMITS, verdicts } from "../../verdicts.ts";
import type { Verdicts } from "../../verdicts.ts";
import { declaredFunctions, verifyingMachine } from "../../verify.ts";
import { findExample } from "../catalog.ts";
import type { ExampleId } from "../catalog.ts";
import { isKeyEvent } from "../eventSignificance.ts";
import type { Command, DebuggerState, HistoryState } from "./protocol.ts";

/** What a session keeps of the program it loaded. */
interface Loaded {
  readonly exampleId: ExampleId;
  readonly source: string;
  readonly program: Expression;
  readonly inference: Inference;
  readonly verdicts: Verdicts;
  /** The declared function whose verification the machine also runs; null for a plain run. */
  readonly verifying: number | null;
}

/** The worker owns the machine. React receives printable snapshots and event deltas only. */
export class DebuggerSession {
  private machine: Machine | null = null;
  private loaded: Loaded | null = null;

  execute(command: Command): DebuggerState {
    if (command.kind === "reset") {
      const source = command.source ?? findExample(command.exampleId).source;
      const program = parse(source);
      const inference = infer(program);
      const verifying = command.verifying ?? null;
      if (verifying !== null && declaredFunctions(program)[verifying] === undefined) {
        throw new Error("No such declared function to verify.");
      }
      this.loaded = {
        exampleId: command.exampleId,
        source,
        program,
        inference,
        verdicts: verdicts(program, { source }),
        verifying,
      };
      this.machine = newMachine(this.loaded);
      return {
        ...shared(this.loaded),
        status: "ready",
        snapshot: this.machine.snapshot(),
        next: this.machine.peek(),
        events: [],
        answers: [],
      };
    }
    if (this.machine === null || this.loaded === null) {
      throw new Error("Select an example before execution.");
    }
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
      ...shared(this.loaded),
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
    if (this.machine === null || this.loaded === null) {
      throw new Error("Select an example before inspecting history.");
    }
    const live = this.machine.snapshot().steps;
    if (!Number.isSafeInteger(step) || step < 0 || step > live) {
      throw new Error(`History step must be between 0 and ${live}.`);
    }
    // The same kind of machine as the live one: a verification replays as it ran.
    const machine = newMachine(this.loaded);
    const replay = machine.run(step);
    return {
      ...shared(this.loaded),
      next: machine.peek(),
      status: replay.status === "limited" ? (step === 0 ? "ready" : "paused") : replay.status,
      snapshot: replay.snapshot,
      answers: replay.answers.map(({ branchId, text }) => ({ branchId, text })),
    };
  }
}

function shared({ exampleId, source, verifying, verdicts: found }: Loaded) {
  return { exampleId, source, verifying, verdicts: found };
}

/**
 * A plain machine, or one that also verifies the chosen function: the mode
 * `verify` runs, with the budgets the verdicts were found under, restricted
 * to that function so its worlds are the only verification in the tree.
 */
function newMachine({ program, verifying }: Loaded): Machine {
  if (verifying === null) return new Machine(program);
  const only = declaredFunctions(program)[verifying];
  if (only === undefined) throw new Error("No such declared function to verify.");
  return verifyingMachine(program, { ...VERDICT_LIMITS, only });
}
