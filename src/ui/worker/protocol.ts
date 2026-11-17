import type { MachineSnapshot, StepEvent } from "../../machine.ts";
import type { Verdicts } from "../../verdicts.ts";
import type { ExampleId } from "../catalog.ts";

export type Command =
  | {
      readonly kind: "reset";
      readonly exampleId: ExampleId;
      /** The program to run, edited or shared; absent runs the example as written. */
      readonly source?: string;
      /**
       * Step the verification of this declared function (`FunctionVerdict.id`)
       * along with the program; absent or null runs the program alone.
       */
      readonly verifying?: number | null;
    }
  | {
      readonly kind: "step";
      /** `key` stops at the next key event; `single` at the next shown transition. */
      readonly granularity?: "key" | "single";
      readonly showInternalSteps?: boolean;
    }
  | { readonly kind: "run"; readonly budget: number };

/** Rebuild the state after `step` transitions without touching the live machine. */
export interface InspectRequest {
  readonly kind: "inspect";
  readonly step: number;
}

export type WorkerRequest = (Command | InspectRequest) & { readonly requestId: number };

export interface DebuggerState {
  readonly exampleId: ExampleId;
  /** The program this machine runs. */
  readonly source: string;
  /** The declared function whose verification this machine also runs; null for a plain run. */
  readonly verifying: number | null;
  /** What verify finds of the program, computed once when it is loaded. */
  readonly verdicts: Verdicts;
  readonly status: "ready" | "paused" | "complete" | "stuck" | "error" | "limited";
  readonly snapshot: MachineSnapshot;
  /** What the next transition will do, from a lookahead on a copy; null when done. */
  readonly next: StepEvent | null;
  readonly events: readonly StepEvent[];
  readonly answers: readonly { readonly branchId: string; readonly text: string }[];
}

/** A past state: the same view data as the live state, without new trace events. */
export type HistoryState = Omit<DebuggerState, "events">;

export type WorkerResponse =
  | { readonly kind: "state"; readonly requestId: number; readonly state: DebuggerState }
  | { readonly kind: "history"; readonly requestId: number; readonly history: HistoryState }
  | { readonly kind: "error"; readonly requestId: number; readonly message: string };
