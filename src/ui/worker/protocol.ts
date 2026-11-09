import type { MachineSnapshot, StepEvent } from "../../machine.ts";
import type { ExampleId } from "../catalog.ts";

export type Command =
  | { readonly kind: "reset"; readonly exampleId: ExampleId }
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
