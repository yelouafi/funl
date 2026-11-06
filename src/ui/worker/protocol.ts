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

export type WorkerRequest = Command & { readonly requestId: number };

export interface DebuggerState {
  readonly exampleId: ExampleId;
  readonly status: "ready" | "paused" | "complete" | "stuck" | "limited";
  readonly snapshot: MachineSnapshot;
  readonly events: readonly StepEvent[];
  readonly answers: readonly { readonly branchId: string; readonly text: string }[];
}

export type WorkerResponse =
  | { readonly kind: "state"; readonly requestId: number; readonly state: DebuggerState }
  | { readonly kind: "error"; readonly requestId: number; readonly message: string };
