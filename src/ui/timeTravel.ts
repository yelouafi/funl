import type { StepEvent } from "../machine.ts";

/**
 * History navigation stops at the same events as forward stepping. Step numbers
 * name the state after that transition; step 0 is the initial state. The trace
 * keeps a bounded suffix, so stops before it fall back to the initial state.
 */
export function previousStop(
  trace: readonly StepEvent[],
  step: number,
  isStop: (event: StepEvent) => boolean,
): number {
  for (let index = trace.length - 1; index >= 0; index--) {
    const event = trace[index];
    if (event !== undefined && event.step < step && isStop(event)) return event.step;
  }
  return 0;
}

/** The next recorded stop after `step`, or null if none has happened yet. */
export function nextStop(
  trace: readonly StepEvent[],
  step: number,
  isStop: (event: StepEvent) => boolean,
): number | null {
  return trace.find((event) => event.step > step && isStop(event))?.step ?? null;
}
