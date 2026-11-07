import type { StepEvent } from "../machine.ts";

/**
 * Step stops *before* a stop event: the state after `stop.step - 1`, where that
 * event is the next transition. History navigation lands on the same states.
 * Step numbers name the state after that transition; step 0 is the initial
 * state. The trace keeps a bounded suffix, so stops before it fall back to 0.
 */
export function previousStop(
  trace: readonly StepEvent[],
  step: number,
  isStop: (event: StepEvent) => boolean,
): number {
  for (let index = trace.length - 1; index >= 0; index--) {
    const event = trace[index];
    if (event !== undefined && event.step <= step && isStop(event)) return event.step - 1;
  }
  return 0;
}

/** The recorded state just before the next stop, or null if that is not recorded. */
export function nextStop(
  trace: readonly StepEvent[],
  step: number,
  isStop: (event: StepEvent) => boolean,
): number | null {
  const event = trace.find((item) => item.step > step + 1 && isStop(item));
  return event ? event.step - 1 : null;
}

/**
 * The transitions that produced the state after `step`: the latest stop event at
 * or before it, followed by the non-stop work a Step runs after it. Without an
 * earlier stop (the first Step), everything up to `step` belongs to the batch.
 */
export function stepBatch(
  trace: readonly StepEvent[],
  step: number,
  isStop: (event: StepEvent) => boolean,
): readonly StepEvent[] {
  const upTo = trace.filter((event) => event.step <= step);
  let start = 0;
  for (let index = upTo.length - 1; index >= 0; index--) {
    const event = upTo[index];
    if (event !== undefined && isStop(event)) {
      start = index;
      break;
    }
  }
  return upTo.slice(start);
}
