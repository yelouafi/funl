/*
 * A run of the Machine for the oracles, bounded in steps and in the text of
 * a step, as boundedRun in src/verify.examples.ts is, with both bounds as
 * parameters: a run cut at the ordinary bounds is run again at larger ones
 * before it counts as cut. Used by the tests; it is not part of verify.
 */
import type { Expression } from "../ast.ts";
import { Machine } from "../machine.ts";
import type { RunResult } from "../machine.ts";

/** The ordinary bounds, and the larger ones a cut run is run again with. */
export const TEXT_LIMIT = 20_000;
export const RERUN_STEPS = 200_000;
export const RERUN_TEXT_LIMIT = 2_000_000;

/**
 * Run the program for at most `steps` steps; null where a step's text is
 * longer than `textLimit`, or the machine throws: such a run shows nothing.
 */
export function runBounded(
  program: Expression,
  steps: number,
  textLimit: number = TEXT_LIMIT,
): RunResult | null {
  try {
    const machine = new Machine(program);
    for (let count = 0; count < steps; count++) {
      const event = machine.step();
      if (event === null) break;
      if (event.message.length > textLimit) return null;
    }
    return machine.run(0);
  } catch {
    return null;
  }
}

/** Whether a run was cut short: by the step or text bound, or the machine's nesting limit. */
export function cutShort(result: RunResult | null): boolean {
  return result === null || result.status === "limited" || result.status === "error";
}
