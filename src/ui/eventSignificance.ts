import type { StepEvent } from "../machine.ts";
import { isInternalName } from "./variableNames.ts";

/** A search event wraps the transition that actually happened inside `all`. */
export function innermostEvent(event: StepEvent): StepEvent {
  return event.searchEvent ? innermostEvent(event.searchEvent) : event;
}

/** Operations whose progress is a computation the program text asked for. */
const computations: ReadonlySet<StepEvent["operation"]> = new Set([
  "arithmetic",
  "compare",
  "apply",
]);

/**
 * Key events change what the program knows or which branches exist: a source
 * variable (not one the lowering made) gets a value, a primitive computes, work waits or resumes, a choice
 * forks, a branch starts (so each alternative opens with its first task
 * pending, like the program does at step 0), the body an if selected starts
 * (so it is seen pending after the decision), or a branch ends. Scheduling and wiring steps between them are not key.
 * This is a debugger presentation choice; the machine counts every transition.
 */
export function isKeyEvent(event: StepEvent): boolean {
  if (event.internal) return false;
  if (event.resumed) return true;
  const inner = innermostEvent(event);
  if (inner.branchStart || inner.bodyStart) return true;
  if (inner.kind !== "progress") return true;
  if (computations.has(inner.operation)) return true;
  // A source variable's value changes, directly or through the unknowns it reaches,
  // unless it only now reads as one of the lowering's hidden unknowns.
  return inner.changed.some(
    (variable) =>
      !isInternalName(variable.name) &&
      !(variable.unknownAs !== null && isInternalName(variable.unknownAs)),
  );
}
