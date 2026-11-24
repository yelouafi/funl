/*
 * Rule D (docs/verify.md, "Verify's own approximations are never
 * evidence"): inside a verification, a step that changes something while
 * one of verify's own approximations is reached and unresolved, in the
 * stepping branch or in a branch around it up to its world, marks the
 * branch (Branch.tainted), and a world with such a branch says nothing.
 *
 * Why: whether a branch fails, is stuck or gives a result depends on the
 * order of its steps, not only on its choices and reference operations
 * (`w := outer; w = 1; w = 2` is stuck inside a search, `w = 1; w = 2;
 * w := outer` fails). An approximation stands for work a run carries on
 * at its place, which may bind, fork, fail or hold before the step verify
 * takes. So once verify has reached such work (the run would have started
 * its real work there), every later step may be one a run takes in
 * another order, or never; until then every step comes from earlier work,
 * as a run's does.
 *
 * The machine (stepBranch in src/machine.ts) asks inDoubt before a step's
 * changes land, and passes the answer down into the searches it steps
 * (outerDoubt), so a step inside an `all`, a `one`, an `if`, a for's
 * condition, a range's `assume` or the Skolemise chain counts the
 * approximations of every branch around it.
 */
import { eachMayUseReferences } from "./each.classes.ts";
import type { Branch, Task } from "./machine.state.ts";
import { within } from "./verify.worlds.ts";

/**
 * Whether a step of `current` (null for one of the branch as a whole) in
 * this branch is taken while some other work of it is one of verify's own
 * approximations, reached and unresolved. The approximation's own machinery
 * is not in doubt of it: the step of the approximation itself (its
 * decision, or a step of a search it runs: a range's alternatives, the
 * rounds and condition of a for checked per item kind, a skolemised
 * ascription's chain), and a call's matches beside its `opaque` step,
 * which run for real (by the call's identity). A second approximation
 * inside them still counts, in its own branch.
 */
export function inDoubt(branch: Branch, current: Task | null, references: boolean): boolean {
  if (branch.store.world === null) return false;
  return branch.work.some(
    (task) =>
      task !== current &&
      task.attempted &&
      !matchesOf(current, task) &&
      liveApproximation(branch, task, references),
  );
}

/** Whether `current` is one of the matches of the call `task` takes by declaration. */
function matchesOf(current: Task | null, task: Task): boolean {
  return (
    current !== null &&
    task.operation.kind === "opaque" &&
    within(current.calls, task.operation.call)
  );
}

/**
 * Whether a task is one of verify's own approximations, unresolved now:
 * read from the work's live state, never from the history Branch.tainted
 * keeps (which search endings and deliveries pass on). As
 * approximationPending in src/verify.worlds.ts, except that:
 *
 * - a search counts while a branch of it that is still running or stuck
 *   has such work, reached, of its own, or is marked;
 * - a for checked per item kind that ended stuck for good counts too
 *   where it answers the effect gate "doubtful", in a program with
 *   references (eachMayUseReferences): the runs it stands for disagree on
 *   whether it holds later work.
 */
export function liveApproximation(branch: Branch, task: Task, references: boolean): boolean {
  const { operation } = task;
  if (
    operation.kind === "opaque" ||
    operation.kind === "assume" ||
    operation.kind === "type-call" ||
    (operation.kind === "apply" && operation.late === true)
  ) {
    return true;
  }
  if (
    operation.kind === "evaluate" &&
    (operation.expression.kind === "ofType" || operation.expression.kind === "ascription") &&
    task.waiting !== null
  ) {
    return true;
  }
  const entry = branch.searches.get(task.id);
  if (entry === undefined || entry.decidedAt !== null || entry.request.kind === "verify") {
    return false;
  }
  if (entry.request.kind === "each") {
    const each = entry.state.each;
    return (
      each?.ended !== "stuck" ||
      each.taint ||
      (references && eachMayUseReferences(branch, task) === "doubtful")
    );
  }
  // A branch that has not ended counts while it has such work, or once it
  // took a step in doubt (Branch.tainted): it may be where a run's is not,
  // and nothing passes its mark on until the search ends, which a step of
  // the branch around it may forestall (failing it, say).
  return entry.state.branches.some(
    (child) =>
      (child.status === "running" || child.status === "stuck") &&
      (child.tainted || inDoubt(child, null, references)),
  );
}
