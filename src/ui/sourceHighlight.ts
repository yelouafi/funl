import type { BranchSnapshot, MachineSnapshot, StepEvent } from "../machine.ts";
import type { SourceRange } from "../source.ts";
import type { SearchSegment } from "./branchLocation.ts";
import { eventLocation, locationName } from "./branchLocation.ts";

export type SourceTarget =
  | {
      readonly kind: "task";
      readonly searchPath?: readonly SearchSegment[];
      readonly branchId: string;
      readonly snapshotStep: number;
      readonly index: number;
      readonly taskId?: number;
    }
  | { readonly kind: "trace"; readonly step: number }
  /** A fixed source range, such as a search-tree fork or alternative. */
  | {
      readonly kind: "range";
      readonly source: SourceRange | null;
      readonly label: string;
      readonly description: string;
    };

export interface SourceHighlight {
  readonly kind: "next" | "last" | "preview";
  readonly source: SourceRange | null;
  readonly label: string;
  readonly description: string;
}

export interface SourceInteractions {
  readonly onHoverSource: (target: SourceTarget | null) => void;
  readonly onFocusSource: (target: SourceTarget | null) => void;
}

export function lastStepHighlight(branch: BranchSnapshot | undefined): SourceHighlight | null {
  const event = branch?.lastStep;
  if (!event) return null;
  return {
    kind: "last",
    source: event.source,
    label: `Step ${event.step} · ${event.branchId}`,
    description: event.message,
  };
}

/** The task the next event executes, following search events into their searches. */
function nextTaskDescription(
  event: StepEvent,
  snapshot: MachineSnapshot | undefined,
): string | undefined {
  const branch = snapshot?.branches.find((item) => item.id === event.branchId);
  if (event.searchEvent) {
    const search = branch?.searches?.find((item) => item.taskId === event.taskId);
    return nextTaskDescription(event.searchEvent, search?.snapshot);
  }
  return branch?.work.find((task) => task.id === event.taskId)?.description;
}

/** Like a conventional debugger, mark what runs next rather than what just ran.
 * The text names the pending task, not the outcome the lookahead already knows. */
export function nextHighlight(
  event: StepEvent | null,
  snapshot: MachineSnapshot | undefined,
): SourceHighlight | null {
  if (event === null) return null;
  const description =
    event.taskId === null
      ? event.kind === "succeeded"
        ? "The branch completes with no pending work."
        : "No task can run; the branch is stuck."
      : (nextTaskDescription(event, snapshot) ?? "");
  return {
    kind: "next",
    source: event.source,
    label: `Next · ${locationName(eventLocation(event))}`,
    description,
  };
}

/** Resolve against current data so removed tasks and trimmed trace entries cannot linger. */
export function previewHighlight(
  target: SourceTarget | null,
  snapshot: MachineSnapshot | undefined,
  snapshotStep: number,
  events: readonly StepEvent[],
): SourceHighlight | null {
  if (target === null) return null;
  if (target.kind === "range") {
    return {
      kind: "preview",
      source: target.source,
      label: target.label,
      description: target.description,
    };
  }
  if (target.kind === "trace") {
    const event = events.find((item) => item.step === target.step);
    return event
      ? {
          kind: "preview",
          source: event.source,
          label: `Trace step ${event.step} · ${event.branchId}`,
          description: event.message,
        }
      : null;
  }
  if (snapshotStep !== target.snapshotStep) return null;
  const path = target.searchPath ?? [];
  const topId = path[0]?.branchId ?? target.branchId;
  let branch = snapshot?.branches.find((item) => item.id === topId);
  for (const [index, entry] of path.entries()) {
    if (branch?.id !== entry.branchId) return null;
    const search = branch.searches?.find((item) => item.taskId === entry.taskId);
    const nextBranchId = path[index + 1]?.branchId ?? target.branchId;
    branch = search?.snapshot.branches.find((item) => item.id === nextBranchId);
  }
  if (branch?.id !== target.branchId) return null;
  const task =
    target.taskId === undefined
      ? branch.work[target.index]
      : branch.work.find((item) => item.id === target.taskId);
  return task
    ? {
        kind: "preview",
        source: task.source,
        label: `Task ${target.index + 1} · ${locationName({ searchPath: path, branchId: branch.id })}`,
        description: task.description,
      }
    : null;
}

export interface SourceLine {
  readonly before: string;
  readonly marked: string;
  readonly after: string;
}

/** Split by UTF-16 offsets, respecting exclusive ends and all supported line endings. */
export function highlightedLines(source: string, range: SourceRange | null): readonly SourceLine[] {
  const lines: SourceLine[] = [];
  let start = 0;
  function append(end: number): void {
    const text = source.slice(start, end);
    const markStart = Math.max(start, range?.start ?? end);
    const markEnd = Math.min(end, range?.end ?? start);
    if (markStart >= markEnd) {
      lines.push({ before: text, marked: "", after: "" });
    } else {
      lines.push({
        before: source.slice(start, markStart),
        marked: source.slice(markStart, markEnd),
        after: source.slice(markEnd, end),
      });
    }
  }
  for (const newline of source.matchAll(/\r\n|\r|\n/g)) {
    append(newline.index);
    start = newline.index + newline[0].length;
  }
  append(source.length);
  return lines;
}
