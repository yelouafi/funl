import { useEffect, useState } from "react";
import type { BranchSnapshot, StepEvent } from "../machine.ts";

type Task = BranchSnapshot["work"][number];

interface TaskFlash {
  readonly step: number;
  readonly branchId: string;
  readonly task: Task;
}

/** Keep the pre-transition task long enough to show what ran, even when the
 * machine replaced it. `headline` is the transition a Step executed first: the
 * task marked as next before the Step. Selection and visibility changes are not
 * execution. */
export function useTaskFlash(
  branch: BranchSnapshot | undefined,
  snapshotStep: number,
  showInternalSteps: boolean,
  headline: StepEvent | undefined,
): TaskFlash | null {
  const [frame, setFrame] = useState({ branch, snapshotStep, showInternalSteps });
  const [flash, setFlash] = useState<TaskFlash | null>(null);
  if (
    frame.snapshotStep !== snapshotStep ||
    frame.branch?.id !== branch?.id ||
    frame.showInternalSteps !== showInternalSteps
  ) {
    const event = headline;
    const task =
      snapshotStep > frame.snapshotStep &&
      showInternalSteps === frame.showInternalSteps &&
      event?.branchId === frame.branch?.id &&
      event !== null &&
      event !== undefined &&
      // Inner search events count steps locally, so compare within the same branch.
      event.step > (frame.branch?.lastStep?.step ?? -1)
        ? frame.branch?.work.find((item) => item.id === event.taskId)
        : undefined;
    setFrame({ branch, snapshotStep, showInternalSteps });
    setFlash(task && event ? { step: snapshotStep, branchId: event.branchId, task } : null);
  }
  useEffect(() => {
    if (!flash) return;
    const timeout = window.setTimeout(() => setFlash(null), 750);
    return () => window.clearTimeout(timeout);
  }, [flash]);
  return flash;
}
