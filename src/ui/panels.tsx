import { useState } from "react";
import type { BranchSnapshot, MachineSnapshot, StepEvent } from "../machine.ts";
import type { SourceInteractions } from "./sourceHighlight.ts";
import { RuntimeText } from "./RuntimeText.tsx";
import styles from "./App.module.css";

export function branchName(id: string): string {
  return id === "root" ? "Root" : id.replace("root.", "");
}

const branchLabels = { running: "Open", succeeded: "Succeeded", failed: "Failed", stuck: "Stuck" };

export function BranchBadge({ status }: { readonly status: BranchSnapshot["status"] }) {
  return (
    <span className={styles.badge} data-status={status}>
      {branchLabels[status]}
    </span>
  );
}

export function Branches({
  branches,
  selectedId,
  onSelect,
}: {
  readonly branches: readonly BranchSnapshot[];
  readonly selectedId: string | undefined;
  readonly onSelect: (id: string) => void;
}) {
  return (
    <section className={styles.branches} aria-labelledby="branches-title">
      <div className={styles.panelHeading}>
        <h2 id="branches-title">
          Branches <span className={styles.count}>{branches.length}</span>
        </h2>
        <span className={styles.smallLabel}>In result order →</span>
      </div>
      <div className={styles.branchList}>
        {branches.map((branch, index) => (
          <button
            type="button"
            key={branch.id}
            className={styles.branchButton}
            aria-pressed={branch.id === selectedId}
            onClick={() => onSelect(branch.id)}
            aria-label={`Inspect branch ${branchName(branch.id)}: ${branchLabels[branch.status]}`}
          >
            <span className={styles.branchOrdinal}>{String(index + 1).padStart(2, "0")}</span>
            <span className={styles.branchName}>
              Branch <code>{branchName(branch.id)}</code>
            </span>
            <BranchBadge status={branch.status} />
          </button>
        ))}
        {branches.length === 0 && <p className={styles.empty}>Loading…</p>}
      </div>
    </section>
  );
}

export function Inspector({
  branch,
  snapshotStep,
  nextStep,
  hiddenTaskCount,
  onSelectBranch,
  onHoverSource,
  onFocusSource,
}: SourceInteractions & {
  readonly branch: BranchSnapshot | undefined;
  readonly snapshotStep: number;
  readonly nextStep: MachineSnapshot["nextStep"];
  readonly hiddenTaskCount: number;
  readonly onSelectBranch: (id: string) => void;
}) {
  const [showInternal, setShowInternal] = useState(false);
  const bindings =
    branch?.bindings.filter((binding) => showInternal || !binding.name.startsWith("$")) ?? [];
  const nextTaskId =
    nextStep?.kind === "attempt" && nextStep.branchId === branch?.id ? nextStep.taskId : null;
  const lastTaskId = branch?.lastStep?.branchId === branch?.id ? branch?.lastStep?.taskId : null;
  return (
    <section className={styles.inspector} aria-label="Branch inspector">
      <div className={styles.panelHeading}>
        <h2>
          Branch <code>{branch ? branchName(branch.id) : "—"}</code>
        </h2>
        {branch && <BranchBadge status={branch.status} />}
      </div>
      <div className={styles.inspectorColumns}>
        <section className={styles.inspectorPane} aria-labelledby="bindings-title">
          <div className={styles.panelHeading}>
            <h2 id="bindings-title">Bindings</h2>
          </div>
          <div className={styles.inspectorBody}>
            <label className={styles.checkbox}>
              <input
                type="checkbox"
                checked={showInternal}
                onChange={(event) => setShowInternal(event.target.checked)}
              />{" "}
              Show internal variables
            </label>
            <div className={styles.tableScroll}>
              <table className={styles.bindings}>
                <thead>
                  <tr>
                    <th>Variable</th>
                    <th>Current value</th>
                  </tr>
                </thead>
                <tbody>
                  {bindings.map((binding) => (
                    <tr key={binding.id}>
                      <td>
                        <code>{binding.name}</code>
                        <span className={styles.variableId}>#{binding.id}</span>
                      </td>
                      <td>
                        {binding.binding === null ? (
                          <span className={styles.unknown}>unknown</span>
                        ) : (
                          <code>
                            <RuntimeText text={binding.binding} />
                          </code>
                        )}
                        {binding.aliasOf !== null && (
                          <small className={styles.alias}>linked to #{binding.aliasOf}</small>
                        )}
                      </td>
                    </tr>
                  ))}
                </tbody>
              </table>
            </div>
            {bindings.length === 0 && <p className={styles.empty}>No bindings.</p>}
          </div>
        </section>
        <section className={styles.inspectorPane} aria-labelledby="tasks-title">
          <div className={styles.panelHeading}>
            <h2 id="tasks-title">
              Pending tasks <span className={styles.count}>{branch?.work.length ?? 0}</span>
            </h2>
            {nextStep && nextStep.branchId !== branch?.id ? (
              <button
                type="button"
                className={styles.schedulerLink}
                onClick={() => onSelectBranch(nextStep.branchId)}
              >
                Next: branch {branchName(nextStep.branchId)}
              </button>
            ) : nextStep?.kind === "complete" ? (
              <span className={styles.smallLabel}>Next: finish branch</span>
            ) : nextStep?.kind === "stuck" ? (
              <span className={styles.smallLabel}>No task to try</span>
            ) : nextTaskId !== null && !branch?.work.some((task) => task.id === nextTaskId) ? (
              <span
                className={styles.smallLabel}
                title="Step advances through the hidden bookkeeping before stopping at a visible transition."
              >
                Step skips bookkeeping
              </span>
            ) : null}
          </div>
          <div className={styles.inspectorBody}>
            {branch?.status === "failed" && (
              <p className={styles.halted}>Branch failed. Remaining tasks halted.</p>
            )}
            <ol className={styles.taskList}>
              {branch &&
                branch.work.map((task, index) => (
                  <li
                    className={styles.task}
                    key={`${branch.id}:${task.id}`}
                    data-waiting={task.waiting !== null}
                    data-task-id={task.id}
                    data-next-to-try={task.id === nextTaskId}
                    data-last-step={task.id === lastTaskId}
                    tabIndex={0}
                    onMouseEnter={() =>
                      onHoverSource({ kind: "task", branchId: branch.id, snapshotStep, index })
                    }
                    onMouseLeave={() => onHoverSource(null)}
                    onFocus={() =>
                      onFocusSource({ kind: "task", branchId: branch.id, snapshotStep, index })
                    }
                    onBlur={() => onFocusSource(null)}
                  >
                    <span className={styles.taskNumber}>{index + 1}</span>
                    <div className={styles.taskContent}>
                      <div className={styles.taskHeading}>
                        <code>
                          <RuntimeText text={task.description} />
                        </code>
                        <span className={styles.taskIndicators}>
                          {task.id === nextTaskId && (
                            <span
                              className={styles.nextTaskBadge}
                              title="The scheduler will try this task first. It may still need to wait."
                            >
                              Next to try
                            </span>
                          )}
                          {task.id === lastTaskId && (
                            <span
                              className={styles.lastTaskBadge}
                              title={`This task produced step ${branch.lastStep?.step} in this branch.`}
                            >
                              Last step
                            </span>
                          )}
                        </span>
                      </div>
                      {task.waiting && (
                        <p className={styles.waitReason}>
                          <span>Waiting · </span>
                          {task.waiting.message}
                        </p>
                      )}
                    </div>
                  </li>
                ))}
            </ol>
            {branch?.work.length === 0 && (
              <p className={styles.empty}>
                {hiddenTaskCount > 0 ? "Only internal tasks remain." : "No pending tasks."}
              </p>
            )}
          </div>
        </section>
      </div>
      {branch?.diagnostic && (
        <p className={styles.diagnostic} data-status={branch.status}>
          {branch.diagnostic}
        </p>
      )}
      {branch?.status === "succeeded" && (
        <div className={styles.branchResult}>
          <span>Branch result</span>
          <code>
            <RuntimeText text={branch.output} />
          </code>
        </div>
      )}
    </section>
  );
}

export function TracePanel({
  events,
  showInternalSteps,
  totalSteps,
  onHoverSource,
  onFocusSource,
  onClearPreview,
}: SourceInteractions & {
  readonly events: readonly StepEvent[];
  readonly showInternalSteps: boolean;
  readonly totalSteps: number;
  readonly onClearPreview: () => void;
}) {
  const [keyOnly, setKeyOnly] = useState(false);
  const visible = [...events]
    .reverse()
    .filter((event) => showInternalSteps || !event.internal)
    .filter((event) => !keyOnly || event.kind !== "progress" || event.resumed);
  const hiddenCount = showInternalSteps ? 0 : events.filter((event) => event.internal).length;
  return (
    <section className={styles.tracePanel} aria-labelledby="trace-title">
      <div className={styles.panelHeading}>
        <div>
          <h2 id="trace-title">
            Execution trace <span className={styles.count}>{totalSteps}</span>
          </h2>
          <span className={styles.smallLabel}>
            {totalSteps > events.length ? `Last ${events.length} transitions · ` : ""}Newest first
            {hiddenCount > 0 ? ` · ${hiddenCount} internal hidden` : ""}
          </span>
        </div>
        <label className={styles.checkbox}>
          <input
            type="checkbox"
            checked={keyOnly}
            onChange={(event) => {
              onClearPreview();
              setKeyOnly(event.target.checked);
            }}
          />{" "}
          Key events only
        </label>
      </div>
      <div className={styles.traceScroll}>
        {visible.length === 0 ? (
          <div className={styles.traceEmpty}>
            <p>{events.length === 0 ? "No transitions." : "No matching events."}</p>
          </div>
        ) : (
          <ol className={styles.traceList}>
            {visible.map((event) => (
              <li
                key={event.step}
                className={styles.traceRow}
                data-latest={event.step === visible[0]?.step}
                data-step={event.step}
                tabIndex={0}
                onMouseEnter={() => onHoverSource({ kind: "trace", step: event.step })}
                onMouseLeave={() => onHoverSource(null)}
                onFocus={() => onFocusSource({ kind: "trace", step: event.step })}
                onBlur={() => onFocusSource(null)}
              >
                <span className={styles.traceStep}>{String(event.step).padStart(2, "0")}</span>
                <code className={styles.traceBranch}>{branchName(event.branchId)}</code>
                <span
                  className={styles.eventKind}
                  data-kind={event.resumed ? "resumed" : event.kind}
                >
                  {event.resumed ? "resumed" : event.kind}
                </span>
                <span className={styles.traceMessage}>
                  <RuntimeText text={event.message} />
                </span>
              </li>
            ))}
          </ol>
        )}
      </div>
    </section>
  );
}
