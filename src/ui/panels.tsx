import { useId, useState } from "react";
import type { BranchSnapshot, StepEvent } from "../machine.ts";
import type { SourceInteractions, SourceTarget } from "./sourceHighlight.ts";
import { useTaskFlash } from "./useTaskFlash.ts";
import { RuntimeText } from "./RuntimeText.tsx";
import { innermostEvent, isKeyEvent } from "./eventSignificance.ts";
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
  const headingId = useId();
  return (
    <section className={styles.branches} aria-labelledby={headingId}>
      <div className={styles.panelHeading}>
        <h2 id={headingId}>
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

type Binding = BranchSnapshot["bindings"][number];

/** Follow alias links: a variable linked to an unknown is still unknown. */
function isKnown(bindings: ReadonlyMap<number, Binding>, id: number): boolean {
  const seen = new Set<number>();
  let binding = bindings.get(id);
  while (binding && binding.aliasOf !== null && !seen.has(binding.id)) {
    seen.add(binding.id);
    binding = bindings.get(binding.aliasOf);
  }
  return binding !== undefined && binding.binding !== null;
}

/** Variables a suspended task named when it last waited, and whether each has a
 * value now. The task itself is only retried on the scheduler's next scan. */
function WaitingOn({
  variables,
  bindings,
}: {
  readonly variables: readonly number[];
  readonly bindings: ReadonlyMap<number, Binding>;
}) {
  return (
    <span className={styles.waitingOn}>
      {variables.map((id) => {
        const binding = bindings.get(id);
        const name = binding?.name ?? `#${id}`;
        const known = isKnown(bindings, id);
        const label = name.startsWith("$") ? "intermediate value" : name;
        return (
          <span
            key={id}
            className={styles.waitVariable}
            data-known={known}
            title={
              known
                ? `${label} now has a value: ${binding?.binding ?? ""}`
                : `${label} is still unknown`
            }
          >
            {label}
            {known && binding?.binding ? ` = ${binding.binding}` : ""}
          </span>
        );
      })}
    </span>
  );
}

export function Inspector({
  branch,
  snapshotStep,
  currentEvent,
  hiddenTaskCount,
  showInternalSteps,
  onHoverSource,
  onFocusSource,
}: SourceInteractions & {
  readonly branch: BranchSnapshot | undefined;
  readonly snapshotStep: number;
  /** The transition that produced this state at this search level, if any. */
  readonly currentEvent: StepEvent | undefined;
  readonly hiddenTaskCount: number;
  readonly showInternalSteps: boolean;
}) {
  const [showInternal, setShowInternal] = useState(false);
  const bindingsId = useId();
  const tasksId = useId();
  const bindings =
    branch?.bindings.filter((binding) => showInternal || !binding.name.startsWith("$")) ?? [];
  const flash = useTaskFlash(branch, snapshotStep, showInternalSteps);
  const bindingsById = new Map(branch?.bindings.map((binding) => [binding.id, binding]));
  // A search event's bindings belong to the inner store, shown by the search inspector.
  const justBound = new Set(
    currentEvent && currentEvent.branchId === branch?.id && !currentEvent.searchEvent
      ? currentEvent.bound.map((variable) => variable.id)
      : [],
  );
  const retiredTask =
    flash &&
    (flash.branchId !== branch?.id || !branch?.work.some((task) => task.id === flash.task.id))
      ? flash.task
      : null;
  return (
    <section className={styles.inspector} aria-label="Branch inspector">
      <div className={styles.panelHeading}>
        <h2>
          Branch <code>{branch ? branchName(branch.id) : "—"}</code>
        </h2>
        {branch && <BranchBadge status={branch.status} />}
      </div>
      <div className={styles.inspectorColumns}>
        <section className={styles.inspectorPane} aria-labelledby={bindingsId}>
          <div className={styles.panelHeading}>
            <h2 id={bindingsId}>Bindings</h2>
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
                    <tr
                      key={binding.id}
                      data-just-bound={justBound.has(binding.id) || undefined}
                      title={justBound.has(binding.id) ? "Bound by the last step" : undefined}
                    >
                      <td>
                        <code>{binding.name}</code>
                        <span className={styles.variableId}>#{binding.id}</span>
                        {binding.outerId !== undefined && (
                          <span
                            className={styles.outerVariable}
                            title={`Outer variable #${binding.outerId}; this search can read it but cannot bind it.`}
                          >
                            outer
                          </span>
                        )}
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
        <section className={styles.inspectorPane} aria-labelledby={tasksId}>
          <div className={styles.panelHeading}>
            <h2 id={tasksId}>
              Pending tasks <span className={styles.count}>{branch?.work.length ?? 0}</span>
            </h2>
          </div>
          <div className={styles.inspectorBody}>
            {branch?.status === "failed" && (
              <p className={styles.halted}>Branch failed. Remaining tasks halted.</p>
            )}
            {retiredTask && (
              <div
                className={`${styles.task} ${styles.retiredTask}`}
                data-executed-task={retiredTask.id}
              >
                <span className={styles.taskFlash} key={flash?.step} aria-hidden="true" />
                <span className={styles.executedLabel}>
                  Executed
                  {flash?.branchId !== branch?.id && flash
                    ? ` in ${branchName(flash.branchId)}`
                    : ""}
                </span>
                <code>
                  <RuntimeText text={retiredTask.description} />
                </code>
              </div>
            )}
            <ol className={styles.taskList}>
              {branch &&
                branch.work.map((task, index) => (
                  <li
                    className={styles.task}
                    key={`${branch.id}:${task.id}`}
                    data-waiting={task.waiting !== null}
                    data-input-arrived={
                      task.waiting?.variables.some((id) => isKnown(bindingsById, id)) || undefined
                    }
                    data-task-id={task.id}
                    data-executed-task={
                      flash?.branchId === branch.id && flash?.task.id === task.id
                        ? task.id
                        : undefined
                    }
                    tabIndex={0}
                    onMouseEnter={() =>
                      onHoverSource({
                        kind: "task",
                        branchId: branch.id,
                        snapshotStep,
                        index,
                        taskId: task.id,
                      })
                    }
                    onMouseLeave={() => onHoverSource(null)}
                    onFocus={() =>
                      onFocusSource({
                        kind: "task",
                        branchId: branch.id,
                        snapshotStep,
                        index,
                        taskId: task.id,
                      })
                    }
                    onBlur={() => onFocusSource(null)}
                  >
                    {flash?.branchId === branch.id && flash?.task.id === task.id && (
                      <span className={styles.taskFlash} key={flash.step} aria-hidden="true" />
                    )}
                    <span className={styles.taskNumber}>{index + 1}</span>
                    <div className={styles.taskContent}>
                      <div className={styles.taskHeading}>
                        <code>
                          <RuntimeText text={task.description} />
                        </code>
                      </div>
                      {task.waiting && (
                        <p className={styles.waitReason}>
                          <span>
                            {task.waiting.variables.some((id) => isKnown(bindingsById, id))
                              ? "Input arrived · "
                              : "Waiting · "}
                          </span>
                          {task.waiting.message}
                          {task.waiting.variables.length > 0 && (
                            <>
                              {" "}
                              <WaitingOn
                                variables={task.waiting.variables}
                                bindings={bindingsById}
                              />
                            </>
                          )}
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
      {branch?.searches?.map((search) => (
        <SearchInspector
          key={`${branch.id}:${search.taskId}`}
          search={search}
          parentBranchId={branch.id}
          snapshotStep={snapshotStep}
          parentEvent={currentEvent}
          showInternalSteps={showInternalSteps}
          onHoverSource={onHoverSource}
          onFocusSource={onFocusSource}
        />
      ))}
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
    .filter((event) => !keyOnly || isKeyEvent(event));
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
                  data-kind={event.resumed ? "resumed" : innermostEvent(event).kind}
                  title={event.searchEvent ? "Inside all" : undefined}
                >
                  {event.resumed ? "resumed" : innermostEvent(event).kind}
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

/** The same branch inspector works inside a search, but selection and variable
 * IDs are local to that search. Step resumes following its scheduler. */
function SearchInspector({
  search,
  parentBranchId,
  snapshotStep,
  parentEvent,
  showInternalSteps,
  onHoverSource,
  onFocusSource,
}: SourceInteractions & {
  readonly search: NonNullable<BranchSnapshot["searches"]>[number];
  readonly parentBranchId: string;
  readonly snapshotStep: number;
  readonly parentEvent: StepEvent | undefined;
  readonly showInternalSteps: boolean;
}) {
  const [selection, setSelection] = useState<{ id: string; step: number } | null>(null);
  const snapshot = search.snapshot;
  const branches = snapshot.branches;
  const latest = branches.reduce<BranchSnapshot | undefined>(
    (previous, branch) =>
      (branch.lastStep?.step ?? -1) > (previous?.lastStep?.step ?? -1) ? branch : previous,
    undefined,
  );
  const selected =
    branches.find((branch) => selection?.step === snapshotStep && branch.id === selection.id) ??
    branches.find((branch) => branch.id === snapshot.nextStep?.branchId) ??
    latest ??
    branches[0];
  const visible = selected
    ? {
        ...selected,
        lastStep: showInternalSteps ? selected.lastStep : selected.lastVisibleStep,
        work: selected.work.filter((task) => showInternalSteps || !task.internal),
      }
    : undefined;
  const status = branches.some((branch) => branch.status === "running")
    ? "Searching"
    : branches.some((branch) => branch.status === "stuck")
      ? "Stuck"
      : "Complete";
  const count = branches.filter((branch) => branch.status === "succeeded").length;
  function selectBranch(id: string): void {
    onHoverSource(null);
    onFocusSource(null);
    setSelection({ id, step: snapshotStep });
  }
  function targetInSearch(target: SourceTarget | null): SourceTarget | null {
    if (!target || target.kind === "trace") return target;
    return {
      ...target,
      searchPath: [
        { branchId: parentBranchId, taskId: search.taskId },
        ...(target.searchPath ?? []),
      ],
    };
  }
  return (
    <details className={styles.searchInspector} open>
      <summary>
        all search · {status} · {count} {count === 1 ? "result" : "results"}
      </summary>
      <div className={styles.searchContents}>
        <Branches branches={branches} selectedId={selected?.id} onSelect={selectBranch} />
        <Inspector
          branch={visible}
          snapshotStep={snapshotStep}
          currentEvent={
            parentEvent?.branchId === parentBranchId && parentEvent.taskId === search.taskId
              ? parentEvent.searchEvent
              : undefined
          }
          showInternalSteps={showInternalSteps}
          hiddenTaskCount={(selected?.work.length ?? 0) - (visible?.work.length ?? 0)}
          onHoverSource={(target) => onHoverSource(targetInSearch(target))}
          onFocusSource={(target) => onFocusSource(targetInSearch(target))}
        />
      </div>
    </details>
  );
}
