import { useEffect, useId, useRef, useState } from "react";
import type { BranchSnapshot, StepEvent } from "../machine.ts";
import type { SourceInteractions, SourceTarget } from "./sourceHighlight.ts";
import { useTaskFlash } from "./useTaskFlash.ts";
import { RuntimeText } from "./RuntimeText.tsx";
import { innermostEvent, isKeyEvent } from "./eventSignificance.ts";
import { BranchBadge, branchName } from "./branchLabels.tsx";
import { SearchTree } from "./SearchTree.tsx";
import styles from "./App.module.css";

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

/** The part of an outer event that happened inside one branch's `all` search. */
function eventInSearch(
  event: StepEvent | undefined,
  branchId: string,
  taskId: number,
): StepEvent | undefined {
  return event?.branchId === branchId && event.taskId === taskId ? event.searchEvent : undefined;
}

function nextNote(event: StepEvent): string {
  return event.kind === "succeeded"
    ? "Next: the branch completes; no pending work remains."
    : "Next: no task can run, so the branch gets stuck.";
}

export function Inspector({
  branch,
  snapshotStep,
  recentEvents,
  nextEvent,
  hiddenTaskCount,
  showInternalSteps,
  onHoverSource,
  onFocusSource,
}: SourceInteractions & {
  readonly branch: BranchSnapshot | undefined;
  readonly snapshotStep: number;
  /** Transitions the last Step ran at this search level, the executed task first. */
  readonly recentEvents: readonly StepEvent[];
  /** What the next Step executes first, at this search level. */
  readonly nextEvent: StepEvent | undefined;
  readonly hiddenTaskCount: number;
  readonly showInternalSteps: boolean;
}) {
  const [showInternal, setShowInternal] = useState(false);
  const bindingsId = useId();
  const tasksId = useId();
  const bindings =
    branch?.bindings.filter((binding) => showInternal || !binding.name.startsWith("$")) ?? [];
  const flash = useTaskFlash(branch, snapshotStep, showInternalSteps, recentEvents[0]);
  const bindingsById = new Map(branch?.bindings.map((binding) => [binding.id, binding]));
  // A search event's bindings belong to the inner store, shown by the search inspector.
  const justBound = new Set(
    recentEvents
      .filter((event) => event.branchId === branch?.id && !event.searchEvent)
      .flatMap((event) => event.bound.map((variable) => variable.id)),
  );
  const nextHere = nextEvent?.branchId === branch?.id ? nextEvent : undefined;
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
                    data-next={nextHere?.taskId === task.id || undefined}
                    aria-current={nextHere?.taskId === task.id ? "step" : undefined}
                    title={
                      nextHere?.taskId === task.id ? "The next Step executes this task" : undefined
                    }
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
                    <span className={styles.taskNumber}>
                      {nextHere?.taskId === task.id ? "▶" : index + 1}
                    </span>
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
            {nextHere && nextHere.taskId === null && (
              <p className={styles.nextNote}>{nextNote(nextHere)}</p>
            )}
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
          parentRecent={recentEvents}
          parentNext={nextEvent}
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
  viewedStep,
  keyOnly,
  onKeyOnlyChange,
  onInspect,
  onHoverSource,
  onFocusSource,
  onClearPreview,
}: SourceInteractions & {
  readonly events: readonly StepEvent[];
  readonly showInternalSteps: boolean;
  readonly totalSteps: number;
  /** The past step being inspected; null while following the live machine. */
  readonly viewedStep: number | null;
  readonly keyOnly: boolean;
  readonly onKeyOnlyChange: (keyOnly: boolean) => void;
  /** Null while a request is in flight. */
  readonly onInspect: ((step: number) => void) | null;
  readonly onClearPreview: () => void;
}) {
  const visible = [...events]
    .reverse()
    .filter((event) => showInternalSteps || !event.internal)
    .filter((event) => !keyOnly || isKeyEvent(event));
  const hiddenCount = showInternalSteps ? 0 : events.filter((event) => event.internal).length;
  const scrollRef = useRef<HTMLDivElement>(null);
  // Keep the inspected step visible while moving through history.
  useEffect(() => {
    if (viewedStep === null) return;
    scrollRef.current
      ?.querySelector(`[data-step="${viewedStep}"]`)
      ?.scrollIntoView({ block: "nearest" });
  }, [viewedStep]);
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
              onKeyOnlyChange(event.target.checked);
            }}
          />{" "}
          Key events only
        </label>
      </div>
      <div className={styles.traceScroll} ref={scrollRef}>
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
                data-latest={viewedStep === null && event.step === visible[0]?.step}
                data-viewed={event.step === viewedStep || undefined}
                data-future={(viewedStep !== null && event.step > viewedStep) || undefined}
                aria-current={event.step === viewedStep ? "step" : undefined}
                data-step={event.step}
                tabIndex={0}
                title="Show the state after this step"
                onClick={() => onInspect?.(event.step)}
                onKeyDown={(keyEvent) => {
                  if (keyEvent.key !== "Enter" && keyEvent.key !== " ") return;
                  keyEvent.preventDefault();
                  onInspect?.(event.step);
                }}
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
  parentRecent,
  parentNext,
  showInternalSteps,
  onHoverSource,
  onFocusSource,
}: SourceInteractions & {
  readonly search: NonNullable<BranchSnapshot["searches"]>[number];
  readonly parentBranchId: string;
  readonly snapshotStep: number;
  readonly parentRecent: readonly StepEvent[];
  readonly parentNext: StepEvent | undefined;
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
  const next = eventInSearch(parentNext, parentBranchId, search.taskId);
  const recent = parentRecent.flatMap((event) => {
    const inner = eventInSearch(event, parentBranchId, search.taskId);
    return inner ? [inner] : [];
  });
  const selected =
    branches.find((branch) => selection?.step === snapshotStep && branch.id === selection.id) ??
    branches.find((branch) => branch.id === next?.branchId) ??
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
    if (!target || target.kind !== "task") return target;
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
        <SearchTree
          branches={branches}
          selectedId={selected?.id}
          nextBranchId={next?.branchId}
          onSelect={selectBranch}
          onHoverSource={onHoverSource}
          onFocusSource={onFocusSource}
        />
        <Inspector
          branch={visible}
          snapshotStep={snapshotStep}
          recentEvents={recent}
          nextEvent={next}
          showInternalSteps={showInternalSteps}
          hiddenTaskCount={(selected?.work.length ?? 0) - (visible?.work.length ?? 0)}
          onHoverSource={(target) => onHoverSource(targetInSearch(target))}
          onFocusSource={(target) => onFocusSource(targetInSearch(target))}
        />
      </div>
    </details>
  );
}
