import { useContext, useEffect, useId, useRef } from "react";
import type { BranchSnapshot, StepEvent } from "../machine.ts";
import { searchesCondition } from "../runtime.ts";
import type { SourceInteractions } from "./sourceHighlight.ts";
import { eventLocation, locationName } from "./branchLocation.ts";
import type { SearchSegment } from "./branchLocation.ts";
import { RuntimeText } from "./RuntimeText.tsx";
import { innermostEvent, isKeyEvent } from "./eventSignificance.ts";
import { BranchBadge, CallFrame } from "./branchLabels.tsx";
import {
  AmbiguousNamesContext,
  isInternalName,
  withoutInternalNames,
  withoutInternalUnknowns,
} from "./variableNames.ts";
import { conditionText } from "../verdicts.ts";
import { NO_ASSUMPTIONS, dischargedNote } from "./worlds.ts";
import styles from "./App.module.css";

type Binding = BranchSnapshot["bindings"][number];

/** Looks up an outer variable's value in the enclosing branch; null if unknown there too. */
type OuterValue = (outerId: number) => string | null;

/**
 * A variable's value if anything knows it: its own binding, following alias
 * links, or for an outer copy the enclosing branch, whose value the search has
 * not copied in yet. A variable linked to an unknown is still unknown.
 */
function knownValue(
  bindings: ReadonlyMap<number, Binding>,
  id: number,
  outer: OuterValue,
): { readonly text: string; readonly pending: boolean } | null {
  const seen = new Set<number>();
  let binding = bindings.get(id);
  while (binding && binding.aliasOf !== null && !seen.has(binding.id)) {
    seen.add(binding.id);
    binding = bindings.get(binding.aliasOf);
  }
  if (binding === undefined) return null;
  if (binding.binding !== null) return { text: binding.binding, pending: false };
  const fromOuter = binding.outerId === undefined ? null : outer(binding.outerId);
  return fromOuter === null ? null : { text: fromOuter, pending: true };
}

function bindingsByIdOf(
  branch: BranchSnapshot,
): ReadonlyMap<number, BranchSnapshot["bindings"][number]> {
  return new Map(branch.bindings.map((binding) => [binding.id, binding]));
}

/** A variable's name, with its id only when another variable shares the name. */
function variableLabel(
  bindings: ReadonlyMap<number, Binding>,
  ambiguous: ReadonlySet<string>,
  id: number,
): string {
  const name = bindings.get(id)?.name;
  if (name === undefined) return `#${id}`;
  if (isInternalName(name)) return `intermediate value #${id}`;
  return ambiguous.has(name) ? `${name} #${id}` : name;
}

/** Variables a suspended task named when it last waited, and whether each has a
 * value now. The task itself is only retried on the scheduler's next scan. */
function WaitingOn({
  variables,
  bindings,
  outer,
}: {
  readonly variables: readonly number[];
  readonly bindings: ReadonlyMap<number, Binding>;
  readonly outer: OuterValue;
}) {
  return (
    <span className={styles.waitingOn}>
      {variables.map((id) => {
        const binding = bindings.get(id);
        const name = binding?.name ?? `#${id}`;
        const known = knownValue(bindings, id, outer);
        const label = isInternalName(name) ? "intermediate value" : name;
        return (
          <span
            key={id}
            className={styles.waitVariable}
            data-known={known !== null}
            title={
              known === null
                ? `${label} is still unknown`
                : known.pending
                  ? `${label} has a value outside: ${known.text}; the search copies it in when it resumes`
                  : `${label} now has a value: ${known.text}`
            }
          >
            {label}
            {known ? ` = ${known.text}` : ""}
          </span>
        );
      })}
    </span>
  );
}

function nextNote(event: StepEvent): string {
  return event.kind === "succeeded"
    ? "Next: the branch completes; no pending work remains."
    : "Next: no task can run, so the branch gets stuck.";
}

export function Inspector({
  branch,
  searchPath,
  snapshotStep,
  recentEvents,
  nextEvent,
  hiddenTaskCount,
  outerValue,
  waitingForOuter,
  assumptions,
  showInternal,
  internalNumbers,
  onShowInternalChange,
  onHoverSource,
  onFocusSource,
}: SourceInteractions & {
  readonly branch: BranchSnapshot | undefined;
  /** The searches containing the branch; empty at the top level. */
  readonly searchPath: readonly SearchSegment[];
  readonly snapshotStep: number;
  /** Transitions the last Step ran at this search level, the executed task first. */
  readonly recentEvents: readonly StepEvent[];
  /** What the next Step executes first, at this search level. */
  readonly nextEvent: StepEvent | undefined;
  readonly hiddenTaskCount: number;
  /** For a branch inside a search: values its outer variables already have outside. */
  readonly outerValue: OuterValue;
  /** A stuck branch whose search the enclosing branch will retry with new input. */
  readonly waitingForOuter: boolean;
  /**
   * Inside a verification: what the branch's world assumes of the unknown
   * argument, in the order assumed. Null outside one.
   */
  readonly assumptions: readonly string[] | null;
  /** Whether bindings include the lowering's $ and ' variables; kept across examples by the app. */
  readonly showInternal: boolean;
  /** How hidden names are numbered in task text, kept for the whole run of a program. */
  readonly internalNumbers: Map<string, number>;
  readonly onShowInternalChange: (show: boolean) => void;
}) {
  const searchKind = searchPath.at(-1)?.kind;
  // A branch of a verify search is a world: how it ends is read against the effect.
  const isWorld = searchKind === "verify";
  // An if or for condition's branches hold or fail; their values are not results.
  const inCondition = searchKind !== undefined && searchesCondition(searchKind);
  const bindingsId = useId();
  const tasksId = useId();
  // With the lowering's variables hidden, a value that only points at one of them
  // reads as unknown, and its parts as `_`: the debugger names nothing it hides.
  const bindings =
    branch?.bindings
      .filter((binding) => showInternal || !isInternalName(binding.name))
      .map((binding) => {
        if (showInternal) return binding;
        const linkedTo =
          binding.aliasOf === null ? undefined : bindingsByIdOf(branch).get(binding.aliasOf);
        return {
          ...binding,
          binding: binding.binding === null ? null : withoutInternalUnknowns(binding.binding),
          aliasOf: linkedTo !== undefined && isInternalName(linkedTo.name) ? null : binding.aliasOf,
        };
      }) ?? [];
  const bindingsById = new Map(branch?.bindings.map((binding) => [binding.id, binding]));
  const ambiguous = useContext(AmbiguousNamesContext);
  // A search event's bindings belong to the inner store, shown when its branch is selected.
  const justBound = new Set(
    recentEvents
      .filter((event) => event.branchId === branch?.id && !event.searchEvent)
      // With hidden variables hidden, pointing at one of them changes nothing visible.
      .flatMap((event) => event.changed)
      .filter(
        (variable) =>
          showInternal || variable.unknownAs === null || !isInternalName(variable.unknownAs),
      )
      .map((variable) => variable.id),
  );
  const nextHere = nextEvent?.branchId === branch?.id ? nextEvent : undefined;
  // Step numbers are local to this search level, like the events passed in.
  const firstRecent = recentEvents[0]?.step;
  const lastRecent = recentEvents.at(-1)?.step;
  const isNew = (created: number): boolean =>
    firstRecent !== undefined &&
    lastRecent !== undefined &&
    created >= firstRecent &&
    created <= lastRecent;
  return (
    <section className={styles.inspector} aria-label="Branch inspector">
      <div className={styles.panelHeading}>
        <h2>
          Branch <code>{branch ? locationName({ searchPath, branchId: branch.id }) : "—"}</code>
        </h2>
        {branch && (
          <BranchBadge
            status={branch.status}
            waitingForOuter={waitingForOuter}
            condition={inCondition}
            world={isWorld}
            dropped={branch.dropped}
            dischargedBy={branch.dischargedBy}
          />
        )}
      </div>
      {assumptions !== null && (
        <p
          className={styles.assumptions}
          title="What this world assumes of the unknown argument. It holds in every search inside the world."
        >
          <span>{isWorld ? "World assumes" : "Its world assumes"}</span>
          {assumptions.length === 0
            ? NO_ASSUMPTIONS
            : assumptions.map((assumption, index) => (
                <code key={index}>{conditionText(assumption)}</code>
              ))}
        </p>
      )}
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
                onChange={(event) => onShowInternalChange(event.target.checked)}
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
                      title={justBound.has(binding.id) ? "Changed by the last step" : undefined}
                    >
                      <td>
                        {binding.frame !== null && <CallFrame frame={binding.frame} />}
                        <code>{binding.name}</code>
                        {ambiguous.has(binding.name) && (
                          <span className={styles.variableId}>#{binding.id}</span>
                        )}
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
                          <>
                            <span className={styles.unknown}>unknown</span>
                            {binding.outerId !== undefined &&
                              outerValue(binding.outerId) !== null && (
                                <small
                                  className={styles.alias}
                                  title="A search copies outer values in when its task runs again."
                                >
                                  outside:{" "}
                                  <RuntimeText
                                    text={
                                      showInternal
                                        ? (outerValue(binding.outerId) ?? "")
                                        : (withoutInternalUnknowns(
                                            outerValue(binding.outerId) ?? "",
                                          ) ?? "unknown")
                                    }
                                  />
                                  , copied in when the search resumes
                                </small>
                              )}
                          </>
                        ) : (
                          <code>
                            <RuntimeText text={binding.binding} />
                          </code>
                        )}
                        {binding.aliasOf !== null && (
                          <small className={styles.alias}>
                            linked to {variableLabel(bindingsById, ambiguous, binding.aliasOf)}
                          </small>
                        )}
                      </td>
                    </tr>
                  ))}
                </tbody>
              </table>
            </div>
            {bindings.length === 0 && <p className={styles.empty}>No bindings.</p>}
            {branch && branch.references.length > 0 && (
              <div className={styles.tableScroll}>
                {/* The heap belongs to the branch: a failed branch's writes vanish with it. */}
                <table className={styles.bindings} aria-label="References">
                  <thead>
                    <tr>
                      <th>Reference</th>
                      <th>Holds</th>
                    </tr>
                  </thead>
                  <tbody>
                    {branch.references.map((reference) => (
                      <tr key={reference.name}>
                        <td>
                          <code>{reference.name}</code>
                        </td>
                        <td>
                          <code>
                            <RuntimeText text={reference.value} />
                          </code>
                        </td>
                      </tr>
                    ))}
                  </tbody>
                </table>
              </div>
            )}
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
            {branch?.status === "pruned" && (
              <p className={styles.halted} data-status="pruned">
                {branch.dropped === "discharged"
                  ? `${dischargedNote(branch)} Remaining tasks will not run.`
                  : branch.dropped === "abandoned"
                    ? "World abandoned: verify has no verdict here. Remaining tasks will not run."
                    : "Branch pruned. Remaining tasks will not run."}
              </p>
            )}
            <ol className={styles.taskList}>
              {branch &&
                branch.work.map((task, index) => (
                  <li
                    className={styles.task}
                    key={`${branch.id}:${task.id}`}
                    data-waiting={task.waiting !== null}
                    data-input-arrived={
                      task.waiting?.variables.some(
                        (id) => knownValue(bindingsById, id, outerValue) !== null,
                      ) || undefined
                    }
                    data-task-id={task.id}
                    data-next={nextHere?.taskId === task.id || undefined}
                    aria-current={nextHere?.taskId === task.id ? "step" : undefined}
                    title={
                      nextHere?.taskId === task.id ? "The next Step executes this task" : undefined
                    }
                    data-new={isNew(task.created) || undefined}
                    tabIndex={0}
                    onMouseEnter={() =>
                      onHoverSource({
                        kind: "task",
                        searchPath,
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
                        searchPath,
                        branchId: branch.id,
                        snapshotStep,
                        index,
                        taskId: task.id,
                      })
                    }
                    onBlur={() => onFocusSource(null)}
                  >
                    <span className={styles.taskNumber}>
                      {nextHere?.taskId === task.id ? "▶" : index + 1}
                    </span>
                    <div className={styles.taskContent}>
                      <div className={styles.taskHeading}>
                        <code>
                          <RuntimeText
                            text={
                              showInternal
                                ? task.description
                                : withoutInternalNames(task.description, internalNumbers)
                            }
                          />
                        </code>
                        {task.frame !== null && <CallFrame frame={task.frame} />}
                      </div>
                      {task.waiting && (
                        <p className={styles.waitReason}>
                          <span>
                            {task.waiting.variables.some(
                              (id) => knownValue(bindingsById, id, outerValue) !== null,
                            )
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
                                outer={outerValue}
                              />
                            </>
                          )}
                        </p>
                      )}
                    </div>
                    {isNew(task.created) && (
                      <span className={styles.newTag} title="Created by the last Step">
                        new
                      </span>
                    )}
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
      {branch?.diagnostic && (
        <p className={styles.diagnostic} data-status={branch.status}>
          {branch.diagnostic}
          {branch.status === "stuck" &&
            waitingForOuter &&
            " The enclosing branch retries this search when its inputs change."}
        </p>
      )}
      {branch?.status === "succeeded" && (
        <div className={styles.branchResult}>
          <span>
            {inCondition ? "Condition value" : isWorld ? "World result" : "Branch result"}
          </span>
          <code>
            <RuntimeText text={branch.output} />
          </code>
        </div>
      )}
    </section>
  );
}

function TraceMessage({ event }: { readonly event: StepEvent }) {
  return (
    <span className={styles.traceMessage}>
      {event.frame !== null && <CallFrame frame={event.frame} />}
      <RuntimeText text={event.message} />
    </span>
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
                <code className={styles.traceBranch}>{locationName(eventLocation(event))}</code>
                {/* The outcome stays visible when a waiting task resumes: a
                    resumed check can still fail. */}
                <span
                  className={styles.eventKind}
                  data-kind={innermostEvent(event).kind}
                  title={
                    event.resumed ? "A waiting task ran again after its input changed" : undefined
                  }
                >
                  {event.resumed && <span className={styles.resumedMark}>↻ </span>}
                  {innermostEvent(event).kind}
                </span>
                <TraceMessage event={innermostEvent(event)} />
              </li>
            ))}
          </ol>
        )}
      </div>
    </section>
  );
}
