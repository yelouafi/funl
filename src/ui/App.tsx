import { useRef, useState } from "react";
import { catalog, findExample, initialExampleId } from "./catalog.ts";
import { ExamplePicker } from "./ExamplePicker.tsx";
import type { ExampleId, ExampleInfo } from "./catalog.ts";
import { Inspector, TracePanel } from "./panels.tsx";
import { SearchTree } from "./SearchTree.tsx";
import { ProgramPanel } from "./ProgramPanel.tsx";
import { RuntimeText } from "./RuntimeText.tsx";
import { lastStepHighlight, nextHighlight, previewHighlight } from "./sourceHighlight.ts";
import type { SourceTarget } from "./sourceHighlight.ts";
import type { Command } from "./worker/protocol.ts";
import { useMachine } from "./useMachine.ts";
import { innermostEvent, isKeyEvent } from "./eventSignificance.ts";
import { nextStop, previousStop, stepBatch } from "./timeTravel.ts";
import { AmbiguousNamesContext, ambiguousNames } from "./variableNames.ts";
import type { BranchSnapshot, StepEvent } from "../machine.ts";
import type { Verdicts } from "../verdicts.ts";
import {
  enclosingBranch,
  enclosingWorld,
  eventAt,
  eventLocation,
  findBranch,
  locationName,
  outerValue,
} from "./branchLocation.ts";
import type { BranchLocation } from "./branchLocation.ts";
import styles from "./App.module.css";

function ControlIcon({ kind }: { readonly kind: "back" | "step" | "run" | "reset" }) {
  const paths = {
    back: "M12 3L4 8l8 5V3zM3 3v10",
    step: "M4 3l8 5-8 5V3zm9 0v10",
    run: "M4 3l9 5-9 5V3z",
    reset: "M3 6a5 5 0 1 1 0 5M3 2v4h4",
  };
  return (
    <svg
      aria-hidden="true"
      viewBox="0 0 16 16"
      width="16"
      height="16"
      fill="none"
      stroke="currentColor"
      strokeWidth="1.5"
      strokeLinejoin="round"
    >
      <path d={paths[kind]} />
    </svg>
  );
}

/**
 * How the user chose to view a program. It lives above the per-example
 * Workbench, so switching examples keeps it for the rest of the page session.
 */
export interface ViewOptions {
  readonly showInternalSteps: boolean;
  readonly keyEventsOnly: boolean;
  readonly showCore: boolean;
  readonly showInternalVariables: boolean;
}

const initialView: ViewOptions = {
  showInternalSteps: false,
  keyEventsOnly: false,
  showCore: false,
  showInternalVariables: false,
};

/** The example a link from the guide asks for, as `?example=id`; otherwise the first. */
function linkedExampleId(): ExampleId {
  const asked = new URLSearchParams(window.location.search).get("example");
  return catalog.find((example) => example.id === asked)?.id ?? initialExampleId;
}

export function App() {
  const [exampleId, setExampleId] = useState<ExampleId>(linkedExampleId);
  const [view, setView] = useState<ViewOptions>(initialView);
  const changeView = (change: Partial<ViewOptions>) => setView((old) => ({ ...old, ...change }));
  return (
    <div className={styles.app}>
      <a className={styles.skipLink} href="#playground">
        Skip to playground
      </a>
      <header className={styles.header}>
        <h1>
          funl <span>/ debugger</span>
        </h1>
        <a className={styles.guideLink} href="./learn.html">
          guide ↗
        </a>
      </header>
      <main id="playground" className={styles.main}>
        <Workbench
          key={exampleId}
          example={findExample(exampleId)}
          onExampleChange={setExampleId}
          view={view}
          onViewChange={changeView}
        />
      </main>
    </div>
  );
}

function Workbench({
  example,
  onExampleChange,
  view,
  onViewChange,
}: {
  readonly example: ExampleInfo;
  readonly onExampleChange: (id: ExampleId) => void;
  readonly view: ViewOptions;
  readonly onViewChange: (change: Partial<ViewOptions>) => void;
}) {
  const { showInternalSteps } = view;
  // The declared function whose verification the machine also runs, chosen
  // in its verdict row; an example about verification opens on one.
  const [verifying, setVerifying] = useState<number | null>(example.verifies ?? null);
  const machine = useMachine(example.id, verifying);
  const [selection, setSelection] = useState<BranchLocation | null>(null);
  const [budget, setBudget] = useState(1000);
  const [hoveredSource, setHoveredSource] = useState<SourceTarget | null>(null);
  const [focusedSource, setFocusedSource] = useState<SourceTarget | null>(null);
  // Which kind of Step produced the displayed state; it decides what counts as
  // the batch of transitions to highlight. Trace clicks show a single transition.
  const [granularity, setGranularity] = useState<"key" | "single">("key");
  // Hidden names in task text are numbered once per program (the workbench is
  // remade for each example), so a name reads the same in every row and step.
  const internalNumbers = useRef(new Map<string, number>()).current;
  const current = machine.current;
  // Verdicts belong to the program, not to a run: keep showing them while a
  // new machine starts.
  const verdicts = useRef<Verdicts | null>(null);
  if (current !== null) verdicts.current = current.verdicts;
  const verified = verdicts.current?.functions.find((found) => found.id === verifying) ?? null;
  // Everything below the controls shows either the live state or a replayed past one.
  const shown = machine.history ?? current;
  const viewingHistory = machine.history !== null;
  const steps = shown?.snapshot.steps ?? 0;
  const liveSteps = current?.snapshot.steps ?? 0;
  const snapshot = shown?.snapshot;
  const visible = (branch: BranchSnapshot): BranchSnapshot => ({
    ...branch,
    lastStep: showInternalSteps ? branch.lastStep : branch.lastVisibleStep,
    work: branch.work.filter((task) => showInternalSteps || !task.internal),
  });
  const visibleTrace = machine.trace.filter((event) => showInternalSteps || !event.internal);
  const latest = visibleTrace.filter((event) => event.step <= steps).at(-1);
  const keyStop = isKeyEvent;
  const shownStop = (event: StepEvent): boolean => showInternalSteps || !event.internal;
  // The transitions the last Step ran: the formerly next transition first, then
  // the wiring after it. Change highlighting and the executed flash use these.
  const batch = stepBatch(machine.trace, steps, granularity === "key" ? keyStop : shownStop);
  const headline = batch[0];
  const next = shown?.next ?? null;
  const headlineEvent = headline ?? latest;
  const headlineText = headlineEvent
    ? `${locationName(eventLocation(headlineEvent))}: ${innermostEvent(headlineEvent).message}`
    : "—";
  // Follow the branch that runs next, into nested searches too, unless the user
  // picked one. Fall back to where the last transition happened.
  const topLevel = snapshot?.branches ?? [];
  const fallback =
    topLevel.find((branch) => branch.status === "running") ??
    topLevel.find((branch) => branch.status === "succeeded") ??
    topLevel[0];
  const location =
    [
      selection,
      next ? eventLocation(next) : null,
      latest ? eventLocation(latest) : null,
      fallback ? { searchPath: [], branchId: fallback.id } : null,
    ].find((candidate) => candidate && findBranch(snapshot, candidate)) ?? undefined;
  const selectedRaw = location && findBranch(snapshot, location);
  const selected = selectedRaw && visible(selectedRaw);
  const searchPath = location?.searchPath ?? [];
  const highlight =
    previewHighlight(hoveredSource, snapshot, steps, visibleTrace) ??
    previewHighlight(focusedSource, snapshot, steps, visibleTrace) ??
    nextHighlight(next, shown?.snapshot) ??
    lastStepHighlight(selected);
  const sourceInteractions = { onHoverSource: setHoveredSource, onFocusSource: setFocusedSource };
  const terminal =
    current?.status === "complete" || current?.status === "stuck" || current?.status === "error";
  const blocked = machine.busy || machine.error !== null;
  // In history, stepping replays recorded transitions, so it works after completion.
  const stepDisabled = blocked || (terminal && !viewingHistory);
  const labels = {
    ready: "Ready",
    paused: "Paused",
    complete: "Complete",
    stuck: "Stuck",
    error: "Error",
    limited: "Step limit reached",
  };
  const status = machine.error
    ? "Execution error"
    : machine.busy
      ? "Preparing…"
      : viewingHistory
        ? "History"
        : current
          ? labels[current.status]
          : "Loading…";

  function reset(): void {
    clearPreview();
    setSelection(null);
    machine.reset();
  }

  function clearPreview(): void {
    setHoveredSource(null);
    setFocusedSource(null);
  }

  function send(command: Command): void {
    clearPreview();
    // Manual inspection lasts until execution resumes; follow the scheduler again.
    setSelection(null);
    machine.send(command);
  }

  /** Show the state after `step`; the live step returns to following execution. */
  function inspect(step: number, by: "key" | "single" = "single"): void {
    setGranularity(by);
    clearPreview();
    setSelection(null);
    machine.inspect(step);
  }

  function stepForward(by: "key" | "single"): void {
    setGranularity(by);
    if (!viewingHistory) {
      send({ kind: "step", granularity: by, showInternalSteps });
      return;
    }
    const target = nextStop(machine.trace, steps, by === "key" ? keyStop : shownStop);
    inspect(target ?? liveSteps, by);
  }

  /** Run a function's verification beside the program, or the program alone again. */
  function verify(id: number | null): void {
    clearPreview();
    setSelection(null);
    setVerifying(id);
  }

  function selectBranch(picked: BranchLocation): void {
    clearPreview();
    setSelection(picked);
  }

  return (
    <AmbiguousNamesContext value={ambiguousNames(shown?.snapshot ?? null, machine.trace)}>
      <section className={styles.toolbar} aria-label="Execution controls">
        <div className={styles.exampleField}>
          <span className={styles.fieldLabel}>Example</span>
          <ExamplePicker example={example} onChange={onExampleChange} />
        </div>
        <div className={styles.actions}>
          <button
            type="button"
            className={styles.button}
            disabled={blocked || steps === 0}
            title="Show the state at the previous key event. History is read-only; the machine is not rewound."
            onClick={() => inspect(previousStop(machine.trace, steps, keyStop), "key")}
          >
            <ControlIcon kind="back" /> Back
          </button>
          <button
            type="button"
            className={styles.primaryButton}
            disabled={stepDisabled}
            title="Run to the next key event: a variable gets a value, a computation, waiting or resuming, a fork, or a branch starting or ending."
            onClick={() => stepForward("key")}
          >
            <ControlIcon kind="step" /> Step
          </button>
          <button
            type="button"
            className={styles.button}
            disabled={stepDisabled}
            title="Run one machine transition, including scheduling and wiring."
            onClick={() => stepForward("single")}
          >
            <ControlIcon kind="step" /> Small step
          </button>
          <button
            type="button"
            className={styles.button}
            disabled={blocked || terminal}
            onClick={() => send({ kind: "run", budget })}
          >
            <ControlIcon kind="run" /> Run
          </button>
          <button type="button" className={styles.quietButton} onClick={reset}>
            <ControlIcon kind="reset" /> Reset
          </button>
          <label
            className={styles.checkbox}
            title="Show unused-result bookkeeping in tasks and trace. Small step then stops on it too."
          >
            <input
              type="checkbox"
              checked={showInternalSteps}
              disabled={machine.busy}
              onChange={(event) => {
                clearPreview();
                onViewChange({ showInternalSteps: event.target.checked });
              }}
            />
            Show internal steps
          </label>
        </div>
        <div className={styles.budgetField}>
          <label htmlFor="budget">Run budget</label>
          <span className={styles.selectControl}>
            <select
              id="budget"
              value={budget}
              onChange={(event) => setBudget(Number(event.target.value))}
            >
              <option value={25}>25 steps</option>
              <option value={100}>100 steps</option>
              <option value={1000}>1,000 steps</option>
            </select>
          </span>
        </div>
      </section>

      <div className={styles.executionBar}>
        <span
          className={styles.executionStatus}
          role="status"
          data-status={viewingHistory ? "history" : (current?.status ?? "ready")}
        >
          <span className={styles.statusDot} />
          {status}
        </span>
        {verifying !== null && (
          <span
            className={styles.verifyingNote}
            title="The machine also runs this function on an unknown argument: the verify search in the tree. Its worlds are the cases of that argument."
          >
            verifying <code>{verified?.name ?? "…"}</code>
          </span>
        )}
        <span className={styles.stepCounter} title="Machine transitions, including internal steps">
          <strong>{String(steps).padStart(2, "0")}</strong>
          {viewingHistory ? ` / ${liveSteps}` : ""} transitions
        </span>
        <span
          className={styles.latestEvent}
          aria-live="polite"
          aria-atomic="true"
          title={headlineText}
        >
          <RuntimeText text={steps === 0 ? "Initial state" : headlineText} />
        </span>
        {viewingHistory && (
          <button
            type="button"
            className={styles.liveButton}
            disabled={machine.busy}
            onClick={() => inspect(liveSteps)}
          >
            Back to live
          </button>
        )}
      </div>
      {machine.error && (
        <div className={styles.error} role="alert">
          {machine.error}
        </div>
      )}
      {!viewingHistory && current?.status === "limited" && (
        <div className={styles.limitNotice} role="status">
          Budget reached. Step or Run to continue.
        </div>
      )}
      {!viewingHistory && current?.status === "stuck" && (
        <div className={styles.limitNotice} role="status">
          No runnable tasks. See Pending tasks.
        </div>
      )}
      {!viewingHistory && current?.status === "error" && (
        <div className={styles.limitNotice} role="status">
          A check broke: a branch stopped with an error. See its diagnostic.
        </div>
      )}

      <div className={styles.workspace}>
        <div className={styles.leftColumn}>
          <ProgramPanel
            example={example}
            highlight={highlight}
            showCore={view.showCore}
            onShowCoreChange={(showCore) => onViewChange({ showCore })}
            verdicts={verdicts.current}
            verifying={verifying}
            onVerify={verify}
          />
          <section className={styles.results} aria-labelledby="results-title">
            <div className={styles.panelHeading}>
              <h2 id="results-title">
                Results <span className={styles.count}>{shown?.answers.length ?? 0}</span>
              </h2>
              <span className={styles.smallLabel}>Ordered prefix</span>
            </div>
            {shown?.answers.length ? (
              <ol className={styles.answerList}>
                {shown.answers.map((answer, index) => (
                  <li key={answer.branchId}>
                    <span>{String(index + 1).padStart(2, "0")}</span>
                    <code>
                      <RuntimeText text={answer.text} />
                    </code>
                  </li>
                ))}
              </ol>
            ) : (
              <p className={styles.empty}>
                {shown?.status === "complete" ? "No solutions." : "No results yet."}
              </p>
            )}
          </section>
        </div>
        <div className={styles.rightColumn}>
          <SearchTree
            branches={topLevel.map(visible)}
            selected={location}
            next={next ? eventLocation(next) : undefined}
            verifying={verified?.name ?? null}
            onSelect={selectBranch}
            {...sourceInteractions}
          />
          <Inspector
            branch={selected}
            searchPath={searchPath}
            snapshotStep={steps}
            recentEvents={batch.flatMap((event) => eventAt(event, searchPath) ?? [])}
            nextEvent={eventAt(next ?? undefined, searchPath)}
            hiddenTaskCount={(selectedRaw?.work.length ?? 0) - (selected?.work.length ?? 0)}
            outerValue={(outerId) => outerValue(snapshot, searchPath, outerId)}
            waitingForOuter={enclosingBranch(snapshot, searchPath)?.status === "running"}
            assumptions={(location && enclosingWorld(snapshot, location)?.assumptions) ?? null}
            showInternal={view.showInternalVariables}
            internalNumbers={internalNumbers}
            onShowInternalChange={(showInternalVariables) =>
              onViewChange({ showInternalVariables })
            }
            {...sourceInteractions}
          />
        </div>
      </div>
      <TracePanel
        events={machine.trace}
        showInternalSteps={showInternalSteps}
        totalSteps={liveSteps}
        viewedStep={viewingHistory ? steps : null}
        keyOnly={view.keyEventsOnly}
        onKeyOnlyChange={(keyEventsOnly) => onViewChange({ keyEventsOnly })}
        onInspect={machine.busy ? null : inspect}
        onClearPreview={clearPreview}
        {...sourceInteractions}
      />
    </AmbiguousNamesContext>
  );
}
