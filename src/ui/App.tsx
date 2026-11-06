import { useState } from "react";
import { catalog, exampleGroups, findExample, initialExampleId } from "./catalog.ts";
import type { ExampleId, ExampleInfo } from "./catalog.ts";
import { Inspector, TracePanel } from "./panels.tsx";
import { SearchTree } from "./SearchTree.tsx";
import { ProgramPanel } from "./ProgramPanel.tsx";
import { RuntimeText } from "./RuntimeText.tsx";
import { lastStepHighlight, previewHighlight } from "./sourceHighlight.ts";
import type { SourceTarget } from "./sourceHighlight.ts";
import type { Command } from "./worker/protocol.ts";
import { useMachine } from "./useMachine.ts";
import styles from "./App.module.css";

function ControlIcon({ kind }: { readonly kind: "step" | "run" | "reset" }) {
  const paths = {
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

export function App() {
  const [exampleId, setExampleId] = useState<ExampleId>(initialExampleId);
  const [showInternalSteps, setShowInternalSteps] = useState(false);
  return (
    <div className={styles.app}>
      <a className={styles.skipLink} href="#playground">
        Skip to playground
      </a>
      <header className={styles.header}>
        <h1>
          funl <span>/ debugger</span>
        </h1>
      </header>
      <main id="playground" className={styles.main}>
        <Workbench
          key={exampleId}
          example={findExample(exampleId)}
          onExampleChange={setExampleId}
          showInternalSteps={showInternalSteps}
          onInternalStepsChange={setShowInternalSteps}
        />
      </main>
    </div>
  );
}

function Workbench({
  example,
  onExampleChange,
  showInternalSteps,
  onInternalStepsChange,
}: {
  readonly example: ExampleInfo;
  readonly onExampleChange: (id: ExampleId) => void;
  readonly showInternalSteps: boolean;
  readonly onInternalStepsChange: (show: boolean) => void;
}) {
  const machine = useMachine(example.id);
  const [selectedId, setSelectedId] = useState<string | null>(null);
  const [budget, setBudget] = useState(1000);
  const [hoveredSource, setHoveredSource] = useState<SourceTarget | null>(null);
  const [focusedSource, setFocusedSource] = useState<SourceTarget | null>(null);
  const current = machine.current;
  const branches = (current?.snapshot.branches ?? []).map((branch) => ({
    ...branch,
    lastStep: showInternalSteps ? branch.lastStep : branch.lastVisibleStep,
    work: branch.work.filter((task) => showInternalSteps || !task.internal),
  }));
  const visibleTrace = machine.trace.filter((event) => showInternalSteps || !event.internal);
  const latest = visibleTrace.at(-1);
  // The transition that produced the displayed state, for change highlighting.
  const lastRawEvent = machine.trace.at(-1);
  const currentEvent = lastRawEvent?.step === current?.snapshot.steps ? lastRawEvent : undefined;
  const selected =
    branches.find((branch) => branch.id === selectedId) ??
    branches.find((branch) => branch.id === current?.snapshot.nextStep?.branchId) ??
    branches.find((branch) => branch.id === latest?.branchId) ??
    branches.find((branch) => branch.status === "running") ??
    branches.find((branch) => branch.status === "succeeded") ??
    branches[0];
  const steps = current?.snapshot.steps ?? 0;
  const highlight =
    previewHighlight(hoveredSource, selected, steps, visibleTrace) ??
    previewHighlight(focusedSource, selected, steps, visibleTrace) ??
    lastStepHighlight(selected);
  const sourceInteractions = { onHoverSource: setHoveredSource, onFocusSource: setFocusedSource };
  const terminal = current?.status === "complete" || current?.status === "stuck";
  const disabled = machine.busy || terminal || machine.error !== null;
  const labels = {
    ready: "Ready",
    paused: "Paused",
    complete: "Complete",
    stuck: "Stuck",
    limited: "Step limit reached",
  };
  const status = machine.error
    ? "Execution error"
    : machine.busy
      ? "Preparing…"
      : current
        ? labels[current.status]
        : "Loading…";

  function reset(): void {
    clearPreview();
    setSelectedId(null);
    machine.reset();
  }

  function clearPreview(): void {
    setHoveredSource(null);
    setFocusedSource(null);
  }

  function send(command: Command): void {
    clearPreview();
    // Manual inspection lasts until execution resumes; follow the scheduler again.
    setSelectedId(null);
    machine.send(command);
  }

  function selectBranch(id: string): void {
    clearPreview();
    setSelectedId(id);
  }

  return (
    <>
      <section className={styles.toolbar} aria-label="Execution controls">
        <div className={styles.exampleField}>
          <label htmlFor="example">Example</label>
          <span className={styles.selectControl}>
            <select
              id="example"
              value={example.id}
              onChange={(event) => onExampleChange(findExample(event.target.value).id)}
            >
              {exampleGroups.map((group) => (
                <optgroup key={group} label={group}>
                  {catalog.map((item, index) =>
                    item.group === group ? (
                      <option key={item.id} value={item.id}>
                        {String(index + 1).padStart(2, "0")} · {item.title}
                      </option>
                    ) : null,
                  )}
                </optgroup>
              ))}
            </select>
          </span>
        </div>
        <div className={styles.actions}>
          <button
            type="button"
            className={styles.primaryButton}
            disabled={disabled}
            title="Run to the next key event: a variable gets a value, a computation, waiting or resuming, a fork, or a branch ending."
            onClick={() => send({ kind: "step", granularity: "key", showInternalSteps })}
          >
            <ControlIcon kind="step" /> Step
          </button>
          <button
            type="button"
            className={styles.button}
            disabled={disabled}
            title="Run one machine transition, including scheduling and wiring."
            onClick={() => send({ kind: "step", granularity: "single", showInternalSteps })}
          >
            <ControlIcon kind="step" /> Small step
          </button>
          <button
            type="button"
            className={styles.button}
            disabled={disabled}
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
                onInternalStepsChange(event.target.checked);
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
          data-status={current?.status ?? "ready"}
        >
          <span className={styles.statusDot} />
          {status}
        </span>
        <span className={styles.stepCounter} title="Machine transitions, including internal steps">
          <strong>{String(steps).padStart(2, "0")}</strong> transitions
        </span>
        <span
          className={styles.latestEvent}
          aria-live="polite"
          aria-atomic="true"
          title={latest?.message}
        >
          <RuntimeText text={latest?.message ?? "—"} />
        </span>
      </div>
      {machine.error && (
        <div className={styles.error} role="alert">
          {machine.error}
        </div>
      )}
      {current?.status === "limited" && (
        <div className={styles.limitNotice} role="status">
          Budget reached. Step or Run to continue.
        </div>
      )}
      {current?.status === "stuck" && (
        <div className={styles.limitNotice} role="status">
          No runnable tasks. See Pending tasks.
        </div>
      )}

      <div className={styles.workspace}>
        <div className={styles.leftColumn}>
          <ProgramPanel example={example} highlight={highlight} />
          <section className={styles.results} aria-labelledby="results-title">
            <div className={styles.panelHeading}>
              <h2 id="results-title">
                Results <span className={styles.count}>{current?.answers.length ?? 0}</span>
              </h2>
              <span className={styles.smallLabel}>Ordered prefix</span>
            </div>
            {current?.answers.length ? (
              <ol className={styles.answerList}>
                {current.answers.map((answer, index) => (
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
                {current?.status === "complete" ? "No solutions." : "No results yet."}
              </p>
            )}
          </section>
        </div>
        <div className={styles.rightColumn}>
          <SearchTree
            branches={branches}
            selectedId={selected?.id}
            nextBranchId={current?.snapshot.nextStep?.branchId}
            onSelect={selectBranch}
            {...sourceInteractions}
          />
          <Inspector
            showInternalSteps={showInternalSteps}
            branch={selected}
            snapshotStep={steps}
            currentEvent={currentEvent}
            hiddenTaskCount={
              (current?.snapshot.branches.find((branch) => branch.id === selected?.id)?.work
                .length ?? 0) - (selected?.work.length ?? 0)
            }
            {...sourceInteractions}
          />
        </div>
      </div>
      <TracePanel
        events={machine.trace}
        showInternalSteps={showInternalSteps}
        totalSteps={steps}
        onClearPreview={clearPreview}
        {...sourceInteractions}
      />
    </>
  );
}
