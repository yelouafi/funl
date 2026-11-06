import { useState } from "react";
import { catalog, findExample } from "./catalog.ts";
import type { ExampleId, ExampleInfo } from "./catalog.ts";
import { Branches, Inspector, ProgramPanel, TracePanel } from "./panels.tsx";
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
  const [exampleId, setExampleId] = useState<ExampleId>("constrainedSum");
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
        />
      </main>
    </div>
  );
}

function Workbench({
  example,
  onExampleChange,
}: {
  readonly example: ExampleInfo;
  readonly onExampleChange: (id: ExampleId) => void;
}) {
  const machine = useMachine(example.id);
  const [selectedId, setSelectedId] = useState<string | null>(null);
  const [budget, setBudget] = useState(1000);
  const current = machine.current;
  const branches = current?.snapshot.branches ?? [];
  const selected =
    branches.find((branch) => branch.id === selectedId) ??
    branches.find((branch) => branch.status === "running") ??
    branches.find((branch) => branch.status === "succeeded") ??
    branches[0];
  const steps = current?.snapshot.steps ?? 0;
  const latest = machine.trace.at(-1);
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
    setSelectedId(null);
    machine.reset();
  }

  return (
    <>
      <section className={styles.toolbar} aria-label="Execution controls">
        <div className={styles.exampleField}>
          <label htmlFor="example">Example</label>
          <select
            id="example"
            value={example.id}
            onChange={(event) => onExampleChange(findExample(event.target.value).id)}
          >
            {catalog.map((item) => (
              <option key={item.id} value={item.id}>
                {item.title}
              </option>
            ))}
          </select>
        </div>
        <div className={styles.actions}>
          <button
            type="button"
            className={styles.primaryButton}
            disabled={disabled}
            onClick={() => machine.send({ kind: "step" })}
          >
            <ControlIcon kind="step" /> Step
          </button>
          <button
            type="button"
            className={styles.button}
            disabled={disabled}
            onClick={() => machine.send({ kind: "run", budget })}
          >
            <ControlIcon kind="run" /> Run
          </button>
          <button type="button" className={styles.quietButton} onClick={reset}>
            <ControlIcon kind="reset" /> Reset
          </button>
        </div>
        <div className={styles.budgetField}>
          <label htmlFor="budget">Run budget</label>
          <select
            id="budget"
            value={budget}
            onChange={(event) => setBudget(Number(event.target.value))}
          >
            <option value={25}>25 steps</option>
            <option value={100}>100 steps</option>
            <option value={1000}>1,000 steps</option>
          </select>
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
        <span className={styles.stepCounter}>
          <strong>{String(steps).padStart(2, "0")}</strong> transitions
        </span>
        <span
          className={styles.latestEvent}
          aria-live="polite"
          aria-atomic="true"
          title={latest?.message}
        >
          {latest?.message ?? "—"}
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
          <ProgramPanel example={example} />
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
                    <code>{answer.text}</code>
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
          <Branches branches={branches} selectedId={selected?.id} onSelect={setSelectedId} />
          <Inspector branch={selected} />
        </div>
      </div>
      <TracePanel events={machine.trace} totalSteps={steps} />
    </>
  );
}
