import { Tabs } from "@base-ui/react/tabs";
import { useState } from "react";
import type { BranchSnapshot, StepEvent } from "../machine.ts";
import type { ExampleInfo } from "./catalog.ts";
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

export function ProgramPanel({ example }: { readonly example: ExampleInfo }) {
  return (
    <section className={styles.program} aria-labelledby="program-title">
      <div className={styles.panelHeading}>
        <h2 id="program-title">Program</h2>
        <span className={styles.smallLabel}>Read-only</span>
      </div>
      <pre className={styles.code}>
        <code>
          {example.source.split("\n").map((line, index) => (
            <span className={styles.codeLine} key={index}>
              <span className={styles.lineNumber} aria-hidden="true">
                {index + 1}
              </span>
              <span>
                {line.split(/(\bexists\b|\b\d+\b|\|)/g).map((token, tokenIndex) => (
                  <span
                    key={tokenIndex}
                    data-token={
                      token === "exists"
                        ? "keyword"
                        : token === "|"
                          ? "choice"
                          : /^\d+$/.test(token)
                            ? "number"
                            : "plain"
                    }
                  >
                    {token}
                  </span>
                ))}
              </span>
            </span>
          ))}
        </code>
      </pre>
    </section>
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

export function Inspector({ branch }: { readonly branch: BranchSnapshot | undefined }) {
  const [showInternal, setShowInternal] = useState(false);
  const bindings =
    branch?.bindings.filter((binding) => showInternal || !binding.name.startsWith("$")) ?? [];
  return (
    <section className={styles.inspector} aria-label="Branch inspector">
      <div className={styles.panelHeading}>
        <h2>
          Branch <code>{branch ? branchName(branch.id) : "—"}</code>
        </h2>
        {branch && <BranchBadge status={branch.status} />}
      </div>
      <Tabs.Root defaultValue="bindings" className={styles.inspectorTabs}>
        <Tabs.List className={styles.tabs} aria-label="Inspect branch state">
          <Tabs.Tab className={styles.tab} value="bindings">
            Bindings
          </Tabs.Tab>
          <Tabs.Tab className={styles.tab} value="tasks">
            Pending tasks <span className={styles.count}>{branch?.work.length ?? 0}</span>
          </Tabs.Tab>
        </Tabs.List>
        <Tabs.Panel value="bindings" className={styles.tabPanel}>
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
                        <code>{binding.binding}</code>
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
        </Tabs.Panel>
        <Tabs.Panel value="tasks" className={styles.tabPanel}>
          {branch?.status === "failed" && (
            <p className={styles.halted}>Branch failed. Remaining tasks halted.</p>
          )}
          <ol className={styles.taskList}>
            {branch?.work.map((task, index) => (
              <li className={styles.task} key={index} data-waiting={task.waiting !== null}>
                <span className={styles.taskNumber}>{index + 1}</span>
                <div>
                  <code>{task.description}</code>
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
          {branch?.work.length === 0 && <p className={styles.empty}>No pending tasks.</p>}
        </Tabs.Panel>
      </Tabs.Root>
      {branch?.diagnostic && (
        <p className={styles.diagnostic} data-status={branch.status}>
          {branch.diagnostic}
        </p>
      )}
      {branch?.status === "succeeded" && (
        <div className={styles.branchResult}>
          <span>Branch result</span>
          <code>{branch.output}</code>
        </div>
      )}
    </section>
  );
}

export function TracePanel({
  events,
  totalSteps,
}: {
  readonly events: readonly StepEvent[];
  readonly totalSteps: number;
}) {
  const [keyOnly, setKeyOnly] = useState(false);
  const visible = [...events]
    .reverse()
    .filter((event) => !keyOnly || event.kind !== "progress" || event.resumed);
  return (
    <section className={styles.tracePanel} aria-labelledby="trace-title">
      <div className={styles.panelHeading}>
        <div>
          <h2 id="trace-title">
            Execution trace <span className={styles.count}>{totalSteps}</span>
          </h2>
          <span className={styles.smallLabel}>
            {totalSteps > events.length ? `Last ${events.length} transitions · ` : ""}Newest first
          </span>
        </div>
        <label className={styles.checkbox}>
          <input
            type="checkbox"
            checked={keyOnly}
            onChange={(event) => setKeyOnly(event.target.checked)}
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
                data-latest={event.step === totalSteps}
              >
                <span className={styles.traceStep}>{String(event.step).padStart(2, "0")}</span>
                <code className={styles.traceBranch}>{branchName(event.branchId)}</code>
                <span
                  className={styles.eventKind}
                  data-kind={event.resumed ? "resumed" : event.kind}
                >
                  {event.resumed ? "resumed" : event.kind}
                </span>
                <span className={styles.traceMessage}>{event.message}</span>
              </li>
            ))}
          </ol>
        )}
      </div>
    </section>
  );
}
