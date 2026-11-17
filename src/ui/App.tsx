import { Component, useEffect, useRef, useState } from "react";
import type { ReactNode } from "react";
import { catalog, findExample, initialExampleId } from "./catalog.ts";
import { ExamplePicker } from "./ExamplePicker.tsx";
import type { ExampleId, ExampleInfo } from "./catalog.ts";
import { Inspector, TracePanel } from "./panels.tsx";
import { SearchTree } from "./SearchTree.tsx";
import { ProgramPanel } from "./ProgramPanel.tsx";
import type { ProgramOrigin } from "./ProgramPanel.tsx";
import { checkSource } from "./checkSource.ts";
import {
  adoptStored,
  isDraftsKey,
  linkedProgram,
  loadDrafts,
  persistDraft,
  programLink,
  withDraft,
} from "./programs.ts";
import type { Draft, Drafts } from "./programs.ts";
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

/** A program a shared link opened over an example. It is not saved unless edited. */
interface SharedProgram {
  readonly exampleId: ExampleId;
  readonly source: string;
}

/** Where a link opens, and why the program it carries could not be shown, if so. */
interface Linked {
  readonly exampleId: ExampleId;
  readonly shared: SharedProgram | null;
  readonly problem: string | null;
}

/**
 * Where a link opens: the example `?example=id` names (from the guide, say),
 * otherwise the first; and the program a shared link carries, `#program=…`,
 * if it can be shown.
 */
function readLink(): Linked {
  const asked = new URLSearchParams(window.location.search).get("example");
  const exampleId = catalog.find((example) => example.id === asked)?.id ?? initialExampleId;
  const linked = linkedProgram(window.location.hash);
  if (linked.kind === "none") return { exampleId, shared: null, problem: null };
  if (linked.kind === "unreadable") {
    return { exampleId, shared: null, problem: "The link's program could not be decoded." };
  }
  const found = checkSource(linked.source);
  if (found !== null) {
    return { exampleId, shared: null, problem: `The link's program cannot run: ${found.message}` };
  }
  const same = linked.source === findExample(exampleId).source;
  return { exampleId, shared: same ? null : { exampleId, source: linked.source }, problem: null };
}

/**
 * Drafts the debugger can show. A saved program that no longer reads (an
 * older grammar, say) reopens in the editor over the example instead.
 */
function readableDrafts(drafts: Drafts): Drafts {
  return Object.fromEntries(
    Object.entries(drafts).map(([id, draft]) => {
      const original = catalog.find((example) => example.id === id)?.source;
      if (original === undefined || checkSource(draft.source) === null) return [id, draft];
      return [id, { source: original, editing: draft.editing ?? draft.source }];
    }),
  );
}

export function App() {
  const [start] = useState(() => ({ link: readLink(), drafts: readableDrafts(loadDrafts()) }));
  const [exampleId, setExampleId] = useState<ExampleId>(start.link.exampleId);
  const [shared, setShared] = useState<SharedProgram | null>(start.link.shared);
  // Editing a shared program stays in this tab; it is saved only once applied.
  const [sharedEditing, setSharedEditing] = useState<string | null>(null);
  const [linkProblem, setLinkProblem] = useState<string | null>(start.link.problem);
  const [drafts, setDrafts] = useState<Drafts>(start.drafts);
  const [view, setView] = useState<ViewOptions>(initialView);
  const [budget, setBudget] = useState(1000);
  const changeView = (change: Partial<ViewOptions>) => setView((old) => ({ ...old, ...change }));
  const example = findExample(exampleId);
  const draft = drafts[exampleId];
  // A link to the program already saved here is no different program.
  const sharedSource =
    shared?.exampleId === exampleId && shared.source !== draft?.source ? shared.source : null;
  // A shared program shows over a draft, which shows over the example.
  const source = sharedSource ?? draft?.source ?? example.source;
  const origin: ProgramOrigin =
    sharedSource !== null ? "shared" : source !== example.source ? "draft" : "example";
  const editing = sharedSource !== null ? sharedEditing : (draft?.editing ?? null);

  // Programs saved in another tab show here too; its open editors do not.
  useEffect(() => {
    const reload = (event: StorageEvent) => {
      if (!isDraftsKey(event.key)) return;
      setDrafts((old) => readableDrafts(adoptStored(old, loadDrafts())));
    };
    window.addEventListener("storage", reload);
    return () => window.removeEventListener("storage", reload);
  }, []);

  // The address for what is shown, for the handlers below to restore.
  const address = programLink(exampleId, sharedSource);
  const addressRef = useRef(address);
  addressRef.current = address;

  // A link opened on this same page changes only the hash; open it as a fresh
  // load would. Other hashes, like the skip link's, leave the program alone,
  // and the address goes back to a link to it.
  useEffect(() => {
    const open = () => {
      if (linkedProgram(window.location.hash).kind === "none") {
        window.history.replaceState(window.history.state, "", addressRef.current);
        return;
      }
      const link = readLink();
      setExampleId(link.exampleId);
      setShared(link.shared);
      setSharedEditing(null);
      setLinkProblem(link.problem);
    };
    window.addEventListener("hashchange", open);
    return () => window.removeEventListener("hashchange", open);
  }, []);

  // Keep the address a link to what is shown, so reloading keeps it.
  useEffect(() => {
    if (window.location.search + window.location.hash !== address) {
      window.history.replaceState(window.history.state, "", address);
    }
  }, [address, linkProblem]);

  // An edit of a shared program lives only in this tab: warn before it is lost.
  const unsavedShared = sharedEditing !== null && sharedEditing !== sharedSource;
  useEffect(() => {
    if (!unsavedShared) return;
    const warn = (event: BeforeUnloadEvent) => event.preventDefault();
    window.addEventListener("beforeunload", warn);
    return () => window.removeEventListener("beforeunload", warn);
  }, [unsavedShared]);

  function changeDraft(next: Draft | null): void {
    setDrafts((old) => withDraft(old, exampleId, next, example.source));
    persistDraft(exampleId, next, example.source);
  }

  function changeEditing(text: string | null): void {
    if (sharedSource !== null) setSharedEditing(text);
    else {
      changeDraft({
        source: draft?.source ?? example.source,
        ...(text === null ? {} : { editing: text }),
      });
    }
  }

  /** Run an edit; returns false when the user keeps the draft it would replace. */
  function apply(text: string): boolean {
    if (sharedSource !== null) {
      // Keeping an edit of a shared program saves it as this example's draft.
      const replaces =
        draft !== undefined &&
        ((draft.source !== example.source && draft.source !== text) || draft.editing !== undefined);
      if (replaces && !window.confirm(replaceDraftQuestion)) return false;
      setShared(null);
      setSharedEditing(null);
    }
    setLinkProblem(null);
    changeDraft({ source: text });
    return true;
  }

  /** Back to what lies under the program shown: a shared one's draft, or the example. */
  function revert(): void {
    setLinkProblem(null);
    if (shared?.exampleId === exampleId) {
      setShared(null);
      setSharedEditing(null);
      // A shared program equal to the draft was hidden by it; the draft goes too.
      if (sharedSource !== null) return;
    }
    changeDraft(null);
  }

  function changeExample(id: ExampleId): void {
    setLinkProblem(null);
    setExampleId(id);
  }

  const edited = new Set(
    catalog.flatMap((item) =>
      (drafts[item.id]?.source ?? item.source) !== item.source ? [item.id] : [],
    ),
  );
  // A new program is a new debugging session.
  const session = `${exampleId}\n${source}`;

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
        {linkProblem !== null && (
          <div className={styles.error} role="alert">
            {linkProblem} Showing {origin === "draft" ? "your draft" : "the example"} instead.
          </div>
        )}
        <WorkbenchBoundary key={session} onRecover={revert}>
          <Workbench
            key={session}
            example={example}
            source={source}
            origin={origin}
            edited={edited}
            editing={editing}
            onEditingChange={changeEditing}
            onApply={apply}
            onRevert={revert}
            onExampleChange={changeExample}
            budget={budget}
            onBudgetChange={setBudget}
            view={view}
            onViewChange={changeView}
          />
        </WorkbenchBoundary>
      </main>
    </div>
  );
}

const replaceDraftQuestion =
  "Keeping this program replaces your saved edit of this example. Replace it?";

/**
 * A program that passed checkSource can still fail to draw in some way no
 * check foresaw. Then offer the program under it, rather than a blank page.
 */
class WorkbenchBoundary extends Component<
  { readonly children: ReactNode; readonly onRecover: () => void },
  { readonly failure: string | null }
> {
  override state: { readonly failure: string | null } = { failure: null };

  static getDerivedStateFromError(error: unknown): { readonly failure: string } {
    return { failure: error instanceof Error ? error.message : "The program could not be shown." };
  }

  override render() {
    if (this.state.failure === null) return this.props.children;
    return (
      <div className={styles.error} role="alert">
        This program could not be shown: {this.state.failure}{" "}
        <button type="button" className={styles.button} onClick={this.props.onRecover}>
          Revert
        </button>
      </div>
    );
  }
}

function Workbench({
  example,
  source,
  origin,
  edited,
  editing,
  onEditingChange,
  onApply,
  onRevert,
  budget,
  onBudgetChange,
  onExampleChange,
  view,
  onViewChange,
}: {
  readonly example: ExampleInfo;
  readonly source: string;
  readonly origin: ProgramOrigin;
  /** Examples with a saved draft, marked in the picker. */
  readonly edited: ReadonlySet<ExampleId>;
  readonly editing: string | null;
  readonly onEditingChange: (text: string | null) => void;
  readonly onApply: (source: string) => boolean;
  readonly onRevert: () => void;
  /** Kept across programs, as a new program is still the same kind of run. */
  readonly budget: number;
  readonly onBudgetChange: (budget: number) => void;
  readonly onExampleChange: (id: ExampleId) => void;
  readonly view: ViewOptions;
  readonly onViewChange: (change: Partial<ViewOptions>) => void;
}) {
  const { showInternalSteps } = view;
  // The declared function whose verification the machine also runs, chosen
  // in its verdict row; an example about verification opens on one.
  // An edit may move or drop the declared function, so it opens on a plain run.
  const [verifying, setVerifying] = useState<number | null>(
    origin === "example" ? (example.verifies ?? null) : null,
  );
  const machine = useMachine(example.id, source, verifying);
  const [selection, setSelection] = useState<BranchLocation | null>(null);
  const [hoveredSource, setHoveredSource] = useState<SourceTarget | null>(null);
  const [focusedSource, setFocusedSource] = useState<SourceTarget | null>(null);
  // Which kind of Step produced the displayed state; it decides what counts as
  // the batch of transitions to highlight. Trace clicks show a single transition.
  const [granularity, setGranularity] = useState<"key" | "single">("key");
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
          <ExamplePicker example={example} edited={edited} onChange={onExampleChange} />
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
              onChange={(event) => onBudgetChange(Number(event.target.value))}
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
            source={source}
            origin={origin}
            editing={editing}
            onEditingChange={onEditingChange}
            onApply={onApply}
            onRevert={onRevert}
            shareLink={programLink(example.id, origin === "example" ? null : source)}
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
