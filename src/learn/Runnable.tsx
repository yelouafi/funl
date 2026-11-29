import { createContext, use, useEffect, useId, useMemo, useRef, useState } from "react";
import type { ReactNode, RefObject } from "react";
import { useCodeKeys } from "../ui/codeKeys.ts";
import { AmbiguousNamesContext, ambiguousNamesIn } from "../ui/variableNames.ts";
import { Code } from "./Code.tsx";
import { fitToWidth } from "./fit.ts";
import type { Mark } from "./Code.tsx";
import { run } from "./runner.ts";
import { RUN_BUDGET } from "./runProgram.ts";
import { Runtime } from "./Runtime.tsx";
import type { RunOptions, RunOutcome } from "./runProgram.ts";
import { whenText } from "../verdicts.ts";
import { snippets } from "./snippets.ts";
import type { Snippet, SnippetId } from "./snippets.ts";
import styles from "./Guide.module.css";

/**
 * Whether examples list verify's inconclusive functions, and say when it stopped
 * early. Set by the part (Part.showsInconclusive); findings always show.
 */
export const ShowsInconclusiveContext = createContext(false);

/** Runs settle this long after the last keystroke. */
const EDIT_DELAY_MS = 250;

/**
 * The outcome of running a source, re-run in the worker shortly after each
 * edit; at once when the change is not the reader typing (`typing` false),
 * such as the example laid out again for a new width.
 */
export function useOutcome(
  source: string,
  typing = true,
  options: RunOptions = {},
): RunOutcome | null {
  const unfoldRecursion = options.unfoldRecursion === true;
  const [outcome, setOutcome] = useState<RunOutcome | null>(null);
  // The first run starts at once; later ones wait for the typing to pause.
  const ran = useRef(false);
  useEffect(() => {
    let current = true;
    const timer = window.setTimeout(
      () => {
        void run(source, { unfoldRecursion }).then((result) => {
          if (current) setOutcome(result);
        });
      },
      ran.current && typing ? EDIT_DELAY_MS : 0,
    );
    ran.current = true;
    return () => {
      current = false;
      window.clearTimeout(timer);
    };
  }, [source, typing, unfoldRecursion]);
  return outcome;
}

/**
 * How many characters of code a line of the editor holds, or null before it
 * is measured. Measured on the editor's frame, not its text, which grows
 * with its longest line.
 */
export function useColumns(frame: RefObject<HTMLDivElement | null>): number | null {
  const [columns, setColumns] = useState<number | null>(null);
  useEffect(() => {
    const element = frame.current;
    const text = element?.querySelector("pre");
    if (!element || !text) return;
    const context = document.createElement("canvas").getContext("2d");
    const measure = () => {
      const style = getComputedStyle(text);
      if (context === null) return;
      context.font = `${style.fontSize} ${style.fontFamily}`;
      const character = context.measureText("0".repeat(20)).width / 20;
      const room =
        element.clientWidth - parseFloat(style.paddingLeft) - parseFloat(style.paddingRight);
      if (character > 0) setColumns(Math.floor(room / character));
    };
    measure();
    const observer = new ResizeObserver(measure);
    observer.observe(element);
    return () => observer.disconnect();
  }, [frame]);
  return columns;
}

/** A source the reader edits in place: a transparent textarea over the coloured text. */
export function Editor({
  source,
  onChange,
  marks,
  label,
  frame,
}: {
  readonly source: string;
  readonly onChange: (source: string) => void;
  readonly marks: readonly Mark[];
  readonly label: string;
  readonly frame?: RefObject<HTMLDivElement | null>;
}) {
  const onKeyDown = useCodeKeys();
  return (
    <div className={styles.editor} ref={frame}>
      <div className={styles.editorSize}>
        <pre className={styles.editorText} aria-hidden="true">
          <code>
            <Code text={source} marks={marks} />
            {"\n"}
          </code>
        </pre>
        <textarea
          className={styles.editorInput}
          aria-label={label}
          value={source}
          spellCheck={false}
          autoCapitalize="off"
          autoCorrect="off"
          onChange={(event) => onChange(event.target.value)}
          onKeyDown={onKeyDown}
        />
      </div>
    </div>
  );
}

export function outcomeMarks(outcome: RunOutcome | null): Mark[] {
  if (outcome === null) return [];
  const marks: Mark[] = [];
  for (const diagnostic of outcome.diagnostics) {
    const ranges =
      diagnostic.culprits.length > 0
        ? diagnostic.culprits
        : diagnostic.range === null
          ? []
          : [diagnostic.range];
    for (const range of ranges) marks.push({ ...range, kind: "culprit" });
  }
  const rejected = outcome.rejection?.range;
  if (rejected) {
    // An error at the end of the source still needs a character to show on.
    marks.push({
      start: rejected.start,
      end: Math.max(rejected.end, rejected.start + 1),
      kind: "rejected",
    });
  }
  return marks;
}

function lineOf(source: string, offset: number): number {
  return source.slice(0, offset).split("\n").length;
}

/** What the machine gave: the answers in order, or why there are none. */
function Answers({ outcome }: { readonly outcome: RunOutcome }) {
  if (outcome.status === "rejected") {
    return <span className={styles.bad}>{outcome.rejection?.message}</span>;
  }
  const answers = outcome.answers.map((answer, index) => (
    <span key={index}>
      {index > 0 && <span className={styles.bar}> | </span>}
      <code>
        <Runtime text={answer} />
      </code>
    </span>
  ));
  const none = outcome.answers.length === 0;
  switch (outcome.status) {
    case "complete":
      return none ? <span className={styles.quiet}>no answer: every branch failed</span> : answers;
    case "stuck":
      return (
        <>
          {answers}
          <span className={styles.warn}>
            {none ? "" : " then "}stuck:{" "}
            {outcome.stuckOn === null
              ? "work is waiting on an unknown that nothing binds"
              : outcome.stuckOn.replace(/\.$/, "")}
          </span>
        </>
      );
    case "error":
      return (
        <>
          {answers}
          <span className={styles.bad}>{none ? "" : " then "}error: searches nest too deep</span>
        </>
      );
    case "limited":
      return (
        <>
          {answers}
          <span className={styles.warn}>
            {none ? "" : " then "}still running after {RUN_BUDGET.toLocaleString("en")} steps
          </span>
        </>
      );
  }
}

/** The lines under an example's source: answers, failed branches, and verify's findings. */
export function Outcome({
  source,
  outcome,
}: {
  readonly source: string;
  readonly outcome: RunOutcome | null;
}) {
  if (outcome === null) {
    return (
      <div className={styles.outcome}>
        <div className={styles.outcomeRow}>
          <span className={styles.outcomeLabel}>gives</span>
          <span className={styles.quiet}>…</span>
        </div>
      </div>
    );
  }
  const showsInconclusive = use(ShowsInconclusiveContext);
  // Answers and reasons of one run share the top search's ids.
  const ambiguous = ambiguousNamesIn([
    ...outcome.answers,
    ...outcome.branches.map((branch) => branch.reason),
  ]);
  return (
    <AmbiguousNamesContext value={ambiguous}>
      <div className={styles.outcome} aria-live="polite">
        <div className={styles.outcomeRow}>
          <span className={styles.outcomeLabel}>gives</span>
          <span className={styles.answers}>
            <Answers outcome={outcome} />
          </span>
          {outcome.status !== "rejected" && (
            <span className={styles.steps}>{outcome.steps} steps</span>
          )}
        </div>
        {outcome.branches.length > 0 && (
          <div className={styles.outcomeRow}>
            <span className={styles.outcomeLabel}>
              {outcome.branches.length === 1 ? "1 branch" : `${outcome.branches.length} branches`}
            </span>
            <ul className={styles.reasons}>
              {outcome.branches.map((branch, index) => (
                <li key={index} data-status={branch.status}>
                  <span>{branch.status}</span> <Runtime text={branch.reason} />
                </li>
              ))}
            </ul>
          </div>
        )}
        {showsInconclusive && !outcome.verified && outcome.status !== "rejected" && (
          <div className={styles.outcomeRow}>
            <span className={styles.outcomeLabel} data-kind="verify">
              verify
            </span>
            <span className={styles.warn}>stopped early: some functions are unchecked</span>
          </div>
        )}
        {showsInconclusive && outcome.inconclusive.length > 0 && (
          <div className={styles.outcomeRow}>
            <span className={styles.outcomeLabel} data-kind="verify">
              verify
            </span>
            <ul className={styles.reasons}>
              {outcome.inconclusive.map((function_) => (
                <li
                  key={function_.name}
                  data-status="inconclusive"
                  title={function_.reasons.join(" ")}
                >
                  <code>{function_.name}</code> inconclusive
                  {function_.reasons[0] !== undefined && `: ${function_.reasons[0]}`}
                </li>
              ))}
            </ul>
          </div>
        )}
        {outcome.diagnostics.length > 0 && (
          <div className={styles.outcomeRow}>
            <span className={styles.outcomeLabel} data-kind="verify">
              verify
            </span>
            <ul className={styles.reasons}>
              {outcome.diagnostics.map((diagnostic, index) => (
                <li key={index} data-status="diagnostic">
                  {diagnostic.range !== null && (
                    <span>line {lineOf(source, diagnostic.range.start)}</span>
                  )}{" "}
                  {diagnostic.message}
                  {diagnostic.culprits.length > 0 && (
                    <>
                      {" at "}
                      {diagnostic.culprits.map((culprit, position) => (
                        <code key={position}>{source.slice(culprit.start, culprit.end)}</code>
                      ))}
                    </>
                  )}
                  {/* A finding says on which arguments. */}
                  {diagnostic.when.length > 0 && (
                    <span className={styles.quiet}> {whenText(diagnostic.when)}</span>
                  )}
                  {diagnostic.witness !== null && (
                    <span className={styles.quiet}>
                      , e.g. <code>{diagnostic.witness}</code>
                    </span>
                  )}
                </li>
              ))}
            </ul>
          </div>
        )}
      </div>
    </AmbiguousNamesContext>
  );
}

/**
 * An example the reader can change. It runs on the real machine and verifier
 * after every edit; the caption says what to look for or try.
 */
export function Run({ id, children }: { readonly id: SnippetId; readonly children?: ReactNode }) {
  const snippet: Snippet = snippets[id];
  const frame = useRef<HTMLDivElement>(null);
  const columns = useColumns(frame);
  // Until the reader edits it, the example is laid out for the width it has.
  const fitted = useMemo(
    () => (columns === null ? snippet.source : fitToWidth(snippet.source, columns)),
    [snippet.source, columns],
  );
  const [draft, setDraft] = useState<string | null>(null);
  const source = draft ?? fitted;
  const outcome = useOutcome(source, draft !== null, snippet);
  const captionId = useId();
  const edited = draft !== null && draft !== fitted;
  return (
    <figure className={styles.run} aria-describedby={children ? captionId : undefined}>
      <div className={styles.runBody}>
        <Editor
          source={source}
          onChange={setDraft}
          marks={outcomeMarks(outcome)}
          label="Example source, editable"
          frame={frame}
        />
        <div className={styles.runTools}>
          {edited ? (
            <button type="button" className={styles.tool} onClick={() => setDraft(null)}>
              reset
            </button>
          ) : (
            snippet.debug !== undefined && (
              <a
                className={styles.tool}
                href={`./debugger.html?example=${snippet.debug}`}
                title="Step through this program in the debugger"
              >
                step it ↗
              </a>
            )
          )}
        </div>
        <Outcome source={source} outcome={outcome} />
      </div>
      {children && (
        <figcaption id={captionId} className={styles.caption}>
          {children}
        </figcaption>
      )}
    </figure>
  );
}
