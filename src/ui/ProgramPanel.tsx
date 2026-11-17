import { useEffect, useMemo, useRef, useState } from "react";
import type { MouseEvent } from "react";
import { corePrinted, coreRange, printCore } from "../coreView.ts";
import { infer } from "../infer.ts";
import type { Inference } from "../infer.ts";
import { countText } from "../shape.ts";
import type { SourceRange } from "../source.ts";
import { parse } from "../parser.ts";
import type { Expression } from "../ast.ts";
import type { Verdicts } from "../verdicts.ts";
import type { ExampleInfo } from "./catalog.ts";
import { VerdictList } from "./VerdictList.tsx";
import { SyntaxPieces, piecesBetween, syntaxPieces } from "./syntax.tsx";
import { SourceEditor } from "./SourceEditor.tsx";
import { checkSource } from "./checkSource.ts";
import { shareable } from "./programs.ts";
import type { SourceProblem } from "./checkSource.ts";
import { highlightedLines } from "./sourceHighlight.ts";
import type { SourceHighlight } from "./sourceHighlight.ts";
import styles from "./App.module.css";

/**
 * What inference says of the core node in view: its shape, how many results it
 * can give, the shape of a name it binds, and any problem it may have.
 */
function InferenceLine({
  inference,
  node,
}: {
  readonly inference: Inference;
  readonly node: Expression | null;
}) {
  const info = node === null ? undefined : inference.info(node);
  return (
    <div
      className={styles.inference}
      aria-live="polite"
      title="Inferred for this core node, not enforced: the shape of its values, how many results it can give, and the facts known about integers once it succeeds. Click a node to inspect it."
    >
      {info === undefined ? (
        <span className={styles.inferenceMuted}>
          {node === null ? "Click a node to infer" : "Not reached by inference"}
        </span>
      ) : (
        <>
          <code>{inference.shapeText(info.shape)}</code>
          <span>{info.count === null ? "no result" : countText(info.count)}</span>
          {info.binder !== null && (
            <code>
              {info.binder.name}: {inference.shapeText(info.binder.shape)}
            </code>
          )}
          {info.facts.length > 0 && (
            <code className={styles.inferenceFacts} title="Facts known once this node succeeds">
              {info.facts.join(", ")}
            </code>
          )}
          {info.notes.map((note) => (
            <span key={note} className={styles.inferenceNote}>
              {note}
            </span>
          ))}
        </>
      )}
      {!inference.complete && <span className={styles.inferenceMuted}>partial</span>}
    </div>
  );
}

/** How the running program differs from the example's own. */
export type ProgramOrigin = "example" | "draft" | "shared";

export function ProgramPanel({
  example,
  source,
  origin,
  editing,
  onEditingChange,
  onApply,
  onRevert,
  shareLink,
  highlight,
  showCore,
  onShowCoreChange,
  verdicts,
  verifying,
  onVerify,
}: {
  readonly example: ExampleInfo;
  /** The program the debugger runs: the example's, a saved draft, or a shared one. */
  readonly source: string;
  readonly origin: ProgramOrigin;
  /** The text in the editor; null when the program is shown read-only. */
  readonly editing: string | null;
  readonly onEditingChange: (text: string | null) => void;
  /** Run an edited source that reads; false when the user kept what it would replace. */
  readonly onApply: (source: string) => boolean;
  /** Drop the draft or shared program for the one under it. */
  readonly onRevert: () => void;
  /** A link to this example that carries the program when it is not the example's. */
  readonly shareLink: string;
  /** What verify finds, from the worker; null until it has loaded the program. */
  readonly verdicts: Verdicts | null;
  /** The function whose verification the debugger is stepping; null for a plain run. */
  readonly verifying: number | null;
  readonly onVerify: (id: number | null) => void;
  readonly highlight: SourceHighlight | null;
  /** Whether the Core view is on; kept across examples by the app. */
  readonly showCore: boolean;
  readonly onShowCoreChange: (show: boolean) => void;
}) {
  const codeRef = useRef<HTMLPreElement>(null);
  // Every program shown passed checkSource (App), so this parse succeeds;
  // WorkbenchBoundary catches what no check foresaw.
  const program = useMemo(() => parse(source), [source]);
  const core = useMemo(() => printCore(program), [program]);
  // The analysis's own view, shapes and counts per core node. Verdicts come
  // from the worker, which runs the verifications.
  const inference = useMemo(() => (showCore ? infer(program) : null), [program, showCore]);
  // A core node clicked to inspect, or a diagnostic's source, until the step
  // or the program changes.
  const [inspected, setInspected] = useState<SourceRange | null>(null);
  const [pointed, setPointed] = useState<SourceRange | null>(null);
  const sourceRange = highlight?.source ?? null;
  useEffect(() => {
    setInspected(null);
    setPointed(null);
  }, [sourceRange?.start, sourceRange?.end, source]);
  const stepRange = showCore ? coreRange(core, sourceRange) : sourceRange;
  const pointedRange = pointed === null ? null : showCore ? coreRange(core, pointed) : pointed;
  const previewed = pointedRange ?? (showCore ? inspected : null);
  const range = previewed ?? stepRange;
  const text = showCore ? core.text : source;
  // Why the last edit could not run, until the text changes again.
  const [problem, setProblem] = useState<SourceProblem | null>(null);
  const [copied, setCopied] = useState<"copied" | "failed" | null>(null);
  useEffect(() => {
    if (copied === null) return;
    const timer = window.setTimeout(() => setCopied(null), 1600);
    return () => window.clearTimeout(timer);
  }, [copied]);

  // The editor takes focus when the user opens it, not when a reload or an
  // example switch reopens a saved one; Edit takes it back after Cancel.
  const [focusEditor, setFocusEditor] = useState(false);
  const editButton = useRef<HTMLButtonElement>(null);
  const [returnFocus, setReturnFocus] = useState(false);
  useEffect(() => {
    if (editing === null && returnFocus) {
      editButton.current?.focus();
      setReturnFocus(false);
    }
  }, [editing, returnFocus]);
  const canShare = origin === "example" || shareable(source);

  function edit(): void {
    setProblem(null);
    setFocusEditor(true);
    onEditingChange(source);
  }

  function apply(): void {
    if (editing === null) return;
    const found = checkSource(editing);
    setProblem(found);
    if (found === null) onApply(editing);
  }

  function cancel(): void {
    if (editing !== null && editing !== source && !window.confirm("Discard your changes?")) return;
    setProblem(null);
    setReturnFocus(true);
    onEditingChange(null);
  }

  function revert(): void {
    if (origin === "draft" && !window.confirm("Discard your edit of this example?")) return;
    onRevert();
  }

  function share(): void {
    const link = new URL(shareLink, window.location.href).href;
    // The clipboard is missing outside secure origins, such as a LAN address.
    if (navigator.clipboard === undefined) {
      setCopied("failed");
      return;
    }
    navigator.clipboard.writeText(link).then(
      () => setCopied("copied"),
      () => setCopied("failed"),
    );
  }
  const shown = showCore && range !== null ? (corePrinted(core, range)?.expression ?? null) : null;
  const lines = highlightedLines(text, range);
  // Where each line starts in the text; core lines end with a plain newline.
  const lineStarts: number[] = [];
  let offset = 0;
  for (const line of lines) {
    lineStarts.push(offset);
    offset += line.before.length + line.marked.length + line.after.length + 1;
  }

  // In the core view a click inspects the innermost node under it.
  function inspect(event: MouseEvent<HTMLPreElement>): void {
    if (!showCore) return;
    const selection = window.getSelection();
    if (selection === null || !selection.isCollapsed || selection.anchorNode === null) return;
    const anchor = selection.anchorNode;
    const element = anchor instanceof Element ? anchor : anchor.parentElement;
    const line = element?.closest<HTMLElement>("[data-line-start]");
    if (!line || !event.currentTarget.contains(line)) return;
    const before = document.createRange();
    before.setStart(line, 0);
    before.setEnd(anchor, selection.anchorOffset);
    const offset = Number(line.dataset.lineStart) + before.toString().length;
    setPointed(null);
    setInspected(corePrinted(core, { start: offset, end: offset })?.core ?? null);
  }
  useEffect(() => {
    const code = codeRef.current;
    const first = code?.querySelector<HTMLElement>('[data-highlighted="true"]');
    if (!code || !first) return;
    const bounds = code.getBoundingClientRect();
    const line = first.getBoundingClientRect();
    // Scroll only the source pane. Hovering a trace must not move the whole page.
    if (line.top < bounds.top || line.bottom > bounds.bottom) {
      code.scrollTop += line.top - bounds.top;
    }
  }, [range?.start, range?.end, showCore]);

  return (
    <section className={styles.program} aria-labelledby="program-title">
      <div className={styles.panelHeading}>
        <div className={styles.programTitle}>
          <h2 id="program-title">Program</h2>
          {origin !== "example" && editing === null && (
            <span
              className={styles.editedTag}
              title={
                origin === "draft"
                  ? "Your edit of this example, saved in this browser"
                  : "A program from a shared link; edit it to keep it"
              }
            >
              {origin === "draft" ? "edited" : "shared"}
            </span>
          )}
          <label
            className={styles.checkbox}
            title="Show the program as the machine runs it: declarations as exists, annotations and parameters as matches, and uses of a var as reads."
          >
            <input
              type="checkbox"
              disabled={editing !== null}
              checked={showCore}
              onChange={(event) => onShowCoreChange(event.target.checked)}
            />
            Core
          </label>
        </div>
        {editing === null ? (
          <div className={styles.programActions}>
            <span
              id="source-context"
              className={styles.sourceContext}
              aria-live="polite"
              title={highlight?.description}
            >
              {highlight ? `${highlight.label}${sourceRange === null ? " · no source" : ""}` : ""}
            </span>
            <button type="button" className={styles.button} ref={editButton} onClick={edit}>
              Edit
            </button>
            {origin !== "example" && (
              <button
                type="button"
                className={styles.quietButton}
                title={
                  origin === "draft"
                    ? "Discard your edit and run the example as written"
                    : "Leave the shared program"
                }
                onClick={revert}
              >
                Revert
              </button>
            )}
            <button
              type="button"
              className={styles.quietButton}
              title={
                canShare
                  ? "Copy a link to this example, with the program when you edited it"
                  : "This program is too long to carry in a link"
              }
              disabled={!canShare}
              onClick={share}
            >
              {copied === "copied" ? "Copied" : copied === "failed" ? "Copy failed" : "Share"}
            </button>
          </div>
        ) : (
          <div className={styles.programActions}>
            <button type="button" className={styles.quietButton} onClick={cancel}>
              Cancel
            </button>
            <button
              type="button"
              className={styles.primaryButton}
              title="Load the edited program into the debugger (Ctrl+Enter or ⌘+Enter)"
              onClick={apply}
            >
              Apply
            </button>
          </div>
        )}
      </div>
      {editing !== null ? (
        <SourceEditor
          text={editing}
          onChange={(text) => {
            setProblem(null);
            onEditingChange(text);
          }}
          onSubmit={apply}
          autoFocus={focusEditor}
          problem={problem?.range ?? null}
        />
      ) : (
        <pre
          className={styles.code}
          ref={codeRef}
          data-highlight-kind={previewed !== null ? "preview" : highlight?.kind}
          onClick={inspect}
        >
          <code>
            {lines.map((line, index) => {
              // Colour the whole line, then cut it at the mark.
              const coloured = syntaxPieces(
                line.before + line.marked + line.after,
                showCore ? "core" : "source",
              );
              const markStart = line.before.length;
              const markEnd = markStart + line.marked.length;
              return (
                <span
                  className={styles.codeLine}
                  key={index}
                  data-highlighted={line.marked.length > 0}
                >
                  <span className={styles.lineNumber} aria-hidden="true">
                    {index + 1}
                  </span>
                  <span data-line-start={lineStarts[index]}>
                    <SyntaxPieces pieces={piecesBetween(coloured, 0, markStart)} />
                    {line.marked && (
                      <mark className={styles.sourceMark}>
                        <SyntaxPieces pieces={piecesBetween(coloured, markStart, markEnd)} />
                      </mark>
                    )}
                    <SyntaxPieces pieces={piecesBetween(coloured, markEnd, Infinity)} />
                  </span>
                </span>
              );
            })}
          </code>
        </pre>
      )}
      {editing !== null && problem !== null && (
        <div className={styles.sourceProblem} role="alert">
          {problem.message}
        </div>
      )}
      {editing === null && verdicts !== null && (
        <VerdictList
          verdicts={verdicts}
          source={source}
          verifying={verifying}
          onVerify={onVerify}
          onPoint={(range) => {
            setInspected(null);
            setPointed(range);
          }}
        />
      )}
      {editing === null && inference !== null && (
        <InferenceLine inference={inference} node={shown} />
      )}
      <details className={styles.exampleNotes}>
        <summary>Example notes</summary>
        <div>
          <p>{example.insight}</p>
          <p className={styles.expectedResult}>
            <span>{origin === "example" ? "Expected: " : "Expected, as written: "}</span>
            {example.expectedStatus === "stuck" ? (
              "stuck; no answers yet"
            ) : example.expectedStatus === "error" ? (
              "an error: a check breaks"
            ) : example.expectedStatus === "limited" ? (
              "never finishes; a run stops at its step budget"
            ) : example.expectedAnswers.length === 0 ? (
              "no solutions"
            ) : (
              <code>{example.expectedAnswers.join(" | ")}</code>
            )}
          </p>
        </div>
      </details>
    </section>
  );
}
