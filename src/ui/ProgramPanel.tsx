import { useEffect, useMemo, useRef, useState } from "react";
import type { MouseEvent } from "react";
import { corePrinted, coreRange, printCore } from "../coreView.ts";
import { infer } from "../infer.ts";
import type { Inference } from "../infer.ts";
import { countText } from "../shape.ts";
import type { SourceRange } from "../source.ts";
import { keywords } from "../lexer.ts";
import { parse } from "../parser.ts";
import type { Expression } from "../ast.ts";
import type { ExampleInfo } from "./catalog.ts";
import { highlightedLines } from "./sourceHighlight.ts";
import type { SourceHighlight } from "./sourceHighlight.ts";
import styles from "./App.module.css";

function Syntax({ text }: { readonly text: string }) {
  return text.split(/([A-Za-z_]\w*|\b\d+\b|\|)/g).map((token, index) => (
    <span
      key={index}
      data-token={
        keywords.has(token)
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
  ));
}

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
      title="Inferred for this core node, not enforced: the shape of its values and how many results it can give. Click a node to inspect it."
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

export function ProgramPanel({
  example,
  highlight,
  showCore,
  onShowCoreChange,
}: {
  readonly example: ExampleInfo;
  readonly highlight: SourceHighlight | null;
  /** Whether the Core view is on; kept across examples by the app. */
  readonly showCore: boolean;
  readonly onShowCoreChange: (show: boolean) => void;
}) {
  const codeRef = useRef<HTMLPreElement>(null);
  // Catalog sources always parse; the worker reports any error for the run itself.
  const program = useMemo(() => parse(example.source), [example.source]);
  const core = useMemo(() => printCore(program), [program]);
  const inference = useMemo(() => (showCore ? infer(program) : null), [program, showCore]);
  // A core node clicked to inspect, until the step or the program changes.
  const [inspected, setInspected] = useState<SourceRange | null>(null);
  const sourceRange = highlight?.source ?? null;
  useEffect(() => setInspected(null), [sourceRange?.start, sourceRange?.end, example.source]);
  const stepRange = showCore ? coreRange(core, sourceRange) : sourceRange;
  const range = showCore && inspected !== null ? inspected : stepRange;
  const text = showCore ? core.text : example.source;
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
          <label
            className={styles.checkbox}
            title="Show the program as the machine runs it: declarations as exists, annotations and parameters as matches, and uses of a var as reads."
          >
            <input
              type="checkbox"
              checked={showCore}
              onChange={(event) => onShowCoreChange(event.target.checked)}
            />
            Core
          </label>
        </div>
        <span
          id="source-context"
          className={styles.sourceContext}
          aria-live="polite"
          title={highlight?.description}
        >
          {highlight
            ? `${highlight.label}${sourceRange === null ? " · no source" : ""}`
            : "Read-only"}
        </span>
      </div>
      <pre
        className={styles.code}
        ref={codeRef}
        data-highlight-kind={showCore && inspected !== null ? "preview" : highlight?.kind}
        onClick={inspect}
      >
        <code>
          {lines.map((line, index) => (
            <span className={styles.codeLine} key={index} data-highlighted={line.marked.length > 0}>
              <span className={styles.lineNumber} aria-hidden="true">
                {index + 1}
              </span>
              <span data-line-start={lineStarts[index]}>
                <Syntax text={line.before} />
                {line.marked && (
                  <mark className={styles.sourceMark}>
                    <Syntax text={line.marked} />
                  </mark>
                )}
                <Syntax text={line.after} />
              </span>
            </span>
          ))}
        </code>
      </pre>
      {inference !== null && <InferenceLine inference={inference} node={shown} />}
      <details className={styles.exampleNotes}>
        <summary>Example notes</summary>
        <div>
          <p>{example.insight}</p>
          <p className={styles.expectedResult}>
            <span>Expected: </span>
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
