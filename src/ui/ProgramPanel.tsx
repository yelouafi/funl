import { useEffect, useMemo, useRef, useState } from "react";
import { coreRange, printCore } from "../coreView.ts";
import { keywords } from "../lexer.ts";
import { parse } from "../parser.ts";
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

export function ProgramPanel({
  example,
  highlight,
}: {
  readonly example: ExampleInfo;
  readonly highlight: SourceHighlight | null;
}) {
  const codeRef = useRef<HTMLPreElement>(null);
  const [showCore, setShowCore] = useState(false);
  // Catalog sources always parse; the worker reports any error for the run itself.
  const core = useMemo(() => printCore(parse(example.source)), [example.source]);
  const sourceRange = highlight?.source ?? null;
  const range = showCore ? coreRange(core, sourceRange) : sourceRange;
  const text = showCore ? core.text : example.source;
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
              onChange={(event) => setShowCore(event.target.checked)}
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
      <pre className={styles.code} ref={codeRef} data-highlight-kind={highlight?.kind}>
        <code>
          {highlightedLines(text, range).map((line, index) => (
            <span className={styles.codeLine} key={index} data-highlighted={line.marked.length > 0}>
              <span className={styles.lineNumber} aria-hidden="true">
                {index + 1}
              </span>
              <span>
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
