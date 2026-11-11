import { useDeferredValue, useMemo, useState } from "react";
import type { MouseEvent } from "react";
import { corePrinted, printCore } from "../coreView.ts";
import type { CoreView, PrintedNode } from "../coreView.ts";
import { infer } from "../infer.ts";
import type { Inference } from "../infer.ts";
import { parse } from "../parser.ts";
import { countText } from "../shape.ts";
import type { Count } from "../shape.ts";
import { Code } from "./Code.tsx";
import type { Mark } from "./Code.tsx";
import { Editor } from "./Runnable.tsx";
import { Prose } from "./Term.tsx";
import { xray } from "./XRay.programs.ts";
import type { XRayId } from "./XRay.programs.ts";
import styles from "./Guide.module.css";

interface Analyzed {
  readonly core: CoreView;
  readonly inference: Inference;
}

function analyze(source: string): Analyzed | { readonly error: string } {
  try {
    const program = parse(source);
    return { core: printCore(program), inference: infer(program) };
  } catch (error) {
    return { error: error instanceof Error ? error.message : "The program could not be analyzed." };
  }
}

function squeeze(text: string): string {
  return text.replace(/\s+/g, " ");
}

function nodeText(core: CoreView, node: PrintedNode): string {
  return squeeze(core.text.slice(node.core.start, node.core.end));
}

/** The ruler's marks: every count past 3, finite or not, is drawn at the last one. */
const RULER = ["0", "1", "2", "3", "4+"];

/**
 * A count drawn on a number line of results, 0 to many. Verse's three named
 * effects are the three shortest ranges at its left end.
 */
export function CountRuler({ count }: { readonly count: Count | null }) {
  if (count === null) {
    return <span className={styles.rulerNone}>no result: no run of it finishes</span>;
  }
  const position = (value: number) => Math.min(value, RULER.length - 1);
  const from = position(count.min);
  const to = position(count.max);
  return (
    <span className={styles.ruler}>
      <span className={styles.rulerLine} aria-hidden="true">
        {RULER.map((label, index) => (
          <span key={label} data-in={index >= from && index <= to}>
            {label}
          </span>
        ))}
        <i
          style={{
            left: `${(from / RULER.length) * 100}%`,
            width: `${((to - from + 1) / RULER.length) * 100}%`,
          }}
        />
      </span>
      <strong>{countText(count)}</strong>
    </span>
  );
}

/**
 * What inference says of each node of a program's core: the shape of its
 * values, how many results it can give, and the facts known once it succeeds.
 * Hover a node to read it, click to keep it. The source can be edited.
 */
export function XRay({ ids }: { readonly ids: readonly XRayId[] }) {
  const [selected, setSelected] = useState(0);
  const program = xray[ids[selected] ?? ids[0] ?? "meet"];
  const [edits, setEdits] = useState<Record<number, string>>({});
  const source = edits[selected] ?? program.source;
  const deferred = useDeferredValue(source);
  const analyzed = useMemo(() => analyze(deferred), [deferred]);
  // The node kept by a click, and the one under the pointer, as core ranges.
  const [pinned, setPinned] = useState<string | null>(null);
  const [hovered, setHovered] = useState<string | null>(null);

  const ok = "core" in analyzed ? analyzed : null;
  const find = (key: string | null): PrintedNode | null => {
    if (ok === null || key === null) return null;
    const [start, end] = key.split(":").map(Number);
    if (start === undefined || end === undefined) return null;
    return corePrinted(ok.core, { start, end });
  };
  const focus =
    ok === null
      ? null
      : (ok.core.printed.find((node) => nodeText(ok.core, node) === program.focus) ?? null);
  const shown = find(hovered) ?? find(pinned) ?? (source === program.source ? focus : null);
  const info = shown === null || ok === null ? undefined : ok.inference.info(shown.expression);

  const keyOf = (node: PrintedNode) => `${node.core.start}:${node.core.end}`;
  const nodeAt = (event: MouseEvent<HTMLElement>): PrintedNode | null => {
    if (ok === null || !(event.target instanceof Element)) return null;
    const piece = event.target.closest<HTMLElement>("[data-offset]");
    if (piece === null) return null;
    const offset = Number(piece.dataset.offset);
    return corePrinted(ok.core, { start: offset, end: offset });
  };

  const marks: Mark[] = [];
  if (ok !== null) {
    // Every node boundary cuts the text, so the pointer finds the innermost node.
    for (const node of ok.core.printed) marks.push({ ...node.core, kind: "" });
    if (shown !== null) marks.push({ ...shown.core, kind: "node" });
  }
  const culprits: Mark[] =
    ok === null
      ? []
      : ok.inference.diagnostics.flatMap((diagnostic) =>
          (diagnostic.culprits.length > 0 ? diagnostic.culprits : [diagnostic.node]).flatMap(
            (node) => (node.source === undefined ? [] : [{ ...node.source, kind: "culprit" }]),
          ),
        );

  const choose = (next: number) => {
    setSelected(next);
    setPinned(null);
    setHovered(null);
  };

  return (
    <div className={styles.xray}>
      {ids.length > 1 && (
        <div className={styles.tabs} role="tablist" aria-label="Program">
          {ids.map((id, position) => (
            <button
              key={id}
              type="button"
              role="tab"
              aria-selected={position === selected}
              onClick={() => choose(position)}
            >
              {xray[id].title}
            </button>
          ))}
        </div>
      )}
      <div className={styles.xrayPanes}>
        <div className={styles.xrayPane}>
          <span className={styles.paneLabel}>source, editable</span>
          <Editor
            source={source}
            onChange={(next) => {
              setEdits((old) => ({ ...old, [selected]: next }));
              setPinned(null);
              setHovered(null);
            }}
            marks={culprits}
            label="Program to analyze, editable"
          />
        </div>
        <div className={styles.xrayPane}>
          <span className={styles.paneLabel}>core, as the machine and the analysis see it</span>
          {ok === null ? (
            <p className={styles.bad}>{"error" in analyzed ? analyzed.error : ""}</p>
          ) : (
            <pre
              className={styles.xrayCore}
              onMouseMove={(event) => {
                const node = nodeAt(event);
                const key = node === null ? null : keyOf(node);
                if (key !== hovered) setHovered(key);
              }}
              onMouseLeave={() => setHovered(null)}
              onClick={(event) => {
                const node = nodeAt(event);
                setPinned(node === null ? null : keyOf(node));
              }}
            >
              <code>
                <Code text={ok.core.text} marks={marks} offsets />
              </code>
            </pre>
          )}
        </div>
      </div>
      <div className={styles.xrayInfo} aria-live="polite">
        {ok === null ? null : shown === null ? (
          <span className={styles.quiet}>Hover a core node; click to keep it.</span>
        ) : info === undefined ? (
          <>
            <code className={styles.xrayNode}>{nodeText(ok.core, shown).slice(0, 48)}</code>
            <span className={styles.quiet}>not reached by the analysis</span>
          </>
        ) : (
          <>
            <code className={styles.xrayNode}>{nodeText(ok.core, shown).slice(0, 48)}</code>
            <dl>
              <div>
                <dt>shape</dt>
                <dd>
                  <code>{ok.inference.shapeText(info.shape)}</code>
                </dd>
              </div>
              <div>
                <dt>results</dt>
                <dd>
                  <CountRuler count={info.count} />
                </dd>
              </div>
              {info.binder !== null && (
                <div>
                  <dt>binds</dt>
                  <dd>
                    <code>
                      {info.binder.name}: {ok.inference.shapeText(info.binder.shape)}
                    </code>
                  </dd>
                </div>
              )}
              {info.facts.length > 0 && (
                <div>
                  <dt>facts after</dt>
                  <dd>
                    <code>{info.facts.join(", ")}</code>
                  </dd>
                </div>
              )}
              {info.notes.length > 0 && (
                <div>
                  <dt>note</dt>
                  <dd className={styles.warn}>{info.notes.join("; ")}</dd>
                </div>
              )}
            </dl>
          </>
        )}
      </div>
      {ok !== null && !ok.inference.complete && (
        <ul className={styles.xrayDiagnostics}>
          <li>
            <span>analysis</span> stopped early: some functions are unchecked
          </li>
        </ul>
      )}
      {ok !== null && ok.inference.diagnostics.length > 0 && (
        <ul className={styles.xrayDiagnostics}>
          {ok.inference.diagnostics.map((diagnostic, index) => (
            <li key={index}>
              <span>analysis</span> {diagnostic.message}
            </li>
          ))}
        </ul>
      )}
      <p className={styles.filmWatch}>
        <Prose text={program.watch} />
      </p>
    </div>
  );
}
