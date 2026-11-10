import { useEffect, useMemo, useState } from "react";
import { Machine } from "../machine.ts";
import type { BranchSnapshot, MachineSnapshot, StepEvent } from "../machine.ts";
import { parse } from "../parser.ts";
import type { SourceRange } from "../source.ts";
import { innermostEvent, isKeyEvent } from "../ui/eventSignificance.ts";
import { AmbiguousNamesContext, ambiguousNames } from "../ui/variableNames.ts";
import { Code } from "./Code.tsx";
import { filmPrograms } from "./MachineFilm.programs.ts";
import { Runtime } from "./Runtime.tsx";
import { Prose } from "./Term.tsx";
import styles from "./Guide.module.css";

/** One frame: the machine's state after a key event, and that event. */
interface Frame {
  readonly step: number;
  readonly where: string;
  readonly message: string;
  readonly kind: StepEvent["kind"] | "start";
  readonly source: SourceRange | null;
  readonly snapshot: MachineSnapshot;
}

/** Programs here end within a few hundred transitions; the cap only guards the page. */
const FILM_STEPS = 600;
const PLAY_MS = 900;
const NO_NAMES: ReadonlySet<string> = new Set();

/**
 * Run the real machine and keep its state after each key event, the ones the
 * debugger's Step stops at. Execution is deterministic, so the frames are the
 * run, not a reenactment.
 */
/** A recorded run: its frames, and the names that need their number to be told apart. */
interface Film {
  readonly frames: readonly Frame[];
  readonly ambiguous: ReadonlySet<string>;
}

function record(source: string): Film {
  const machine = new Machine(parse(source));
  const frames: Frame[] = [
    {
      step: 0,
      where: "root",
      message: "We start with the whole program as one pending task.",
      kind: "start",
      source: null,
      snapshot: machine.snapshot(),
    },
  ];
  const trace: StepEvent[] = [];
  for (let count = 0; count < FILM_STEPS; count++) {
    const event = machine.step();
    if (event === null) break;
    trace.push(event);
    if (!isKeyEvent(event)) continue;
    const inner = innermostEvent(event);
    frames.push({
      step: event.step,
      where: event.searchEvent ? `${event.branchId} › ${inner.branchId}` : event.branchId,
      message: inner.message,
      kind: inner.kind,
      source: inner.source,
      snapshot: machine.snapshot(),
    });
  }
  // One set for the whole film, so a variable is not renamed between frames.
  const ambiguous = new Set(ambiguousNames(null, trace));
  for (const frame of frames) {
    for (const name of ambiguousNames(frame.snapshot, [])) ambiguous.add(name);
  }
  return { frames, ambiguous };
}

/** Names the desugaring made, which would only distract here. */
function internal(name: string): boolean {
  return name.includes("$") || name.includes("'");
}

function BranchColumn({ branch }: { readonly branch: BranchSnapshot }) {
  const bindings = branch.bindings.filter((binding) => !internal(binding.name));
  const work = branch.work.filter((task) => !task.internal);
  return (
    <div className={styles.filmBranch} data-status={branch.status}>
      <div className={styles.filmBranchHead}>
        <code>{branch.id}</code>
        <span data-status={branch.status}>{branch.status}</span>
      </div>
      {bindings.length > 0 && (
        <dl className={styles.filmBindings}>
          {bindings.map((binding) => (
            <div key={binding.id} data-bound={binding.binding !== null}>
              <dt>
                {binding.frame === null ? binding.name : `${binding.name} · ${binding.frame}`}
              </dt>
              <dd>{binding.binding === null ? "?" : <Runtime text={binding.binding} />}</dd>
            </div>
          ))}
        </dl>
      )}
      {branch.references.length > 0 && (
        <dl className={styles.filmBindings} data-kind="heap">
          {branch.references.map((reference) => (
            <div key={reference.name} data-bound="true">
              <dt>{reference.name}</dt>
              <dd>
                <Runtime text={reference.value} />
              </dd>
            </div>
          ))}
        </dl>
      )}
      {branch.status === "running" || branch.status === "stuck" ? (
        <ol className={styles.filmWork}>
          {work.map((task) => (
            <li key={task.id} data-waiting={task.waiting !== null}>
              <code>
                <Runtime text={task.description} />
              </code>
              {task.waiting !== null && (
                <span>
                  <Runtime text={task.waiting.message} />
                </span>
              )}
            </li>
          ))}
        </ol>
      ) : (
        <p className={styles.filmEnd}>
          {branch.status === "succeeded" ? (
            <>
              gives{" "}
              <code>
                <Runtime text={branch.output} />
              </code>
            </>
          ) : (
            <Runtime text={branch.diagnostic ?? branch.status} />
          )}
        </p>
      )}
      {(branch.searches ?? []).map((search) => (
        <div key={search.taskId} className={styles.filmSearch}>
          <span className={styles.filmSearchLabel}>
            {search.kind}
            {search.decidedAt !== null && " · decided"}
          </span>
          <div className={styles.filmBranches}>
            {search.snapshot.branches.map((inner) => (
              <BranchColumn key={inner.id} branch={inner} />
            ))}
          </div>
        </div>
      ))}
    </div>
  );
}

/**
 * The machine, played frame by frame on a small program: every branch with
 * its bindings and its pending tasks, as they are after each key event.
 */
export function MachineFilm({ only }: { readonly only?: readonly number[] }) {
  const programs = only ? only.flatMap((index) => filmPrograms[index] ?? []) : filmPrograms;
  const [selected, setSelected] = useState(0);
  const program = programs[selected] ?? programs[0];
  const film = useMemo(() => (program ? record(program.source) : null), [program]);
  const frames = film?.frames ?? [];
  const [index, setIndex] = useState(0);
  const [playing, setPlaying] = useState(false);
  const last = frames.length - 1;
  const frame = frames[Math.min(index, last)];

  useEffect(() => {
    if (!playing) return;
    if (index >= last) {
      setPlaying(false);
      return;
    }
    const timer = window.setTimeout(() => setIndex((old) => Math.min(old + 1, last)), PLAY_MS);
    return () => window.clearTimeout(timer);
  }, [playing, index, last]);

  if (program === undefined || frame === undefined) return null;
  const choose = (next: number) => {
    setSelected(next);
    setIndex(0);
    setPlaying(false);
  };
  const go = (next: number) => {
    setPlaying(false);
    setIndex(Math.max(0, Math.min(last, next)));
  };
  return (
    <AmbiguousNamesContext value={film?.ambiguous ?? NO_NAMES}>
      <div className={styles.film}>
        {programs.length > 1 && (
          <div className={styles.tabs} role="tablist" aria-label="Program">
            {programs.map((item, position) => (
              <button
                key={item.title}
                type="button"
                role="tab"
                aria-selected={position === selected}
                onClick={() => choose(position)}
              >
                {item.title}
              </button>
            ))}
          </div>
        )}
        <div className={styles.filmStage}>
          <div className={styles.filmSource}>
            <pre>
              <code>
                <Code
                  text={program.source}
                  marks={frame.source === null ? [] : [{ ...frame.source, kind: "step" }]}
                />
              </code>
            </pre>
            <p className={styles.filmWatch}>
              <Prose text={program.watch} />
            </p>
          </div>
          <div className={styles.filmBranches} aria-live="off">
            {frame.snapshot.branches.map((branch) => (
              <BranchColumn key={branch.id} branch={branch} />
            ))}
          </div>
        </div>
        <div className={styles.filmEvent} aria-live="polite" data-kind={frame.kind}>
          <span className={styles.filmStep}>
            {index} / {last}
          </span>
          <code>{frame.where}</code>
          <span>
            <Runtime text={frame.message} />
          </span>
        </div>
        <div className={styles.filmControls}>
          <button type="button" onClick={() => go(0)} disabled={index === 0}>
            restart
          </button>
          <button type="button" onClick={() => go(index - 1)} disabled={index === 0}>
            ← back
          </button>
          <button type="button" onClick={() => go(index + 1)} disabled={index >= last}>
            step →
          </button>
          <button
            type="button"
            onClick={() => {
              if (index >= last) setIndex(0);
              setPlaying(!playing);
            }}
          >
            {playing ? "pause" : "play"}
          </button>
          <input
            type="range"
            aria-label="Frame"
            min={0}
            max={last}
            value={Math.min(index, last)}
            onChange={(event) => go(Number(event.target.value))}
          />
        </div>
      </div>
    </AmbiguousNamesContext>
  );
}
