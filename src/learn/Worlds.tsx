import { useDeferredValue, useMemo, useRef, useState } from "react";
import { parse } from "../parser.ts";
import {
  VERDICT_LIMITS,
  VERDICT_RUN_STEPS,
  conditionText,
  verdicts,
  whenText,
} from "../verdicts.ts";
import type { FunctionVerdict } from "../verdicts.ts";
import { heldEnding, verify } from "../verify.ts";
import type { WorldOutcome } from "../verify.worlds.ts";
import { fitToWidth } from "./fit.ts";
import { Editor, useColumns } from "./Runnable.tsx";
import { Prose } from "./Term.tsx";
import { worlds } from "./Worlds.programs.ts";
import type { WorldsId } from "./Worlds.programs.ts";
import styles from "./Guide.module.css";

/** One function: the verdict the product shows, and the worlds of its verification. */
interface Verified {
  readonly verdict: FunctionVerdict;
  readonly worlds: readonly WorldOutcome[];
}

function verified(source: string): readonly Verified[] | { readonly error: string } {
  try {
    const program = parse(source);
    // The same budgets as the verdict rows, so the worlds are the ones behind them.
    const report = verify(program, { limits: VERDICT_LIMITS, steps: VERDICT_RUN_STEPS });
    const shown = verdicts(program, { source });
    return shown.functions.map((verdict, index) => ({
      verdict,
      worlds: report.functions[index]?.worlds ?? [],
    }));
  } catch (error) {
    return { error: error instanceof Error ? error.message : "The program could not be verified." };
  }
}

/**
 * The worlds of one verification as the tree of their splits: a world's
 * path condition is read from the root down to it. Worlds that assume the
 * same (the alternatives of a choice in the parameter's match) share a node.
 */
interface Split {
  readonly assumption: string;
  readonly children: Split[];
  readonly ends: WorldOutcome[];
}

function splitTree(outcomes: readonly WorldOutcome[]): Split {
  const root: Split = { assumption: "", children: [], ends: [] };
  for (const outcome of outcomes) {
    let node = root;
    for (const assumption of outcome.assumptions) {
      let next = node.children.find((child) => child.assumption === assumption);
      if (next === undefined) {
        next = { assumption, children: [], ends: [] };
        node.children.push(next);
      }
      node = next;
    }
    node.ends.push(outcome);
  }
  return root;
}

interface Fate {
  readonly text: string;
  readonly tone: "good" | "warn" | "dead" | "plain";
}

/** A world whose check ended, with no result or a broken check, while a match never finishes. */
const UNREAD: Fate = { text: "not read: the parameter's match never finishes", tone: "warn" };

/** How a world ended, read against the function's effect. */
function fate(world: WorldOutcome): Fate {
  switch (world.status) {
    case "running":
      return { text: "still open: a budget ran out", tone: "warn" };
    case "succeeded":
      return { text: "returns", tone: "good" };
    case "failed":
      // A world that stopped in the parameter's matches never reached the check.
      if (heldEnding(world) === "inconclusive") return UNREAD;
      return world.check === null
        ? { text: "not a call: the parameter rejects it", tone: "plain" }
        : { text: "fails, which the effect allows", tone: "good" };
    case "error":
      return { text: "violates the effect", tone: "warn" };
    case "stuck":
      if (world.matched) return { text: "stuck", tone: "warn" };
      // The type is run where the call is: stuck there is stuck, unless the
      // check ended meanwhile with nothing to wait on it (heldEnding).
      return heldEnding(world) === "inconclusive"
        ? UNREAD
        : { text: "stuck in the parameter's match", tone: "warn" };
    case "pruned": {
      const reason = (world.diagnostic ?? "").replace(/^Discharged: /, "").replace(/\.$/, "");
      if (world.dropped === "discharged") return { text: `discharged: ${reason}`, tone: "dead" };
      if (world.dropped === "abandoned") return { text: `abandoned: ${reason}`, tone: "warn" };
      return { text: "pruned", tone: "dead" };
    }
  }
}

function End({ world, label }: { readonly world: WorldOutcome; readonly label: string | null }) {
  const end = fate(world);
  return (
    <li data-tone={end.tone}>
      <span className={styles.copy}>
        {label !== null && <code>{label}</code>}
        <em>{end.text}</em>
        {world.witness !== null && end.tone !== "dead" && (
          <em className={styles.quiet}>
            e.g. on <code>{world.witness}</code>
          </em>
        )}
      </span>
    </li>
  );
}

function SplitNode({ split }: { readonly split: Split }) {
  const only = split.children.length === 0 && split.ends.length === 1 ? split.ends[0] : undefined;
  if (only !== undefined) return <End world={only} label={conditionText(split.assumption)} />;
  return (
    <li>
      <span className={styles.copy}>
        <code>{conditionText(split.assumption)}</code>
      </span>
      <ul>
        {split.ends.map((world, index) => (
          <End key={world.id} world={world} label={`alternative ${index + 1}`} />
        ))}
        {split.children.map((child) => (
          <SplitNode key={child.assumption} split={child} />
        ))}
      </ul>
    </li>
  );
}

function FunctionWorlds({ found }: { readonly found: Verified }) {
  const { verdict } = found;
  const tree = splitTree(found.worlds);
  return (
    <section className={styles.worldsFunction}>
      <h4>
        <code>{verdict.name}</code>
        <span data-verdict={verdict.verdict}>{verdict.verdict}</span>
        {verdict.relative !== null && <em>{verdict.relative}</em>}
        {verdict.reliedOn.some((relied) => relied.self) && <em>relies on itself</em>}
      </h4>
      {found.worlds.length === 0 ? (
        <p className={styles.quiet}>The run created no closure of this function: no worlds.</p>
      ) : (
        <ul className={styles.copies}>
          <li>
            <span className={styles.copy}>
              <em>the skolem argument</em>
            </span>
            <ul>
              {tree.ends.map((world, index) => (
                <End key={world.id} world={world} label={`alternative ${index + 1}`} />
              ))}
              {tree.children.map((child) => (
                <SplitNode key={child.assumption} split={child} />
              ))}
            </ul>
          </li>
        </ul>
      )}
      {(verdict.findings.length > 0 ||
        verdict.inconclusive.length > 0 ||
        verdict.notes.length > 0) && (
        <ul className={styles.worldsFindings}>
          {verdict.findings.map((finding, index) => (
            <li key={index}>
              {finding.message}
              {finding.when.length > 0 && ` ${whenText(finding.when)}`}
              {finding.witness !== null && (
                <>
                  , e.g. <code>{finding.witness}</code>
                </>
              )}
            </li>
          ))}
          {verdict.inconclusive.map((reason) => (
            <li key={reason}>inconclusive: {reason}</li>
          ))}
          {verdict.notes.map((note) => (
            <li key={note}>note: {note}</li>
          ))}
        </ul>
      )}
    </section>
  );
}

/**
 * A program's functions as verify sees them: for each one, the
 * worlds its run on an unknown argument split into, what each assumes, and
 * how it ended. Computed on the page by the real verifier; the source can
 * be edited.
 */
export function Worlds({ ids }: { readonly ids: readonly WorldsId[] }) {
  const [selected, setSelected] = useState(0);
  const program = worlds[ids[selected] ?? ids[0] ?? "split"];
  const [edits, setEdits] = useState<Record<number, string>>({});
  const frame = useRef<HTMLDivElement>(null);
  const columns = useColumns(frame);
  const fitted = columns === null ? program.source : fitToWidth(program.source, columns);
  const source = edits[selected] ?? fitted;
  const deferred = useDeferredValue(source);
  const found = useMemo(() => verified(deferred), [deferred]);
  return (
    <div className={styles.worlds}>
      {ids.length > 1 && (
        <div className={styles.tabs} role="tablist" aria-label="Program">
          {ids.map((id, position) => (
            <button
              key={id}
              type="button"
              role="tab"
              aria-selected={position === selected}
              onClick={() => setSelected(position)}
            >
              {worlds[id].title}
            </button>
          ))}
        </div>
      )}
      <div className={styles.worldsSource}>
        <span className={styles.paneLabel}>source, editable</span>
        <Editor
          source={source}
          onChange={(next) => setEdits((old) => ({ ...old, [selected]: next }))}
          marks={[]}
          label="Program to verify, editable"
          frame={frame}
        />
      </div>
      <div className={styles.worldsFound} aria-live="polite">
        {"error" in found ? (
          <p className={styles.bad}>{found.error}</p>
        ) : found.length === 0 ? (
          <p className={styles.quiet}>No function here, so verify has no job.</p>
        ) : (
          found.map((item) => <FunctionWorlds key={item.verdict.id} found={item} />)
        )}
      </div>
      <p className={styles.filmWatch}>
        <Prose text={program.watch} />
      </p>
    </div>
  );
}
