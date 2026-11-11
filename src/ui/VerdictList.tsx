import { Collapsible } from "@base-ui/react/collapsible";
import type { SourceRange } from "../source.ts";
import { UNREFUTED_TEXT, whenText } from "../verdicts.ts";
import type { FunctionVerdict, VerdictDiagnostic, Verdicts } from "../verdicts.ts";
import styles from "./App.module.css";

/** A finding without the part its row already says: "this function may fail". */
function problemText(message: string): string {
  return message.replace(/^declared (?:<\w+>)+, but /, "");
}

function Culprits({
  culprits,
  source,
  onPoint,
}: {
  readonly culprits: readonly SourceRange[];
  readonly source: string;
  readonly onPoint: (range: SourceRange) => void;
}) {
  if (culprits.length === 0) return null;
  return (
    <>
      <span className={styles.inferenceMuted}>at</span>
      {culprits.map((culprit) => (
        <button
          type="button"
          className={styles.verdictLink}
          key={`${culprit.start}:${culprit.end}`}
          onClick={() => onPoint(culprit)}
        >
          <code>{source.slice(culprit.start, culprit.end)}</code>
        </button>
      ))}
    </>
  );
}

function Finding({
  finding,
  source,
  onPoint,
}: {
  readonly finding: VerdictDiagnostic;
  readonly source: string;
  readonly onPoint: (range: SourceRange) => void;
}) {
  return (
    <li
      className={styles.verdictFinding}
      data-kind={finding.kind}
      data-unconfirmed={finding.unconfirmed || undefined}
      title={
        finding.unconfirmed
          ? "No argument was found that does this: the path may be one no argument takes. It is not ruled out either."
          : undefined
      }
    >
      <span>{problemText(finding.message)}</span>
      {finding.when.length > 0 && (
        <span className={styles.verdictWhen} title="The arguments on which it happens">
          {whenText(finding.when)}
        </span>
      )}
      {finding.witness !== null && (
        <span
          className={styles.inferenceMuted}
          title={
            finding.searched
              ? "Found by running the function on a grid of arguments: this call does it, on a path that need not be the one described."
              : undefined
          }
        >
          e.g. <code>{finding.witness}</code>
          {finding.searched ? " (by running)" : ""}
        </span>
      )}
      <Culprits culprits={finding.culprits} source={source} onPoint={onPoint} />
      {finding.via === "analysis" && !finding.fallback && (
        <span className={styles.inferenceMuted} title="Heap effects are checked by the analysis.">
          via analysis
        </span>
      )}
    </li>
  );
}

/**
 * A verdict as its tag words it. Where the machine mode has none, the row
 * does not borrow its words: the analysis finding nothing is "no finding",
 * not "proved", and neither verifier looking is "not checked".
 */
function tagText(verdict: FunctionVerdict["verdict"]): string {
  switch (verdict) {
    case "unknown":
      return "not checked";
    case "unrefuted":
      return "no finding";
    case "proved":
    case "violated":
    case "stuck":
      return verdict;
  }
}

/** What a row shows when opened: findings, what the verdict rests on, and why it is not the machine's. */
function hasDetails(verdict: FunctionVerdict): boolean {
  return (
    verdict.findings.length > 0 ||
    verdict.reliedOn.length > 0 ||
    verdict.unknown.length > 0 ||
    verdict.notes.length > 0
  );
}

function FunctionRow({
  verdict,
  source,
  stepping,
  onStep,
  onPoint,
}: {
  readonly verdict: FunctionVerdict;
  readonly source: string;
  /** Whether the debugger is stepping this function's verification. */
  readonly stepping: boolean;
  readonly onStep: (id: number | null) => void;
  readonly onPoint: (range: SourceRange) => void;
}) {
  const { range } = verdict;
  const details = hasDetails(verdict);
  const heading = (
    <>
      <span className={styles.verdictCaret} aria-hidden="true" data-empty={!details || undefined} />
      <code className={styles.verdictName}>{verdict.name}</code>
      <span className={styles.verdictTag} data-verdict={verdict.verdict}>
        {tagText(verdict.verdict)}
      </span>
    </>
  );
  return (
    <Collapsible.Root
      render={<li />}
      className={styles.verdictRow}
      data-stepping={stepping || undefined}
      // A broken effect is what the reader came for: its findings start open.
      defaultOpen={verdict.findings.length > 0}
    >
      <div className={styles.verdictHead}>
        {details ? (
          <Collapsible.Trigger className={styles.verdictTrigger}>{heading}</Collapsible.Trigger>
        ) : (
          <span className={styles.verdictTrigger}>{heading}</span>
        )}
        {verdict.verdict === "unrefuted" && (
          <span
            className={styles.verdictVia}
            title={`Verify by running has no verdict here${verdict.budget ? " (a budget ran out)" : ""}, and the analysis found nothing. That is not a proof: the analysis does not look for a stuck run. ${verdict.unknown.join(" ")}`}
          >
            {UNREFUTED_TEXT}
            {/* Why running has no verdict: what stands between this row and a proof. */}
            {verdict.budget
              ? " · budget"
              : verdict.unknown[0] === undefined
                ? ""
                : ` · ${verdict.unknown[0]}`}
          </span>
        )}
        {verdict.via === "analysis" && verdict.verdict === "violated" && (
          <span
            className={styles.verdictVia}
            title={`Verify by running has no verdict here${verdict.budget ? " (a budget ran out)" : ""}: this is the analysis's. ${verdict.unknown.join(" ")}`}
          >
            via analysis{verdict.budget ? " · budget" : ""}
          </span>
        )}
        {verdict.verdict === "unknown" && verdict.unknown[0] !== undefined && (
          <span className={styles.verdictVia} title={verdict.unknown.join(" ")}>
            {verdict.budget ? "budget" : verdict.unknown[0]}
          </span>
        )}
        {verdict.relative !== null && (
          <span
            className={styles.verdictRelative}
            title="The verdict holds only as far as that declaration does, and it does not hold."
          >
            {verdict.relative}
          </span>
        )}
        <span className={styles.verdictActions}>
          {range !== null && (
            <button type="button" className={styles.verdictLink} onClick={() => onPoint(range)}>
              line {source.slice(0, range.start).split("\n").length}
            </button>
          )}
          {/* A function the run makes no closure of has no verification to step. */}
          {!verdict.unmade && (
            <button
              type="button"
              className={styles.verdictStep}
              aria-pressed={stepping}
              aria-label={`${stepping ? "Stop stepping" : "Step"} the verification of ${verdict.name}`}
              title={
                stepping
                  ? "Back to running the program alone"
                  : "Step this function's verification: the machine runs it on an unknown argument, beside the program"
              }
              onClick={() => onStep(stepping ? null : verdict.id)}
            >
              {stepping ? "stop" : "step"}
            </button>
          )}
        </span>
      </div>
      {details && (
        <Collapsible.Panel className={styles.verdictPanel}>
          <ul>
            {verdict.findings.map((finding, index) => (
              <Finding key={index} finding={finding} source={source} onPoint={onPoint} />
            ))}
            {verdict.unknown.map((reason) => (
              <li key={reason} className={styles.inferenceMuted}>
                {verdict.via === "analysis" && !verdict.unmade ? "running has no verdict: " : ""}
                {reason}
              </li>
            ))}
            {verdict.reliedOn.length > 0 && (
              <li>
                <span className={styles.inferenceMuted}>relies on</span>
                {verdict.reliedOn.map((relied) => (
                  <span key={relied.name} className={styles.verdictRelied}>
                    <code>{relied.self ? "itself" : relied.name}</code>
                    <span className={styles.verdictTag} data-verdict={relied.verdict}>
                      {relied.self ? "by induction" : relied.verdict}
                    </span>
                  </span>
                ))}
              </li>
            )}
            {verdict.notes.map((note) => (
              <li key={note} className={styles.inferenceMuted}>
                {note}
              </li>
            ))}
          </ul>
        </Collapsible.Panel>
      )}
    </Collapsible.Root>
  );
}

/**
 * What verify finds, below the program: a row per function with a declared
 * effect, then whatever else the analysis lists (a check such as f(x) that
 * may error). Nothing is enforced; the program runs as written. A row's
 * step button runs that function's verification in the debugger.
 */
export function VerdictList({
  verdicts,
  source,
  verifying,
  onVerify,
  onPoint,
}: {
  readonly verdicts: Verdicts;
  readonly source: string;
  /** The function whose verification the debugger is stepping; null for a plain run. */
  readonly verifying: number | null;
  readonly onVerify: (id: number | null) => void;
  readonly onPoint: (range: SourceRange) => void;
}) {
  const notes = verdicts.diagnostics.filter((diagnostic) => diagnostic.kind === "note");
  if (verdicts.functions.length === 0 && notes.length === 0 && verdicts.complete) return null;
  const lineOf = (offset: number) => source.slice(0, offset).split("\n").length;
  return (
    <ul
      className={styles.verdicts}
      aria-label="Verify"
      title="Found by verify, not enforced: the program runs as written."
    >
      {verdicts.functions.map((verdict) => (
        <FunctionRow
          key={verdict.id}
          verdict={verdict}
          source={source}
          stepping={verifying === verdict.id}
          onStep={onVerify}
          onPoint={onPoint}
        />
      ))}
      {notes.map((note, index) => {
        const { range } = note;
        return (
          <li key={index} className={styles.verdictNote}>
            {range === null ? (
              <span>{note.message}</span>
            ) : (
              <button type="button" className={styles.verdictLink} onClick={() => onPoint(range)}>
                line {lineOf(range.start)}: {note.message}
              </button>
            )}
            <Culprits culprits={note.culprits} source={source} onPoint={onPoint} />
          </li>
        );
      })}
      {!verdicts.complete && (
        <li className={styles.inferenceMuted}>
          Verify stopped on a budget: some functions may be unchecked.
        </li>
      )}
    </ul>
  );
}
