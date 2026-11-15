import styles from "./Guide.module.css";

interface AnatomyLine {
  readonly code: string;
  readonly note: string;
  readonly tone: "plain" | "domain" | "check" | "body";
}

/** The check verify makes for `f := (n: nat)<succeeds>: nat => body`, line by line. */
const definition: readonly AnatomyLine[] = [
  {
    code: "verify(u) {",
    note: "u is a skolem: a constant we know nothing about. It's ground, and nothing can bind it.",
    tone: "plain",
  },
  {
    code: "  u ⇝ (n: nat);",
    note: "The domain match. It's outside the check: where it fails, this simply wasn't a call of f. What it learns (n ≥ 0) is assumed in the body.",
    tone: "domain",
  },
  {
    code: "  check<succeeds> {",
    note: "The effect (with none written, it would be this one too). Everything inside must give exactly one result, whatever u is.",
    tone: "check",
  },
  {
    code: "    q := body; nat(q)",
    note: "The body, then its range. nat(q) must give exactly one result, so a result the range rejects breaks the claim, whatever the effect. The callers may then rely on it.",
    tone: "body",
  },
  { code: "  }", note: "", tone: "check" },
  { code: "}", note: "", tone: "plain" },
];

/** The same lines, read by a caller that takes `f[a]` by its declaration. */
const call: readonly AnatomyLine[] = [
  {
    code: "a ⇝ (n: nat);",
    note: "The domain match runs for real, on the argument a. So a call outside the domain is still found.",
    tone: "domain",
  },
  {
    code: "check<succeeds> {",
    note: "Not run. The call gives what the effect says: one result here, a failure for <fails>, and for <decides> the world splits on whether it returns.",
    tone: "check",
  },
  {
    code: "  q := body; nat(q)",
    note: "The body is skipped. The result of the call is a fresh skolem, and the range runs on it.",
    tone: "body",
  },
  { code: "}", note: "", tone: "check" },
];

const sides = {
  definition: {
    label: "for the definition",
    term: "f := (n: nat)<succeeds>: nat => body",
    lines: definition,
  },
  call: {
    label: "for a call taken by its declaration",
    term: "f[a], with f := (n: nat)<succeeds>: nat => body",
    lines: call,
  },
} as const;

/**
 * The term verify builds for a function definition, line by line: as the
 * definition's own verification runs it, or as a call taken by the
 * declaration uses it.
 */
export function VerifyAnatomy({ side = "definition" }: { readonly side?: keyof typeof sides }) {
  const { label, term, lines } = sides[side];
  return (
    <div className={styles.anatomy}>
      <div className={styles.anatomyFor}>
        <span className={styles.paneLabel}>{label}</span>
        <code>{term}</code>
      </div>
      <ol>
        {lines.map((line, index) => (
          <li key={index} data-tone={line.tone}>
            <code>{line.code}</code>
            <span>{line.note}</span>
          </li>
        ))}
      </ol>
    </div>
  );
}
