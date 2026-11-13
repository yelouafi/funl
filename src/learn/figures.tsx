import styles from "./Guide.module.css";

const anatomy = [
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
    code: "    body ⇝ :nat",
    note: "The body, then the range match. The range is checked here, and the callers may then rely on it.",
    tone: "body",
  },
  { code: "  }", note: "", tone: "check" },
  { code: "}", note: "", tone: "plain" },
] as const;

/** The check verify makes for `f := (n: nat)<succeeds>: nat => body`, line by line. */
export function VerifyAnatomy() {
  return (
    <div className={styles.anatomy}>
      <div className={styles.anatomyFor}>
        <span className={styles.paneLabel}>for the definition</span>
        <code>f := (n: nat)&lt;succeeds&gt;: nat =&gt; body</code>
      </div>
      <ol>
        {anatomy.map((line, index) => (
          <li key={index} data-tone={line.tone}>
            <code>{line.code}</code>
            <span>{line.note}</span>
          </li>
        ))}
      </ol>
    </div>
  );
}
