import styles from "./Guide.module.css";

/**
 * A choice in the machine and in the analysis. The machine's alternatives
 * never meet again; the analysis runs each once and joins what they know.
 */
export function ForkJoin() {
  return (
    <svg
      className={styles.forkJoin}
      viewBox="0 0 680 232"
      role="img"
      aria-label="Left: the machine forks a branch into one store per alternative, and each runs the rest of the program separately. Right: the analysis runs both alternatives from copies of one store, then joins the two stores and runs the rest once."
    >
      <defs>
        <marker
          id="fj-arrow"
          viewBox="0 0 8 8"
          refX="7"
          refY="4"
          markerWidth="6"
          markerHeight="6"
          orient="auto"
        >
          <path d="M0 0.5 L7 4 L0 7.5 z" fill="context-stroke" />
        </marker>
      </defs>

      <text x="150" y="16" className={styles.svgTitle} textAnchor="middle">
        the machine
      </text>
      <g className={styles.svgBox}>
        <rect x="90" y="28" width="120" height="30" rx="2" />
        <text x="150" y="47" textAnchor="middle">
          x := (1 | 2 | 3)
        </text>
      </g>
      {[40, 150, 260].map((x, index) => (
        <g key={x}>
          <path className={styles.svgEdge} d={`M150 58 L${x} 90`} markerEnd="url(#fj-arrow)" />
          <g className={styles.svgBox}>
            <rect x={x - 40} y="92" width="80" height="30" rx="2" />
            <text x={x} y="111" textAnchor="middle">
              x = {index + 1}
            </text>
          </g>
          <path className={styles.svgEdge} d={`M${x} 122 L${x} 150`} markerEnd="url(#fj-arrow)" />
          <g className={styles.svgBox} data-tone={index === 0 ? "dead" : "good"}>
            <rect x={x - 40} y="152" width="80" height="30" rx="2" />
            <text x={x} y="171" textAnchor="middle">
              {index === 0 ? "x > 1 fails" : `gives ${(index + 1) * 10}`}
            </text>
          </g>
        </g>
      ))}
      <text x="150" y="206" className={styles.svgNote} textAnchor="middle">
        one store per alternative, for good
      </text>
      <text x="150" y="222" className={styles.svgNote} textAnchor="middle">
        cost grows with the answers
      </text>

      <path className={styles.svgRule} d="M340 8 L340 224" />

      <text x="520" y="16" className={styles.svgTitle} textAnchor="middle">
        the analysis
      </text>
      <g className={styles.svgBox}>
        <rect x="460" y="28" width="120" height="30" rx="2" />
        <text x="520" y="47" textAnchor="middle">
          x := (a | b)
        </text>
      </g>
      {[440, 600].map((x, index) => (
        <g key={x}>
          <path className={styles.svgEdge} d={`M520 58 L${x} 84`} markerEnd="url(#fj-arrow)" />
          <g className={styles.svgBox}>
            <rect x={x - 62} y="86" width="124" height="30" rx="2" />
            <text x={x} y="105" textAnchor="middle">
              {index === 0 ? "copy: analyze a" : "copy: analyze b"}
            </text>
          </g>
          <path className={styles.svgEdge} d={`M${x} 116 L520 142`} markerEnd="url(#fj-arrow)" />
        </g>
      ))}
      <g className={styles.svgBox} data-tone="join">
        <rect x="408" y="144" width="224" height="38" rx="2" />
        <text x="520" y="159" textAnchor="middle">
          join: shape a ∪ b · count a + b
        </text>
        <text x="520" y="174" textAnchor="middle">
          cells unsure · facts in common
        </text>
      </g>
      <text x="520" y="206" className={styles.svgNote} textAnchor="middle">
        one store again; the rest runs once
      </text>
      <text x="520" y="222" className={styles.svgNote} textAnchor="middle">
        cost grows with the program
      </text>
    </svg>
  );
}

const anatomy = [
  {
    code: "verify(u) {",
    note: "u is a skolem: an unknown constant. It's ground, and nothing can bind it.",
    tone: "plain",
  },
  {
    code: "  u ⇝ (n: nat);",
    note: "The domain match. It's outside the check: where it fails, this simply wasn't a call of f. What it learns (n ≥ 0) is assumed in the body.",
    tone: "domain",
  },
  {
    code: "  check<succeeds> {",
    note: "The declared effect. Everything inside must give exactly one result, in every world.",
    tone: "check",
  },
  {
    code: "    body ⇝ :nat",
    note: "The body, then the range match. Checked here, and assumed by a caller that takes the call by its declaration.",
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
