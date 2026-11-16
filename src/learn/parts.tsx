import type { ReactNode } from "react";
import { Code } from "./Code.tsx";
import type { Mark } from "./Code.tsx";
import styles from "./Guide.module.css";

export interface Section {
  readonly id: string;
  readonly title: string;
  readonly body: ReactNode;
}

export interface Part {
  readonly id: string;
  readonly kicker: string;
  readonly title: string;
  /** What the part is for, under its title. The introduction has none. */
  readonly lede?: ReactNode;
  readonly sections: readonly Section[];
  /**
   * Whether its examples list the functions verify couldn't conclude about.
   * What "inconclusive" means takes Part III to explain, so earlier parts show
   * findings only.
   */
  readonly showsInconclusive?: boolean;
}

/** A note in the margin: a pointer to the theory, a caveat, or a departure from Verse. */
export function Aside({
  label,
  inColumn = false,
  children,
}: {
  readonly label?: string;
  /** In the text column, where it is read before what follows, rather than in the margin. */
  readonly inColumn?: boolean;
  readonly children: ReactNode;
}) {
  return (
    <aside className={styles.aside} data-label={label} data-place={inColumn ? "column" : undefined}>
      {label !== undefined && <span className={styles.asideLabel}>{label}</span>}
      {children}
    </aside>
  );
}

/** A figure wider than the text column, numbered by its caption. */
export function Fig({
  caption,
  children,
}: {
  readonly caption: ReactNode;
  readonly children: ReactNode;
}) {
  return (
    <figure className={styles.fig}>
      {children}
      <figcaption className={styles.figCaption}>{caption}</figcaption>
    </figure>
  );
}

/**
 * The grammar's own punctuation: `::=`, and a `|` that opens a line. A `|`
 * anywhere else in a rule is the language's choice operator.
 */
function metaMarks(code: string): readonly Mark[] {
  return [...code.matchAll(/::=|^[ \t]*(\|)/gm)].map((match) => {
    const end = match.index + match[0].length;
    const start = match[1] === undefined ? match.index : end - 1;
    return { start, end, kind: "meta" };
  });
}

/**
 * Code that is read, not run: core forms, rules, Verse's notation. A
 * grammar writes one form per line, so that its bars can be set apart from
 * the choice operator.
 */
export function Listing({
  code,
  label,
  grammar = false,
}: {
  readonly code: string;
  readonly label?: string;
  readonly grammar?: boolean;
}) {
  return (
    <div className={styles.listing}>
      {label !== undefined && <span className={styles.paneLabel}>{label}</span>}
      <pre>
        <code>
          <Code text={code} marks={grammar ? metaMarks(code) : []} />
        </code>
      </pre>
      {grammar && (
        <p className={styles.grammarKey}>
          <span data-mark="meta">|</span> separates two forms, <span data-token="choice">|</span> is
          the choice operator
        </p>
      )}
    </div>
  );
}

/** Two listings side by side, as a surface form and what it means. */
export function Pair({
  left,
  right,
}: {
  readonly left: { readonly label: string; readonly code: string };
  readonly right: { readonly label: string; readonly code: string };
}) {
  return (
    <div className={styles.pair}>
      <Listing {...left} />
      <Listing {...right} />
    </div>
  );
}

/** A small table of rules or comparisons; cells are prose or code. */
export function Table({
  head,
  rows,
}: {
  readonly head: readonly string[];
  readonly rows: readonly (readonly ReactNode[])[];
}) {
  return (
    <div className={styles.tableScroll}>
      <table className={styles.table}>
        <thead>
          <tr>
            {head.map((cell) => (
              <th key={cell} scope="col">
                {cell}
              </th>
            ))}
          </tr>
        </thead>
        <tbody>
          {rows.map((row, index) => (
            <tr key={index}>
              {row.map((cell, position) => (
                <td key={position}>{cell}</td>
              ))}
            </tr>
          ))}
        </tbody>
      </table>
    </div>
  );
}
