import type { ReactNode } from "react";
import { Code } from "./Code.tsx";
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
  /** What the part is for, in the rail and under its title. */
  readonly lede: ReactNode;
  readonly sections: readonly Section[];
}

/** A note in the margin: a pointer to the theory, a caveat, or a departure from Verse. */
export function Aside({
  label,
  children,
}: {
  readonly label?: string;
  readonly children: ReactNode;
}) {
  return (
    <aside className={styles.aside} data-label={label}>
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

/** Code that is read, not run: core forms, rules, the authors' notation. */
export function Listing({ code, label }: { readonly code: string; readonly label?: string }) {
  return (
    <div className={styles.listing}>
      {label !== undefined && <span className={styles.paneLabel}>{label}</span>}
      <pre>
        <code>
          <Code text={code} />
        </code>
      </pre>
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
