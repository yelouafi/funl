import { useContext } from "react";
import type { ReactNode } from "react";
import styles from "./App.module.css";
import { AmbiguousNamesContext, isInternalName } from "./variableNames.ts";

/** Render the machine's printable values without looking up today's bindings:
 * a trace entry must continue to show what was known when that step happened. */
export function RuntimeText({ text }: { readonly text: string }) {
  const ambiguous = useContext(AmbiguousNamesContext);
  const parts: ReactNode[] = [];
  let offset = 0;
  // A skolem is printed between ⟨ and ⟩ (markedSkolemText); its name may be any text.
  // A bare name the lowering made ('1, 'u1, $1, or one cut short, '…) is shown
  // quietly, like an internal unknown's chip: it's real, but it's plumbing.
  // A character or string literal ('a', "ab") is a known value, taken whole
  // before a name inside it could be.
  const tokens =
    /\?([A-Za-z_$'][A-Za-z0-9_$']*)#(\d+)|((?<![\w'])'(?:\\.|[^'\\])'|"(?:[^"\\]|\\.)*")|(?<![\w'$?#])(['$](?:[A-Za-z0-9_]+|(?=…)))|(?<![\w#'$])(-?\d+)\b|(→)|⟨([^⟨⟩]*)⟩/gu;
  for (const match of text.matchAll(tokens)) {
    parts.push(text.slice(offset, match.index));
    const name = match[1];
    const id = match[2];
    if (name !== undefined && id !== undefined) {
      const label = `${name}: value not yet known (variable #${id})`;
      parts.push(
        <span
          key={match.index}
          className={styles.variableChip}
          role="img"
          aria-label={label}
          title={label}
          data-variable-name={name}
          data-variable-id={id}
          data-internal={isInternalName(name) || undefined}
        >
          <span aria-hidden="true">{name}</span>
          {ambiguous.has(name) && <small aria-hidden="true">#{id}</small>}
        </span>,
      );
    } else if (match[3] !== undefined) {
      parts.push(
        <span key={match.index} className={styles.knownValue}>
          {match[3]}
        </span>,
      );
    } else if (match[4] !== undefined) {
      parts.push(
        <span
          key={match.index}
          className={styles.internalName}
          title="A name the lowering made, not one in the program"
        >
          {match[4]}
        </span>,
      );
    } else if (match[7] !== undefined) {
      const label = `${match[7]}: an unknown constant of this verification; nothing binds it`;
      parts.push(
        <span
          key={match.index}
          className={styles.skolemChip}
          role="img"
          aria-label={label}
          title={label}
          data-skolem={match[7]}
        >
          <span aria-hidden="true">{match[7]}</span>
        </span>,
      );
    } else if (match[5] !== undefined) {
      parts.push(
        <span key={match.index} className={styles.knownValue}>
          {match[5]}
        </span>,
      );
    } else {
      parts.push(
        <span
          key={match.index}
          className={styles.resultRelation}
          title="The value must match this destination (unification); it never overwrites it."
          aria-label="must match"
        >
          →
        </span>,
      );
    }
    offset = match.index + match[0].length;
  }
  parts.push(text.slice(offset));
  return <span className={styles.runtimeText}>{parts}</span>;
}
