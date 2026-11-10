import { useContext } from "react";
import type { ReactNode } from "react";
import { AmbiguousNamesContext, variableToken } from "../ui/variableNames.ts";
import styles from "./Guide.module.css";

/**
 * Text the machine printed, with each unknown `?name#id` drawn as the debugger
 * draws it: the name in a dashed chip, and the number only when two variables
 * in view share the name.
 */
export function Runtime({ text }: { readonly text: string }) {
  const ambiguous = useContext(AmbiguousNamesContext);
  const parts: ReactNode[] = [];
  let offset = 0;
  for (const match of text.matchAll(variableToken)) {
    const [token, name, id] = match;
    if (name === undefined || id === undefined) continue;
    parts.push(text.slice(offset, match.index));
    const label = `${name}: value not yet known (variable #${id})`;
    parts.push(
      <span
        key={match.index}
        className={styles.unknown}
        role="img"
        aria-label={label}
        title={label}
      >
        <span aria-hidden="true">{name}</span>
        {ambiguous.has(name) && <small aria-hidden="true">#{id}</small>}
      </span>,
    );
    offset = match.index + token.length;
  }
  parts.push(text.slice(offset));
  return <>{parts}</>;
}
