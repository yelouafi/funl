import { Popover } from "@base-ui/react/popover";
import type { ReactNode } from "react";
import { glossary } from "./glossary.ts";
import type { Entry, GlossaryKey } from "./glossary.ts";
import styles from "./Guide.module.css";

/** Text with `code` between backticks set as code. */
export function Prose({ text }: { readonly text: string }) {
  return text
    .split(/(`[^`]+`)/g)
    .map((part, index) =>
      part.startsWith("`") ? <code key={index}>{part.slice(1, -1)}</code> : part,
    );
}

/**
 * A term with its definition one hover (or focus, or tap) away, so a gap in
 * background does not send the reader elsewhere. Unvisited text stays clean:
 * only a dotted underline marks it.
 */
export function T({ k, children }: { readonly k: GlossaryKey; readonly children?: ReactNode }) {
  const entry: Entry = glossary[k];
  return (
    <Popover.Root>
      <Popover.Trigger className={styles.term} openOnHover delay={120} closeDelay={80}>
        {children ?? entry.term}
      </Popover.Trigger>
      <Popover.Portal>
        <Popover.Positioner sideOffset={6} className={styles.termPositioner}>
          <Popover.Popup className={styles.termPopup}>
            <Popover.Title className={styles.termTitle}>{entry.term}</Popover.Title>
            <Popover.Description className={styles.termMeans}>
              <Prose text={entry.means} />
            </Popover.Description>
            {entry.also !== undefined && (
              <p className={styles.termAlso}>
                <Prose text={entry.also} />
              </p>
            )}
          </Popover.Popup>
        </Popover.Positioner>
      </Popover.Portal>
    </Popover.Root>
  );
}
