import { Popover } from "@base-ui/react/popover";
import { useId, useRef, useState } from "react";
import type { KeyboardEvent } from "react";
import { catalog, exampleGroups } from "./catalog.ts";
import type { ExampleGroup, ExampleId, ExampleInfo } from "./catalog.ts";
import styles from "./ExamplePicker.module.css";

function exampleNumber(example: ExampleInfo): string {
  return String(catalog.indexOf(example) + 1).padStart(2, "0");
}

/** Every word of the query appears in the example's title, concept, description or group. */
export function matchingExamples(query: string): readonly ExampleInfo[] {
  const words = query.toLowerCase().split(/\s+/).filter(Boolean);
  return catalog.filter((example) => {
    const text =
      `${exampleNumber(example)} ${example.title} ${example.concept} ${example.description} ${example.group}`.toLowerCase();
    return words.every((word) => text.includes(word));
  });
}

const noneEdited: ReadonlySet<ExampleId> = new Set();

/**
 * Pick an example by group, or filter all of them by typing; ‹ and › step
 * through the catalog in order, as the examples build on each other.
 */
export function ExamplePicker({
  example,
  edited = noneEdited,
  onChange,
}: {
  readonly example: ExampleInfo;
  /** Examples the user edited, marked in the list. */
  readonly edited?: ReadonlySet<ExampleId>;
  readonly onChange: (id: ExampleId) => void;
}) {
  const [open, setOpen] = useState(false);
  const [query, setQuery] = useState("");
  const [group, setGroup] = useState<ExampleGroup>(example.group);
  const [active, setActive] = useState(0);
  const inputRef = useRef<HTMLInputElement>(null);
  const listId = useId();
  const index = catalog.indexOf(example);
  const previous = catalog[index - 1];
  const next = catalog[index + 1];
  const filtering = query.trim() !== "";
  const shown = filtering
    ? matchingExamples(query)
    : catalog.filter((item) => item.group === group);

  function openChange(isOpen: boolean): void {
    setOpen(isOpen);
    if (isOpen) {
      // Open where the current example is, with it active.
      setQuery("");
      setGroup(example.group);
      setActive(catalog.filter((item) => item.group === example.group).indexOf(example));
    }
  }

  function choose(item: ExampleInfo): void {
    onChange(item.id);
    setOpen(false);
  }

  function onKeyDown(event: KeyboardEvent<HTMLInputElement>): void {
    if (event.key === "ArrowDown" || event.key === "ArrowUp") {
      event.preventDefault();
      const step = event.key === "ArrowDown" ? 1 : -1;
      setActive((current) => Math.min(Math.max(current + step, 0), shown.length - 1));
    } else if (event.key === "Enter") {
      event.preventDefault();
      const item = shown[active];
      if (item) choose(item);
    }
  }

  const optionId = (item: ExampleInfo) => `${listId}-${item.id}`;
  const activeItem = shown[active];

  return (
    <div className={styles.picker}>
      <button
        type="button"
        className={styles.stepButton}
        disabled={previous === undefined}
        onClick={() => previous && onChange(previous.id)}
        aria-label="Previous example"
        title={previous ? `Previous: ${previous.title}` : undefined}
      >
        ‹
      </button>
      <Popover.Root open={open} onOpenChange={openChange}>
        <Popover.Trigger className={styles.trigger} aria-label="Choose an example">
          <span className={styles.triggerNumber}>{exampleNumber(example)}</span>
          <span className={styles.triggerTitle}>{example.title}</span>
          <span className={styles.chevron} aria-hidden="true" />
        </Popover.Trigger>
        <Popover.Portal>
          <Popover.Positioner sideOffset={4} align="start" className={styles.positioner}>
            <Popover.Popup className={styles.popup} initialFocus={inputRef}>
              <input
                ref={inputRef}
                className={styles.filter}
                type="search"
                placeholder="Filter examples…"
                aria-label="Filter examples"
                role="combobox"
                aria-expanded="true"
                aria-controls={listId}
                aria-activedescendant={activeItem ? optionId(activeItem) : undefined}
                value={query}
                onChange={(event) => {
                  setQuery(event.target.value);
                  setActive(0);
                }}
                onKeyDown={onKeyDown}
              />
              <div className={styles.columns} data-filtering={filtering || undefined}>
                <ul className={styles.groups} aria-label="Example groups">
                  {exampleGroups.map((item) => (
                    <li key={item}>
                      <button
                        type="button"
                        className={styles.group}
                        aria-pressed={!filtering && item === group}
                        data-current={item === example.group || undefined}
                        onClick={() => {
                          setQuery("");
                          setGroup(item);
                          setActive(0);
                          inputRef.current?.focus();
                        }}
                      >
                        {item}
                      </button>
                    </li>
                  ))}
                </ul>
                <ul className={styles.examples} id={listId} role="listbox" aria-label="Examples">
                  {shown.length === 0 && <li className={styles.empty}>No matching examples.</li>}
                  {shown.map((item, position) => (
                    <li
                      key={item.id}
                      id={optionId(item)}
                      role="option"
                      aria-selected={item === example}
                      className={styles.example}
                      data-active={position === active || undefined}
                      onMouseEnter={() => setActive(position)}
                      onClick={() => choose(item)}
                    >
                      <span className={styles.exampleNumber}>{exampleNumber(item)}</span>
                      <span className={styles.exampleText}>
                        <span className={styles.exampleTitle}>
                          {item.title}
                          {edited.has(item.id) && (
                            <span className={styles.edited} title="Edited in this browser">
                              {" "}
                              · edited
                            </span>
                          )}
                        </span>
                        <span className={styles.exampleConcept}>
                          {filtering ? `${item.group} · ${item.concept}` : item.concept}
                        </span>
                      </span>
                      {item === example && <span className={styles.check}>✓</span>}
                    </li>
                  ))}
                </ul>
              </div>
            </Popover.Popup>
          </Popover.Positioner>
        </Popover.Portal>
      </Popover.Root>
      <button
        type="button"
        className={styles.stepButton}
        disabled={next === undefined}
        onClick={() => next && onChange(next.id)}
        aria-label="Next example"
        title={next ? `Next: ${next.title}` : undefined}
      >
        ›
      </button>
    </div>
  );
}
