import { useId, useLayoutEffect, useRef } from "react";
import type { SourceRange } from "../source.ts";
import { useCodeKeys } from "./codeKeys.ts";
import { SyntaxPieces, piecesBetween, syntaxPieces } from "./syntax.tsx";
import styles from "./App.module.css";

/**
 * The program as an editor: a transparent textarea over the same coloured
 * text the debugger shows, so editing and debugging look alike. `problem`
 * marks where the source failed to read.
 */
export function SourceEditor({
  text,
  onChange,
  onSubmit,
  autoFocus,
  problem,
}: {
  readonly text: string;
  readonly onChange: (text: string) => void;
  readonly onSubmit: () => void;
  /** Take focus on mount: the user just opened the editor. */
  readonly autoFocus: boolean;
  readonly problem: SourceRange | null;
}) {
  const scrollRef = useRef<HTMLDivElement>(null);
  const inputRef = useRef<HTMLTextAreaElement>(null);
  const onKeyDown = useCodeKeys(onSubmit);
  const lineCount = text.split("\n").length;
  const hintId = useId();
  const marked = problem === null ? null : visibleRange(text, problem);
  const coloured = syntaxPieces(text);

  useLayoutEffect(() => {
    if (autoFocus) inputRef.current?.focus();
    // Only on mount: the editor opens focused when the user opened it.
  }, []);

  /**
   * The textarea is as tall as its text and never scrolls itself, so keep the
   * caret's line in view of the pane that does.
   */
  function followCaret(): void {
    const scroll = scrollRef.current;
    const input = inputRef.current;
    if (!scroll || !input) return;
    const line = input.value.slice(0, input.selectionEnd).split("\n").length - 1;
    const style = getComputedStyle(input);
    const height = parseFloat(style.lineHeight);
    const top = input.offsetTop + parseFloat(style.paddingTop) + line * height;
    if (top < scroll.scrollTop) scroll.scrollTop = top;
    else if (top + height > scroll.scrollTop + scroll.clientHeight) {
      scroll.scrollTop = top + height - scroll.clientHeight;
    }
  }

  return (
    <div className={styles.editorScroll} ref={scrollRef}>
      <div className={styles.editorGutter} aria-hidden="true">
        {Array.from({ length: lineCount }, (_, index) => (
          <div key={index}>
            <span className={styles.lineNumber}>{index + 1}</span>
          </div>
        ))}
      </div>
      <span id={hintId} className={styles.visuallyHidden}>
        Tab indents and Shift+Tab outdents; press Escape, then Tab, to move on.
      </span>
      <div className={styles.editorSize}>
        <pre className={styles.editorText} aria-hidden="true">
          <code>
            {marked === null ? (
              <SyntaxPieces pieces={coloured} />
            ) : (
              <>
                <SyntaxPieces pieces={piecesBetween(coloured, 0, marked.start)} />
                <mark className={styles.editorProblem}>
                  <SyntaxPieces pieces={piecesBetween(coloured, marked.start, marked.end)} />
                </mark>
                <SyntaxPieces pieces={piecesBetween(coloured, marked.end, text.length)} />
              </>
            )}
            {"\n"}
          </code>
        </pre>
        <textarea
          ref={inputRef}
          className={styles.editorInput}
          aria-label="Program source"
          aria-describedby={hintId}
          value={text}
          wrap="off"
          spellCheck={false}
          autoCapitalize="off"
          autoCorrect="off"
          onChange={(event) => onChange(event.target.value)}
          onKeyDown={onKeyDown}
          onSelect={followCaret}
        />
      </div>
    </div>
  );
}

/**
 * Where to mark a problem so it shows: a range that is empty, or past the
 * text's last character (an unexpected end), marks the last character typed.
 */
export function visibleRange(text: string, range: SourceRange): SourceRange {
  const typed = text.trimEnd().length;
  if (range.start >= typed) return { start: Math.max(0, typed - 1), end: Math.max(typed, 1) };
  return { start: range.start, end: Math.min(Math.max(range.end, range.start + 1), text.length) };
}
