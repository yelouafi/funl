import { useRef } from "react";
import type { KeyboardEvent } from "react";

/** funl examples indent by two spaces. */
export const INDENT = "  ";

/** A change to a text: replace `start..end` with `text`, then select `selection`. */
export interface TextEdit {
  readonly start: number;
  readonly end: number;
  readonly text: string;
  readonly selection: { readonly start: number; readonly end: number };
}

export type CodeKey = "indent" | "outdent" | "newline";

/** Where the line holding `offset` starts. */
function lineStart(text: string, offset: number): number {
  // lastIndexOf clamps a negative start to 0, so offset 0 is handled apart.
  return offset === 0 ? 0 : text.lastIndexOf("\n", offset - 1) + 1;
}

/** Where the line holding `offset` ends, before its newline. */
function lineEnd(text: string, offset: number): number {
  const found = text.indexOf("\n", offset);
  return found === -1 ? text.length : found;
}

/**
 * What an editing key does to `text` with `start..end` selected, or null when
 * it changes nothing (outdenting lines that have no indentation).
 *
 * - indent: with no selection on one line, insert spaces up to the next
 *   indent stop; otherwise indent every line the selection touches.
 * - outdent: remove up to one indent from every line the selection touches.
 * - newline: a newline with the current line's indentation.
 */
export function codeKeyEdit(
  text: string,
  start: number,
  end: number,
  key: CodeKey,
): TextEdit | null {
  if (key === "newline") {
    const from = lineStart(text, start);
    const indentation = /^[ \t]*/.exec(text.slice(from, start))?.[0] ?? "";
    const inserted = `\n${indentation}`;
    const caret = start + inserted.length;
    return { start, end, text: inserted, selection: { start: caret, end: caret } };
  }
  const multiline = text.slice(start, end).includes("\n");
  if (key === "indent" && !multiline) {
    const column = start - lineStart(text, start);
    const inserted = " ".repeat(INDENT.length - (column % INDENT.length));
    const caret = start + inserted.length;
    return { start, end, text: inserted, selection: { start: caret, end: caret } };
  }
  // A selection ending at the very start of a line does not take that line.
  const lastLine = end > start && text[end - 1] === "\n" ? end - 1 : end;
  const from = lineStart(text, start);
  const to = lineEnd(text, lastLine);
  const lines = text.slice(from, to).split("\n");
  // How much each line gains (positive) or loses (negative): an indent is
  // two spaces, or one tab on a tab-indented line.
  const shifts = lines.map((line) => {
    if (key === "indent") return line === "" ? 0 : INDENT.length;
    if (line.startsWith("\t")) return -1;
    const leading = /^ */.exec(line)?.[0].length ?? 0;
    return -Math.min(leading, INDENT.length);
  });
  if (shifts.every((shift) => shift === 0)) return null;
  const changed = lines
    .map((line, index) => {
      const shift = shifts[index] ?? 0;
      return shift >= 0 ? " ".repeat(shift) + line : line.slice(-shift);
    })
    .join("\n");
  return {
    start: from,
    end: to,
    text: changed,
    selection: {
      start: shifted(lines, shifts, from, start),
      end: shifted(lines, shifts, from, end),
    },
  };
}

/**
 * Where `offset` lands once each line from `from` on is shifted: it moves
 * with its own line, but an offset inside removed indentation stays at its
 * line's start rather than falling onto the line before.
 */
function shifted(
  lines: readonly string[],
  shifts: readonly number[],
  from: number,
  offset: number,
): number {
  let lineFrom = from;
  let moved = 0;
  for (const [index, line] of lines.entries()) {
    const shift = shifts[index] ?? 0;
    const lineTo = lineFrom + line.length;
    if (offset <= lineTo) return Math.max(lineFrom + moved, offset + moved + shift);
    lineFrom = lineTo + 1;
    moved += shift;
  }
  return offset + moved;
}

/** The editing key a keyboard event asks for, if any. */
export function codeKeyOf(event: KeyboardEvent<HTMLTextAreaElement>): CodeKey | null {
  if (event.altKey || event.ctrlKey || event.metaKey || event.nativeEvent.isComposing) return null;
  if (event.key === "Tab") return event.shiftKey ? "outdent" : "indent";
  if (event.key === "Enter" && !event.shiftKey) return "newline";
  return null;
}

/**
 * Apply an edit to a textarea as if typed, so the browser's undo history
 * keeps it and React sees an ordinary input event.
 */
export function applyEdit(input: HTMLTextAreaElement, edit: TextEdit): void {
  input.focus();
  input.setSelectionRange(edit.start, edit.end);
  // execCommand is deprecated but still the only way to edit a textarea that
  // keeps native undo; fall back to setRangeText (no undo) if it is refused.
  const inserted =
    edit.text === ""
      ? document.execCommand("delete", false)
      : document.execCommand("insertText", false, edit.text);
  if (!inserted) {
    input.setRangeText(edit.text, edit.start, edit.end);
    input.dispatchEvent(new Event("input", { bubbles: true }));
  }
  input.setSelectionRange(edit.selection.start, edit.selection.end);
}

/**
 * A keydown handler for a code textarea: Tab and Shift+Tab indent and
 * outdent, Enter keeps the indentation, and Ctrl/Cmd+Enter submits when
 * `onSubmit` is given. Escape releases the next Tab to move focus on, so the
 * keyboard is never trapped in the editor.
 */
export function useCodeKeys(
  onSubmit?: () => void,
): (event: KeyboardEvent<HTMLTextAreaElement>) => void {
  const released = useRef(false);
  return (event) => {
    if (event.key === "Escape") {
      released.current = true;
      return;
    }
    // Shift on its way to Shift+Tab must not use up the release.
    if (["Shift", "Control", "Alt", "Meta"].includes(event.key)) return;
    const wasReleased = released.current;
    released.current = false;
    if (onSubmit && event.key === "Enter" && (event.metaKey || event.ctrlKey)) {
      event.preventDefault();
      onSubmit();
      return;
    }
    const key = codeKeyOf(event);
    if (key === null || (wasReleased && key !== "newline")) return;
    event.preventDefault();
    const input = event.currentTarget;
    const edit = codeKeyEdit(input.value, input.selectionStart, input.selectionEnd, key);
    if (edit !== null) applyEdit(input, edit);
  };
}
