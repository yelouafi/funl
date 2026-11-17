import { describe, expect, it } from "vite-plus/test";
import { codeKeyEdit } from "./codeKeys.ts";
import type { CodeKey } from "./codeKeys.ts";

/** The text and selection after a key, with the selection written as [ and ]. */
function press(marked: string, key: CodeKey): string | null {
  const start = marked.indexOf("[");
  const end = marked.indexOf("]") - 1;
  const text = marked.replace("[", "").replace("]", "");
  const edit = codeKeyEdit(text, start, end, key);
  if (edit === null) return null;
  const after = text.slice(0, edit.start) + edit.text + text.slice(edit.end);
  return (
    after.slice(0, edit.selection.start) +
    "[" +
    after.slice(edit.selection.start, edit.selection.end) +
    "]" +
    after.slice(edit.selection.end)
  );
}

describe("editing keys", () => {
  it("indents to the next stop at a caret", () => {
    expect(press("x[]", "indent")).toBe("x []");
    expect(press("  []x", "indent")).toBe("    []x");
  });

  it("replaces a selection within a line by the indent", () => {
    expect(press("a[bc]d", "indent")).toBe("a []d");
  });

  it("indents every line a selection touches, keeping it on the same text", () => {
    expect(press("a[b\nc]d\ne", "indent")).toBe("  a[b\n  c]d\ne");
    // A selection ending at a line's start does not take that line.
    expect(press("[a\n]b", "indent")).toBe("  [a\n]b");
    // Blank lines stay blank.
    expect(press("[a\n\nb]", "indent")).toBe("  [a\n\n  b]");
  });

  it("outdents by up to one indent, and does nothing without one", () => {
    expect(press("    a[]b", "outdent")).toBe("  a[]b");
    expect(press(" [a\n  b]", "outdent")).toBe("[a\nb]");
    expect(press("[a\nb]", "outdent")).toBeNull();
  });

  it("keeps a caret inside the removed indent on its line", () => {
    expect(press("  [] a", "outdent")).toBe("[] a");
  });

  it("starts a new line at the current line's indentation", () => {
    expect(press("  x := 1;[]", "newline")).toBe("  x := 1;\n  []");
    expect(press("a[]", "newline")).toBe("a\n[]");
  });
});

describe("editing keys at the edges", () => {
  it("indents the first line of a text that starts with a newline", () => {
    expect(press("[]\nx", "indent")).toBe("  []\nx");
    expect(press("[\nx]", "indent")).toBe("[\n  x]");
  });

  it("keeps a selection end inside removed indentation on its line", () => {
    expect(press(" [ a\n ] b", "outdent")).toBe("[a\n]b");
    expect(press("  a[b\n ]   c", "outdent")).toBe("a[b\n]  c");
  });

  it("outdents a tab-indented line by its tab", () => {
    expect(press("\t[]a", "outdent")).toBe("[]a");
  });
});
