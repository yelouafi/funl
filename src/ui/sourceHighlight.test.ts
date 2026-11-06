import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { highlightedLines, lastStepHighlight, previewHighlight } from "./sourceHighlight.ts";

describe("source display ranges", () => {
  it("marks exact substrings without consuming text at the exclusive end", () => {
    expect(highlightedLines("  total = x + y;", { start: 10, end: 15 })).toEqual([
      { before: "  total = ", marked: "x + y", after: ";" },
    ]);
  });

  it.each(["\n", "\r\n", "\r"])("handles multiline ranges and %j line endings", (newline) => {
    const source = `a${newline}bb${newline}ccc`;
    expect(highlightedLines(source, { start: 1 + newline.length, end: source.length - 1 })).toEqual(
      [
        { before: "a", marked: "", after: "" },
        { before: "", marked: "bb", after: "" },
        { before: "", marked: "cc", after: "c" },
      ],
    );
    expect(highlightedLines(source, { start: 0, end: 1 + newline.length })[1]?.marked).toBe("");
  });

  it("preserves Unicode, empty lines and source with no highlighted range", () => {
    expect(highlightedLines("🧭 x\n\n", { start: 3, end: 4 })).toEqual([
      { before: "🧭 ", marked: "x", after: "" },
      { before: "", marked: "", after: "" },
      { before: "", marked: "", after: "" },
    ]);
    expect(highlightedLines("abc", null)).toEqual([{ before: "abc", marked: "", after: "" }]);
  });
});

describe("source preview selection", () => {
  it("invalidates a task preview after stepping or changing branches", () => {
    const machine = new Machine(parse("x := (1 | 2); x"));
    const result = machine.run(2);
    const branch = result.snapshot.branches[0];
    const target = { kind: "task", branchId: "root", snapshotStep: 2, index: 0 } as const;
    expect(previewHighlight(target, branch, 2, [])?.source).toEqual(branch?.work[0]?.source);
    expect(previewHighlight(target, branch, 3, [])).toBeNull();
    expect(previewHighlight(target, undefined, 2, [])).toBeNull();
    expect(previewHighlight({ ...target, branchId: "root.0" }, branch, 2, [])).toBeNull();
  });

  it("keeps the branch's last step even without retained trace entries", () => {
    const result = new Machine(parse("1 = 2 | 3")).run();
    const failed = result.snapshot.branches[0];
    expect(lastStepHighlight(failed)?.source).toEqual(failed?.lastStep?.source);
    expect(lastStepHighlight(failed)?.label).toContain("root.0");
    const oldEvent = result.events[0];
    if (!oldEvent) throw new Error("Expected events");
    expect(
      previewHighlight({ kind: "trace", step: oldEvent.step }, failed, result.snapshot.steps, []),
    ).toBeNull();
  });

  it("allows trace previews from another branch and explicitly clears source for completion", () => {
    const result = new Machine(parse("1 | 2")).run();
    const last = result.events.at(-1);
    if (!last) throw new Error("Expected events");
    const preview = previewHighlight(
      { kind: "trace", step: last.step },
      result.snapshot.branches[0],
      result.snapshot.steps,
      result.events,
    );
    expect(preview?.label).toContain("root.1");
    expect(preview?.source).toBeNull();
    expect(preview).not.toBeNull();
  });
});
