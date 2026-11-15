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
    expect(previewHighlight(target, result.snapshot, 2, [])?.source).toEqual(
      branch?.work[0]?.source,
    );
    expect(previewHighlight(target, result.snapshot, 3, [])).toBeNull();
    expect(previewHighlight(target, undefined, 2, [])).toBeNull();
    expect(previewHighlight({ ...target, branchId: "root.0" }, result.snapshot, 2, [])).toBeNull();
  });

  it("keeps the branch's last step even without retained trace entries", () => {
    const result = new Machine(parse("(1 = 2) | 3")).run();
    const failed = result.snapshot.branches[0];
    expect(lastStepHighlight(failed)?.source).toEqual(failed?.lastStep?.source);
    expect(lastStepHighlight(failed)?.label).toContain("root.0");
    const oldEvent = result.events[0];
    if (!oldEvent) throw new Error("Expected events");
    expect(
      previewHighlight(
        { kind: "trace", step: oldEvent.step },
        result.snapshot,
        result.snapshot.steps,
        [],
      ),
    ).toBeNull();
  });

  it("allows trace previews from another branch and explicitly clears source for completion", () => {
    const result = new Machine(parse("1 | 2")).run();
    const last = result.events.at(-1);
    if (!last) throw new Error("Expected events");
    const preview = previewHighlight(
      { kind: "trace", step: last.step },
      result.snapshot,
      result.snapshot.steps,
      result.events,
    );
    expect(preview?.label).toContain("root.1");
    expect(preview?.source).toBeNull();
    expect(preview).not.toBeNull();
  });
});

describe("nested search previews", () => {
  it("resolves local tasks by identity when bookkeeping has been filtered", () => {
    const machine = new Machine(parse("all { x := 2; x + 1 }"));
    let snapshot = machine.snapshot();
    for (let count = 0; count < 20; count++) {
      machine.step();
      snapshot = machine.snapshot();
      const work = snapshot.branches[0]?.searches?.[0]?.snapshot.branches[0]?.work;
      if (work?.some((task) => task.internal) && work.some((task) => !task.internal)) break;
    }
    const outer = snapshot.branches[0];
    const search = outer?.searches?.[0];
    const inner = search?.snapshot.branches[0];
    const visible = inner?.work.filter((task) => !task.internal);
    const task = visible?.[0];
    if (!outer || !search || !inner || !task) throw new Error("Expected a live inner search");
    const target = {
      kind: "task",
      branchId: inner.id,
      snapshotStep: snapshot.steps,
      index: 0,
      taskId: task.id,
      searchPath: [{ branchId: outer.id, taskId: search.taskId, kind: search.kind }],
    } as const;
    const preview = previewHighlight(target, snapshot, snapshot.steps, []);
    expect(preview?.source).toEqual(task.source);
    expect(preview?.description).toBe(task.description);
    expect(preview?.label).toContain("all");
    expect(previewHighlight(target, snapshot, snapshot.steps + 1, [])).toBeNull();
    expect(previewHighlight({ ...target, taskId: -1 }, snapshot, snapshot.steps, [])).toBeNull();
    expect(
      previewHighlight(
        { ...target, searchPath: [{ branchId: outer.id, taskId: -1, kind: "all" }] },
        snapshot,
        snapshot.steps,
        [],
      ),
    ).toBeNull();
  });
});
