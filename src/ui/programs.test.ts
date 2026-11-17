import { describe, expect, it } from "vite-plus/test";
import { catalog } from "./catalog.ts";
import { checkSource } from "./checkSource.ts";
import { visibleRange } from "./SourceEditor.tsx";
import {
  SHARE_LIMIT,
  adoptStored,
  decodeProgram,
  encodeProgram,
  linkedProgram,
  programLink,
  shareable,
  withDraft,
} from "./programs.ts";

describe("share links", () => {
  it("carry any program through the URL unchanged", () => {
    for (const source of ['x := "héllo ✓"; x', "", ...catalog.map((example) => example.source)]) {
      const link = programLink("value", source);
      expect(new URL(link, "https://funl.test/").search).toBe("?example=value");
      expect(linkedProgram(new URL(link, "https://funl.test/").hash)).toEqual({
        kind: "program",
        source,
      });
    }
  });

  it("carry no program for the example as written", () => {
    expect(programLink("value", null)).toBe("?example=value");
    expect(linkedProgram("")).toEqual({ kind: "none" });
    expect(linkedProgram("#playground")).toEqual({ kind: "none" });
  });

  it("reject what encodeProgram cannot have made", () => {
    expect(decodeProgram("not base64!")).toBeNull();
    // Bytes that are not UTF-8.
    expect(decodeProgram("_w")).toBeNull();
    expect(decodeProgram(encodeProgram("x".repeat(SHARE_LIMIT + 1)))).toBeNull();
    expect(linkedProgram("#program=_w")).toEqual({ kind: "unreadable" });
  });

  it("are refused for a program too long to decode again", () => {
    expect(shareable("x".repeat(SHARE_LIMIT))).toBe(true);
    expect(shareable("x".repeat(SHARE_LIMIT + 1))).toBe(false);
  });

  it("bring line breaks to the editor's form", () => {
    expect(decodeProgram(encodeProgram("a\r\nb\rc"))).toBe("a\nb\nc");
  });
});

describe("drafts", () => {
  it("drop a draft that matches the example once the editor closes", () => {
    expect(withDraft({}, "value", { source: "42" }, "42")).toEqual({});
    expect(withDraft({}, "value", { source: "42", editing: "42" }, "42")).toEqual({
      value: { source: "42", editing: "42" },
    });
  });

  it("replace only the example's own draft", () => {
    const drafts = { a: { source: "1" }, b: { source: "2" } };
    expect(withDraft(drafts, "a", { source: "3" }, "0")).toEqual({
      a: { source: "3" },
      b: { source: "2" },
    });
    expect(withDraft(drafts, "a", null, "0")).toEqual({ b: { source: "2" } });
  });
});

describe("drafts saved in another tab", () => {
  it("take their programs but keep this tab's open editors", () => {
    const mine = { a: { source: "1", editing: "1 +" }, b: { source: "2" } };
    const theirs = { a: { source: "3", editing: "theirs" }, c: { source: "4", editing: "x" } };
    expect(adoptStored(mine, theirs)).toEqual({
      a: { source: "3", editing: "1 +" },
      c: { source: "4" },
    });
  });

  it("keep a draft another tab dropped while this tab edits it", () => {
    expect(adoptStored({ a: { source: "1", editing: "2" } }, {})).toEqual({
      a: { source: "1", editing: "2" },
    });
  });
});

describe("checking an edit", () => {
  it("accepts every catalog program", () => {
    for (const example of catalog) expect(checkSource(example.source)).toBeNull();
  });

  it("refuses a program too large to draw, rather than crash the page", () => {
    expect(checkSource(`1${"+1".repeat(5000)}`)?.message).toMatch(/too large to show/);
  });

  it("marks a problem at the end on the last character typed", () => {
    const text = "x := ";
    const problem = checkSource(text);
    expect(problem?.range).toEqual({ start: 5, end: 5 });
    expect(visibleRange(text, problem?.range ?? { start: 0, end: 0 })).toEqual({
      start: 3,
      end: 4,
    });
    expect(visibleRange("abc", { start: 1, end: 1 })).toEqual({ start: 1, end: 2 });
  });

  it("points at a parse error and an unbound name", () => {
    expect(checkSource("x := ;")).toMatchObject({ range: { start: 5 } });
    expect(checkSource("x := 1; y")).toMatchObject({
      message: "Unbound variable: y",
      range: { start: 8, end: 9 },
    });
  });
});
