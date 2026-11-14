import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { findExample } from "./catalog.ts";
import { ambiguousNames, ambiguousNamesIn } from "./variableNames.ts";

function namesAfter(source: string, steps?: number): ReadonlySet<string> {
  const result = new Machine(parse(source)).run(steps);
  return ambiguousNames(result.snapshot, result.events);
}

describe("ambiguous variable names", () => {
  it("keeps ids only for a name that several variables share", () => {
    const names = namesAfter("f := ((n: any) => n + 1); x := f[1]; y := f[2]; (x, y)");
    expect(names.has("n")).toBe(true);
    expect(names.has("x")).toBe(false);
    expect(names.has("f")).toBe(false);
  });

  it("compares names within each search, including each call's check", () => {
    // f(1) and f(2) each run in a check of their own, with its own n.
    const source = "f := ((n: any) => n + 1); x := f(1); y := f(2); (x, y)";
    expect(namesAfter(source).has("n")).toBe(false);
    const result = new Machine(parse(source)).run();
    expect(ambiguousNames(null, result.events).has("n")).toBe(false);
  });

  it("does not confuse an outer variable with its copy inside all", () => {
    const names = namesAfter(findExample("collectMapTuple").source);
    expect(names.has("xs")).toBe(false);
    expect(names.has("f")).toBe(false);
  });

  it("remembers names shared by branches that the trace still mentions", () => {
    const source = "g := ((p: any) => p); (g[1] | g[2]); g[3]";
    const result = new Machine(parse(source)).run();
    expect(ambiguousNames(null, result.events).has("p")).toBe(true);
  });
});

describe("ambiguousNamesIn", () => {
  it("keeps the number only for a name printed with two ids", () => {
    const ambiguous = ambiguousNamesIn(["(?a#1, ?b#2)", "?a#1 is not known", "(?b#5, 3)"]);
    expect([...ambiguous]).toEqual(["b"]);
  });
});
