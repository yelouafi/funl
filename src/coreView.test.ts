import { describe, expect, it } from "vite-plus/test";
import { coreRange, printCore } from "./coreView.ts";
import { Machine } from "./machine.ts";
import type { MachineSnapshot } from "./machine.ts";
import { parse } from "./parser.ts";
import type { SourceRange } from "./source.ts";
import { catalog } from "./ui/catalog.ts";

function core(source: string): string {
  return printCore(parse(source)).text;
}

/** The core text highlighted for the source text `part`, found in `source`. */
function mapped(source: string, part: string): string | null {
  const start = source.indexOf(part);
  const view = printCore(parse(source));
  const range = coreRange(view, { start, end: start + part.length });
  return range && view.text.slice(range.start, range.end);
}

function taskRanges(snapshot: MachineSnapshot): (SourceRange | null)[] {
  return snapshot.branches.flatMap((branch) => [
    ...branch.work.map((task) => task.source),
    ...(branch.searches ?? []).flatMap((search) => taskRanges(search.snapshot)),
  ]);
}

describe("the core view", () => {
  it.each([
    ["x := 7; x + 1", "exists x {\n  x = 7;\n  x + 1\n}"],
    ["i: int; i", "exists i {\n  exists i' {\n    i = int[i'];\n    i\n  }\n}"],
    // f(x) is check<succeeds>{f[x]}: the core shows the check and the plain call.
    [
      "f := (x: int) => x; f(1)",
      "exists f {\n  f = ((x': any) => {\n    exists x {\n      x = int[x'];\n      x\n    }\n  });\n  check<succeeds> { f[1] }\n}",
    ],
    [
      "f := (a: any, b: any) => a; f[1, 2] | f[] | f[(3,)]",
      "exists f {\n  f = ((a: any, b: any) => a);\n  (f[1, 2] | (f[] | f[(3,)]))\n}",
    ],
    ["check<decides> { 1 | 2 }", "check<decides> { (1 | 2) }"],
    ["var x := 0; set x = x + 1; x", "var x := 0 {\n  set x = read[x] + 1;\n  read[x]\n}"],
    // Indexing is application, the plain call f[x].
    ["xs := (1, 2); xs[0]", "exists xs {\n  xs = (1, 2);\n  xs[0]\n}"],
    ["one { 1 | 2 }", "one { (1 | 2) }"],
    // Grouping that the printed form must keep to mean the same program.
    ["var x := 0; (set x = 1) | 2", "var x := 0 { ({ set x = 1 } | 2) }"],
    ["var x := 0; set x = (1 | 2)", "var x := 0 { set x = (1 | 2) }"],
    [
      "exists x, y { x = (y = 1); (x, y) }",
      "exists x {\n  exists y {\n    x = { y = 1 };\n    (x, y)\n  }\n}",
    ],
    [
      "if (y := 1; y > 0) then { y } else { 0 }",
      "if (\n  exists y {\n    y = 1;\n    y > 0\n  }\n) then { y } else { 0 }",
    ],
  ])("prints %s", (source, expected) => {
    expect(core(source)).toBe(expected);
  });

  // A var's core form, with its uses shown as read[x], is for reading only, as
  // is a core that names matched parts x' or '1, or operands $1, which source
  // cannot write.
  const readable = catalog.filter(
    (example) => !example.source.includes("var ") && !/['$]/.test(core(example.source)),
  );
  it.each(readable)("prints $id as a program that parses to the same core", ({ source }) => {
    const text = core(source);
    expect(core(text)).toBe(text);
  });

  it("maps a highlighted source range onto the matching core code", () => {
    expect(mapped("f := (x: int) => x; f(1)", "x: int")).toBe("x = int[x']");
    expect(mapped("f := (x: int) => x; f(1)", "f(1)")).toBe("check<succeeds> { f[1] }");
    expect(mapped("var x := 0; y := x + 1; y", "x + 1")).toBe("read[x] + 1");
    // A declaration's steps start with its exists, so the whole scope lights up.
    expect(mapped("x := 7; x + 1", "x := 7; x + 1")).toBe(core("x := 7; x + 1"));
    expect(mapped("x := 7; x + 1", "x := 7")).toBe("x = 7");
  });

  it("falls back to the smallest enclosing node", () => {
    const view = printCore(parse("x := 7; x + 1"));
    // "7; x" is no node's range; the sequence after exists x is the smallest around it.
    const range = coreRange(view, { start: 5, end: 11 });
    expect(range && view.text.slice(range.start, range.end)).toBe("x = 7;\n  x + 1");
    expect(coreRange(view, null)).toBeNull();
  });

  it.each(catalog)("can highlight every step and task of $id", ({ source }) => {
    const view = printCore(parse(source));
    const result = new Machine(parse(source)).run(150);
    const ranges = [
      ...result.events.map((event) => event.source),
      ...taskRanges(result.snapshot),
    ].filter((range) => range !== null);
    for (const range of ranges) expect(coreRange(view, range)).not.toBeNull();
  });
});
