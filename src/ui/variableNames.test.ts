import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { findExample } from "./catalog.ts";
import {
  ambiguousNames,
  ambiguousNamesIn,
  isInternalName,
  withoutInternalNames,
  withoutInternalUnknowns,
} from "./variableNames.ts";

function namesAfter(source: string, steps?: number): ReadonlySet<string> {
  const result = new Machine(parse(source)).run(steps);
  return ambiguousNames(result.snapshot, result.events);
}

describe("ambiguous variable names", () => {
  it("keeps ids only for a name that several variables share", () => {
    const names = namesAfter("f(n: any) := n + 1; x := f[1]; y := f[2]; (x, y)");
    expect(names.has("n")).toBe(true);
    expect(names.has("x")).toBe(false);
    expect(names.has("f")).toBe(false);
  });

  it("compares names within each search, including each call's check", () => {
    // f(1) and f(2) each run in a check of their own, with its own n.
    const source = "f(n: any) := n + 1; x := f(1); y := f(2); (x, y)";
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
    const source = "g(p: any) := p; (g[1] | g[2]); g[3]";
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

describe("internal names", () => {
  it("are the lowering's $ and ' names, never a source identifier", () => {
    expect(isInternalName("$1")).toBe(true);
    expect(isInternalName("'u3")).toBe(true);
    expect(isInternalName("x")).toBe(false);
    expect(isInternalName("u1")).toBe(false);
  });
});

describe("values with the lowering's unknowns hidden", () => {
  it("leaves them anonymous, and a value that is only one reads as unknown", () => {
    expect(withoutInternalUnknowns("(?'u2#5, 3)")).toBe("(_, 3)");
    expect(withoutInternalUnknowns("?$1#4")).toBeNull();
    expect(withoutInternalUnknowns("?'u2#8")).toBeNull();
    expect(withoutInternalUnknowns("(?x#2, 1)")).toBe("(?x#2, 1)");
  });
});

describe("primed names", () => {
  it("are read as variables, like x' and 'u2", () => {
    expect(ambiguousNamesIn(["(?x'#1, ?x'#4)", "?'u2#8"])).toEqual(new Set(["x'"]));
  });
});

describe("task text with the lowering's names hidden", () => {
  it("numbers them by first appearance, one number per name", () => {
    expect(withoutInternalNames("'1 = n; 'u1 = n + 1; 'u1 → program result")).toBe(
      "_₁ = n; _₂ = n + 1; _₂ → program result",
    );
    expect(withoutInternalNames("$1 = 'u1 → unused result")).toBe("_₁ = _₂ → unused result");
    // A printed unknown and the bare name of the same variable share a number.
    expect(withoutInternalNames("'u2 = 2; 'u2 → ?'u2#8")).toBe("_₁ = 2; _₁ → _₁");
  });

  it("keeps one number per name across the texts that share a numbering", () => {
    const numbers = new Map<string, number>();
    expect(withoutInternalNames("exists '1 { '1 = n; 'u1 = n + 1; 'u1 }", numbers)).toBe(
      "exists _₁ { _₁ = n; _₂ = n + 1; _₂ }",
    );
    expect(withoutInternalNames("'u1 = n + 1; 'u1", numbers)).toBe("_₂ = n + 1; _₂");
  });

  it("keeps source names, primed ones included", () => {
    expect(withoutInternalNames("lo = int[lo']; (?xs'#3, 4)")).toBe("lo = int[lo']; (?xs'#3, 4)");
    expect(withoutInternalNames("exists '1 { '1 = (lo', hi') }")).toBe(
      "exists _₁ { _₁ = (lo', hi') }",
    );
  });

  it("leaves a name cut short unnumbered", () => {
    expect(withoutInternalNames("_ = n + 1; '…")).toBe("_ = n + 1; _…");
    expect(withoutInternalNames("'u1 = n; 'u1…")).toBe("_₁ = n; _…");
  });

  it("goes past 9 with subscript digits", () => {
    const text = Array.from({ length: 11 }, (_, index) => `'u${index}`).join(" ");
    expect(withoutInternalNames(text).split(" ").at(-1)).toBe("_₁₁");
  });
});
