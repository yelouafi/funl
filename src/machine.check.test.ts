import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import { MAX_SEARCH_DEPTH, Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string, budget = 2000) {
  return new Machine(parse(source)).run(budget);
}

function texts(source: string): readonly string[] {
  return run(source).answers.map((answer) => answer.text);
}

/** Why the stuck branch of a program stopped: the check that broke, and how. */
function stuckOn(source: string): string | null {
  const result = run(source);
  expect(result.status).toBe("stuck");
  return result.snapshot.branches.find((branch) => branch.status === "stuck")?.diagnostic ?? null;
}

/** A broken check's own reason, as the stuck branch names it. */
const brokenCheck = (reason: string) => `No runnable work remains: ${reason}: the check is stuck.`;

describe("calls: f[x] and f(x)", () => {
  it.each([
    // f[x] is the plain call: it may fail or give several results.
    ["f := (x: any) => (x | x + 10); f[1]", ["1", "11"]],
    ["positive := (n: any) => { n > 0; n }; positive[5] | positive[-1]", ["5"]],
    ["int[3] | int[(1, 2)]", ["3"]],
    // f(x) is check<succeeds>{f[x]}: one result is the call's value.
    ["f := (x: any) => x + 1; f(2)", ["3"]],
    ["int(3)", ["3"]],
    ["f := () => 9; f()", ["9"]],
    // Compound arguments are named before the check, as the authors' desugaring
    // pulls them out, so a choice in an argument forks outside the call.
    ["f := (x: any) => x; f(1 | 2)", ["1", "2"]],
    ["f := (x: any) => x * 10; f(1 | 2) + (3 | 4)", ["13", "14", "23", "24"]],
    // A check inside a function body is checked at each call.
    ["fact := (n: any) => if (n = 0) then { 1 } else { m := n - 1; n * fact(m) }; fact(4)", ["24"]],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(expected);
  });

  it.each([
    [
      "f := (x: any) => (x | 5); f(1)",
      "f(1) gave 2 results (1, 5), but its results must be exactly one",
    ],
    [
      "positive := (n: any) => { n > 0; n }; positive(-1)",
      "positive(-1) gave no result, but its results must be exactly one",
    ],
    ["int((1, 2))", "int(1, 2) gave no result, but its results must be exactly one"],
    [
      "add := (a: any, b: any) => a + b; add(7)",
      "add(7) gave no result, but its results must be exactly one",
    ],
  ])("leaves %s stuck, not failed, as Essential Verse does", (source, reason) => {
    expect(stuckOn(source)).toBe(brokenCheck(reason));
  });

  it("explains the check when it starts and when it holds", () => {
    const messages = run("f := (x: any) => x + 1; f(2)").events.map((event) => event.message);
    expect(messages).toContain("f(2): collect the results of f[2], which must be exactly one.");
    expect(messages).toContain("f(2) gives its one result, 3.");
  });

  it("records the check as a search of the calling branch", () => {
    const root = run("f := (x: any) => x + 1; f(2)").snapshot.branches[0];
    expect(root?.searches?.map((search) => search.kind)).toEqual(["check"]);
  });

  it("leaves alloc, read and write unchecked: they always give one result", () => {
    const program = parse("r := alloc(0); write(r, 1); read(r)");
    expect(JSON.stringify(program, (_key, value: unknown) => String(value))).not.toContain("check");
  });
});

describe("check<fx>", () => {
  it.each([
    ["check<succeeds> { 1 }", "complete", ["1"]],
    ["check<decides> { 1 = 2 }", "complete", []],
    ["check<decides> { 3 }", "complete", ["3"]],
    ["check<decides> { 3 | 4 }", "stuck", []],
    ["check<fails> { 1 = 2 }", "complete", []],
    ["check<fails> { 1 }", "stuck", []],
    ["check<succeeds> { 1 = 2 }", "stuck", []],
    ["check<succeeds> { fail | 2 | fail }", "complete", ["2"]],
  ] satisfies [string, string, string[]][])("runs %s", (source, status, expected) => {
    const result = run(source);
    expect(result.status).toBe(status);
    expect(result.answers.map((answer) => answer.text)).toEqual(expected);
  });

  it("explains a check that fails, as decides and fails allow", () => {
    expect(run("check<decides> { 1 = 2 }").events.at(-1)?.message).toBe(
      "check<decides> { 1 = 2 } has no result, so it fails.",
    );
  });

  it("supports manual ASTs", () => {
    const program = ast.check("decides", ast.choice(ast.fail, ast.integer(4)));
    expect(new Machine(program).run().answers.map((answer) => answer.text)).toEqual(["4"]);
    const call = ast.call(ast.builtin("int"), ast.tuple());
    expect(new Machine(call).run().status).toBe("stuck");
  });

  it("builds an iterates check as its body, as the parser does", () => {
    const texts = (program: ast.Expression) =>
      new Machine(program).run().answers.map((answer) => answer.text);
    // Both results come back, in order, with nothing collected.
    const two = ast.check("iterates", ast.choice(ast.integer(1), ast.integer(2)));
    expect(two).toEqual(ast.choice(ast.integer(1), ast.integer(2)));
    expect(texts(two)).toEqual(["1", "2"]);
    // An outer unknown is bound through it: no search boundary.
    const binds = ast.exists(
      "x",
      ast.sequence(
        ast.check("iterates", ast.equal(ast.variable("x"), ast.integer(1))),
        ast.variable("x"),
      ),
    );
    expect(texts(binds)).toEqual(["1"]);
    // one commits to the first result before a later check breaks.
    const first = ast.one(
      ast.check("iterates", ast.choice(ast.integer(1), ast.check("succeeds", ast.fail))),
    );
    expect(texts(first)).toEqual(["1"]);
  });
});

describe("broken checks", () => {
  it("are not failures that a search can skip", () => {
    // int[(1,)] fails, so one moves on; int((1,)) is stuck, which holds one.
    expect(texts("one { int[(1,)] | 3 }")).toEqual(["3"]);
    // The branch waiting on one names the check that broke inside it.
    expect(stuckOn("one { int((1,)) | 3 }")).toBe(
      brokenCheck("int((1,)) gave no result, but its results must be exactly one"),
    );
    expect(texts("if (int[(1,)]) then { 1 } else { 0 }")).toEqual(["0"]);
    expect(run("if (int((1,))) then { 1 } else { 0 }").status).toBe("stuck");
    expect(run("for (x := (1 | 2)) { int((x,)) }").status).toBe("stuck");
  });

  it("stop all and check at the first broken alternative", () => {
    // The endless second alternative never runs: all cannot give a result.
    const result = run("loop := () => loop[]; all { int(()) | loop[] }");
    expect(result.status).toBe("stuck");
    expect(run("check<decides> { int(()) | 1 }").status).toBe("stuck");
  });

  it("leave the rest of their branch running, so a later failure fails it", () => {
    // Measured in Essential Verse (K3, K22, K23, K27): a stuck check is a
    // term with no rule, and a failure beside it fails the whole branch.
    expect(run("check<succeeds> { fail }; fail").status).toBe("complete");
    expect(texts("check<succeeds> { fail }; fail")).toEqual([]);
    expect(texts("x: any; check<succeeds> { fail }; x > 0; x = 0")).toEqual([]);
    expect(texts("one { (check<succeeds> { fail }; fail) | 2 }")).toEqual(["2"]);
    // A check waiting for its input breaks once it has it (K24).
    expect(run("x: any; check<succeeds> { x > 0 }; x = 0").status).toBe("stuck");
  });

  it("reach one only after every earlier alternative has failed", () => {
    expect(texts("one { 7 | int(()) }")).toEqual(["7"]);
  });

  it("keep the answers before them, like an unresolved branch", () => {
    // The alternatives after it are never run, head-first (Essential Verse's
    // wrong count is a stuck check<succeeds>: measured, 2 is never reduced).
    const result = run("1 | int(()) | 2");
    expect(result.status).toBe("stuck");
    expect(result.answers.map((answer) => answer.text)).toEqual(["1"]);
    expect(result.snapshot.branches.map((branch) => branch.status)).toEqual([
      "succeeded",
      "stuck",
      "running",
    ]);
  });
});

describe("a check is a search", () => {
  it("keeps outer unknowns rigid, as all does", () => {
    // f[y] binds y; inside f(y)'s check, y is outer, so the call waits for it.
    expect(texts("f := (x: any) => { x = 7; x }; exists y { f[y]; y }")).toEqual(["7"]);
    expect(run("f := (x: any) => { x = 7; x }; exists y { f(y); y }").status).toBe("stuck");
    expect(texts("f := (x: any) => { x = 7; x }; exists y { r := f(y); y = 7; r }")).toEqual(["7"]);
  });

  it("keeps the writes of its one result", () => {
    expect(texts("r := alloc(0); bump := () => write(r, 1); bump(); read(r)")).toEqual(["1"]);
  });

  it("drops the writes of a body that fails", () => {
    const source = "r := alloc(0); one { check<decides> { write(r, 1); 1 = 2 } | 0 }; read(r)";
    expect(texts(source)).toEqual(["0"]);
  });
});

describe("nesting", () => {
  it("stops recursion through f(x) at the machine's depth limit, as an error", () => {
    const machine = new Machine(parse("loop := () => loop(); loop()"));
    const result = machine.run(10_000);
    expect(result.status).toBe("error");
    expect(result.snapshot.branches[0]?.diagnostic).toContain(
      `Searches nest more than ${MAX_SEARCH_DEPTH} deep`,
    );
    // Lookahead and snapshots stay within the host's stack.
    expect(machine.peek()).toBeNull();
  });

  it("leaves recursion through f[x] unlimited", () => {
    expect(run("loop := () => loop[]; loop[]", 5000).status).toBe("limited");
  });
});

describe("call syntax", () => {
  it.each([
    ["f[]", ast.apply(ast.variable("f"), ast.tuple())],
    ["f[1, 2]", ast.apply(ast.variable("f"), ast.tuple(ast.integer(1), ast.integer(2)))],
    ["f[(1, 2)]", ast.apply(ast.variable("f"), ast.tuple(ast.integer(1), ast.integer(2)))],
    ["f[1,]", ast.apply(ast.variable("f"), ast.tuple(ast.integer(1)))],
    ["f(1)", ast.call(ast.variable("f"), ast.integer(1))],
    ["check<fails> { 1 }", ast.check("fails", ast.integer(1))],
  ])("parses %s", (source, expected) => {
    const shape = (value: unknown): unknown =>
      JSON.parse(
        JSON.stringify(value, (key, item: unknown) =>
          key === "source" ? undefined : typeof item === "bigint" ? String(item) : item,
        ),
      );
    expect(shape(parse(source))).toEqual(shape(expected));
  });

  it.each([
    ["check<maybe> { 1 }", "Expected an effect: succeeds, decides, fails or iterates."],
    ["check := 1; check", "Expected '<'."],
    ["check { 1 }", "Expected '<'."],
  ])("rejects %s", (source, message) => {
    expect(() => parse(source)).toThrow(message);
  });
});
