import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import { printCore } from "./coreView.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string, budget = 2000) {
  return new Machine(parse(source)).run(budget);
}

describe("parameter patterns", () => {
  it.each([
    ["add := (a: any, b: any) => a + b; add(2, 3)", ["5"]],
    ["swap := (a: any, b: any) => (b, a); swap(1, 2)", ["(2, 1)"]],
    ["f := ((a: any, b: any), c: any) => (a, b, c); f((1, 2), 3)", ["(1, 2, 3)"]],
    ["f := (x: any) => x + 1; f(1)", ["2"]],
    ["f := (x: any,) => x + 1; f((4,))", ["5"]],
    ["f := () => 9; f()", ["9"]],
    // The argument is unified with the pattern: another shape fails the call.
    ["add := (a: any, b: any) => a + b; add[1, 2, 3]", []],
    ["add := (a: any, b: any) => a + b; add[7]", []],
    ["add := (a: any, b: any) => a + b; p := ((1, 2) | (3, 4)); add(p)", ["3", "7"]],
    // An unknown argument receives the pattern's shape, and its parts are filled in later.
    ["exists p { s := ((a: any, b: any) => a + b)(p); p = (1, 2); s }", ["3"]],
    ["exists p { first := (a: any, b: any) => a; x := first(p); p = (5, 6); x }", ["5"]],
  ] satisfies [string, string[]][])("runs %s", (source, answers) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(answers);
  });

  it("names the pattern and its parameters in the call", () => {
    const messages = run("add := (a: any, b: any) => a + b; add[2, 3]").events.map(
      (e) => e.message,
    );
    expect(messages.find((message) => message.startsWith("Call function"))).toMatch(
      /^Call function \(a, b\) => …: create parameters \?a#\d+, \?b#\d+\.$/,
    );
    const unit = run("f := () => 9; f[]").events.map((e) => e.message);
    expect(unit).toContain("Call function () => …: the argument must be ().");
  });

  it("parses patterns with their source", () => {
    const expression = parse("((lo: any, hi: any), n: any) => n");
    if (expression.kind !== "lambda") throw new Error("Expected a function");
    expect(ast.patternText(expression.parameter)).toBe("((lo, hi), n)");
    expect(expression.parameter.source).toEqual({ start: 0, end: 28 });
  });

  it("supports manual ASTs", () => {
    const add = ast.lambda(
      ast.tuplePattern("a", "b"),
      ast.arithmetic("+", ast.variable("a"), ast.variable("b")),
    );
    const result = new Machine(ast.apply(add, ast.tuple(ast.integer(2), ast.integer(5)))).run();
    expect(result.answers.map((answer) => answer.text)).toEqual(["7"]);
  });

  // Plain calls f[x] keep each call's work in this branch, where frames stack up;
  // f(x) runs each call in a check of its own (see machine.check.test.ts).
  const factorial = `fact := (n: any) => if (n = 0) then { 1 } else {
  m := n - 1;
  r := fact[m];
  n * r
};
fact[3]`;

  it("labels each call's work with the call, like a stack frame", () => {
    const machine = new Machine(parse(factorial));
    const frames = () => machine.snapshot().branches[0]?.work.map((task) => task.frame) ?? [];
    // Step until the innermost call, fact[1], is running: its parameter binding,
    // still part of the call site in fact[2], comes first.
    while (frames()[0] !== "fact[1]" && machine.step() !== null);
    // Innermost call first, as in a stack; one call may still have several tasks.
    expect([...new Set(frames())]).toEqual(["fact[1]", "fact[2]", "fact[3]"]);
    const root = machine.snapshot().branches[0];
    expect(root?.searches?.map((search) => search.frame)).toEqual(["fact[3]", "fact[2]"]);
  });

  it("labels each variable with the call that created it", () => {
    const result = new Machine(parse(factorial)).run(1000);
    const bindings = result.snapshot.branches[0]?.bindings ?? [];
    const framesOf = (name: string) =>
      bindings.filter((binding) => binding.name === name).map((binding) => binding.frame);
    // A parameter belongs to its own call, not to the caller that created the call.
    expect(framesOf("n")).toEqual(["fact[3]", "fact[2]", "fact[1]", "fact[0]"]);
    expect(framesOf("m")).toEqual(["fact[3]", "fact[2]", "fact[1]"]);
    expect(framesOf("fact")).toEqual([null]);
    // Pattern parameters too.
    const pair =
      run("add := (a: any, b: any) => a + b; add[1, 2]").snapshot.branches[0]?.bindings ?? [];
    expect(pair.filter((binding) => binding.name === "a").map((binding) => binding.frame)).toEqual([
      "add[1, 2]",
    ]);
  });

  it("prints a call with a tuple argument between the brackets", () => {
    const result = run("add := (a: any, b: any) => (a, b); add[1, 2]");
    const call = result.events.find((event) => event.message.startsWith("Call function"));
    expect(call).toBeDefined();
    expect(result.events.some((event) => event.frame === "add[1, 2]")).toBe(true);
    expect(result.events.some((event) => event.message.includes("add[1, 2]"))).toBe(true);
  });
});

// As in Essential Verse, a parameter is any term matched against the argument,
// and a name in it is an occurrence of a variable in scope.
describe("parameters as terms", () => {
  const answers = (source: string) => {
    const result = run(source);
    return [result.status, ...result.answers.map((answer) => answer.text)];
  };

  it.each([
    // A name is an occurrence: f's domain is the value of the outer x.
    ["x := 3; f := (x) => x + 1; f[3]", ["complete", "4"]],
    ["x := 3; f := (x) => x + 1; f[5]", ["complete"]],
    ["x := 3; f := x => 7; f[3] | f[4]", ["complete", "7"]],
    // The outer name may be declared after the function, anywhere in its block.
    ["f := (x) => 1; x := 2; f[2] | f[3]", ["complete", "1"]],
    // An occurrence inside a tuple, beside a binder.
    ["x := 3; f := (x, y: int) => y; f[3, 4] | f[4, 4]", ["complete", "4"]],
    // A name the parameter binds is in scope in the rest of it.
    ["f := (x: any, x) => x; f[3, 3] | f[3, 4]", ["complete", "3"]],
    // A choice: the argument must match one alternative.
    ["f := (1 | 2) => 77; f[1] | f[2] | f[3]", ["complete", "77", "77"]],
    ["f2 := (1 | 2) => 77; all{ y: int; f2[y]; y }", ["complete", "(1, 2)"]],
    // A sequence: x > 7 runs as it is, and the argument matches x: int.
    ["f := (x > 7; x: int) => x + 1; f[9]", ["complete", "10"]],
    ["f := (x > 7; x: int) => x + 1; f[5]", ["complete"]],
    // where: the condition runs after the match, and its names reach the body.
    ["f := (x: int where y := 2 * x) => y; f[3]", ["complete", "6"]],
    ["f := (x: int where x > 0) => x; f[3] | f[-1]", ["complete", "3"]],
    ["f := ((a: any, b: any) where a > b) => a; f[3, 1] | f[1, 3]", ["complete", "3"]],
    // As an expression, e1 where e2 is e1's value, once e2 holds.
    ["x := 1 | 2 where x > 1; x", ["complete", "2"]],
    ["(1 where 2 = 3) | 4", ["complete", "4"]],
    // any accepts every value and returns it.
    ["any[3] | any[(1, 2)] | any[(n: any) => n][5]", ["complete", "3", "(1, 2)", "5"]],
    ["f := (x: any) => x; f[(1, 2)]", ["complete", "(1, 2)"]],
    ["f := (:any) => 1; f[()]", ["complete", "1"]],
    ["exists u { v := any[u]; v = 4; u }", ["complete", "4"]],
    // _ matches anything and binds nothing (MWild).
    ["f := (_) => 1; f[(2, 3)]", ["complete", "1"]],
    ["f := (_, y: int) => y; f[(), 4] | f[5]", ["complete", "4"]],
    ["f := _ => 1; f[2]", ["complete", "1"]],
    // _: t is :t (DSWILD2): checked, nothing bound.
    ["f := (_: int) => 1; f[2] | f[()]", ["complete", "1"]],
    ["f := (_: any, y: int) => y; f[(), 3]", ["complete", "3"]],
    ["f := (y := _) => y; f[4]", ["complete", "4"]],
    // A choice of tuples matches either shape.
    ["f := ((_, _) | (_, _, _)) => 1; f[1, 2] | f[1, 2, 3] | f[1]", ["complete", "1", "1"]],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("leaves no exists for a name the match replaced", () => {
    const core = (source: string) => printCore(parse(source)).text;
    expect(core("(x: int | y: int) => 7")).toBe(
      "(('1: any) => {\n  (\n    {\n      exists x { x = int['1] }\n    }\n  |\n    {\n      exists y { y = int['1] }\n    }\n  );\n  7\n})",
    );
    // In a sequence, x' goes too: the block's binder no statement mentions.
    expect(core("(x > 7; x: int) => x")).not.toContain("x'");
    // :='s value includes where: x := ((1 | 2) where x > 1).
    expect(core("x := 1 | 2 where x > 1; x")).toBe(
      "exists x {\n  x = {\n    exists $1 {\n      $1 = (1 | 2);\n      x > 1;\n      $1\n    }\n  };\n  x\n}",
    );
    // _: any adds nothing; _: int is :int.
    expect(core("(_: any) => 1")).toBe("(('1: any) => 1)");
    expect(core("(_: int) => 1")).toBe("(('1: any) => {\n  int['1];\n  1\n})");
  });

  it("lowers x: any and :any to a plain pattern, with no call", () => {
    const core = (source: string) => printCore(parse(source)).text;
    expect(core("f := (x: any, :any) => x; 0")).toBe(
      "exists f {\n  f = ((x: any, '1: any) => x);\n  0\n}",
    );
    // An occurrence is an equation at the start of the body, part of the domain.
    expect(core("x := 3; f := (x) => 1; 0")).toBe(
      "exists x {\n  x = 3;\n  exists f {\n    f = (('1: any) => {\n      '1 = x;\n      1\n    });\n    0\n  }\n}",
    );
  });
});
