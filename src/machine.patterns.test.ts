import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string, budget = 2000) {
  return new Machine(parse(source)).run(budget);
}

describe("parameter patterns", () => {
  it.each([
    ["add := (a, b) => a + b; add(2, 3)", ["5"]],
    ["swap := (a, b) => (b, a); swap(1, 2)", ["(2, 1)"]],
    ["f := ((a, b), c) => (a, b, c); f((1, 2), 3)", ["(1, 2, 3)"]],
    ["f := (x) => x + 1; f(1)", ["2"]],
    ["f := (x,) => x + 1; f((4,))", ["5"]],
    ["f := () => 9; f()", ["9"]],
    // The argument is unified with the pattern: another shape fails the call.
    ["add := (a, b) => a + b; add[1, 2, 3]", []],
    ["add := (a, b) => a + b; add[7]", []],
    ["add := (a, b) => a + b; p := ((1, 2) | (3, 4)); add(p)", ["3", "7"]],
    // An unknown argument receives the pattern's shape, and its parts are filled in later.
    ["exists p { s := ((a, b) => a + b)(p); p = (1, 2); s }", ["3"]],
    ["exists p { first := (a, b) => a; x := first(p); p = (5, 6); x }", ["5"]],
  ] satisfies [string, string[]][])("runs %s", (source, answers) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(answers);
  });

  it("names the pattern and its parameters in the call", () => {
    const messages = run("add := (a, b) => a + b; add[2, 3]").events.map((e) => e.message);
    expect(messages.find((message) => message.startsWith("Call function"))).toMatch(
      /^Call function \(a, b\) => …: create parameters \?a#\d+, \?b#\d+\.$/,
    );
    const unit = run("f := () => 9; f[]").events.map((e) => e.message);
    expect(unit).toContain("Call function () => …: the argument must be ().");
  });

  it("parses patterns with their source", () => {
    const expression = parse("((lo, hi), n) => n");
    if (expression.kind !== "lambda") throw new Error("Expected a function");
    expect(ast.patternText(expression.parameter)).toBe("((lo, hi), n)");
    expect(expression.parameter.source).toEqual({ start: 0, end: 13 });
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
  const factorial = `fact := n => if (n = 0) then { 1 } else {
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
    const pair = run("add := (a, b) => a + b; add[1, 2]").snapshot.branches[0]?.bindings ?? [];
    expect(pair.filter((binding) => binding.name === "a").map((binding) => binding.frame)).toEqual([
      "add[1, 2]",
    ]);
  });

  it("prints a call with a tuple argument between the brackets", () => {
    const result = run("add := (a, b) => (a, b); add[1, 2]");
    const call = result.events.find((event) => event.message.startsWith("Call function"));
    expect(call).toBeDefined();
    expect(result.events.some((event) => event.frame === "add[1, 2]")).toBe(true);
    expect(result.events.some((event) => event.message.includes("add[1, 2]"))).toBe(true);
  });
});
