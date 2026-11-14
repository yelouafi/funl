import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string) {
  return new Machine(parse(source)).run();
}

describe("closed all searches", () => {
  it.each([
    ["all { 1 | 2 }", ["(1, 2)"]],
    ["all { 7 }", ["(7,)"]],
    ["all { fail }", ["()"]],
    ["all { 2 | fail | 2 | 1 }", ["(2, 2, 1)"]],
    ["all { x := (1 | 2 | 3); x > 1; x * 10 }", ["(20, 30)"]],
    ["all { x := (1 | 2); y := (10 | 20); (x, y) }", ["((1, 10), (1, 20), (2, 10), (2, 20))"]],
    ["all { x := (1 | 2); 42 }", ["(42, 42)"]],
    ["all { x := fail; 42 }", ["()"]],
    ["all { all { 1 | 2 } | all { fail } }", ["((1, 2), ())"]],
    ["answers := all { 1 | 2 }; answers[1]", ["2"]],
    ["x := (10 | 20); answers := all { 1 | 2 }; (x, answers)", ["(10, (1, 2))", "(20, (1, 2))"]],
    ["answers := all { 1 | 2 }; x := (10 | 20); (x, answers)", ["(10, (1, 2))", "(20, (1, 2))"]],
    ["(1, 3) = all { 1 | 2 }", []],
    ["all { 1 | 2 }; fail", []],
    ["all { exists x, y { y = x + 1; x = 4; y } }", ["(5,)"]],
    ["x := 99; all { x := (1 | 2); x }", ["(1, 2)"]],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(expected);
  });

  it("supports the manual AST API without source metadata", () => {
    const result = new Machine(ast.all(ast.choice(ast.integer(1), ast.integer(2)))).run();
    expect(result.answers.map((answer) => answer.text)).toEqual(["(1, 2)"]);
    expect(result.events.every((event) => event.source === null)).toBe(true);
  });

  it.each([
    "all { exists x { x + 1 } }",
    "all { 1 | exists x { x + 1 } | 2 }",
    "all { all { exists x { x + 1 } } }",
  ])("does not publish a partial tuple for %s", (source) => {
    const result = run(source);
    expect(result.status).toBe("stuck");
    expect(result.answers).toEqual([]);
    expect(
      result.events.some((event) => event.kind === "suspend" && event.message.includes("all")),
    ).toBe(true);
  });

  it("does not hide a later outer failure behind a stuck search", () => {
    expect(run("all { exists x { x + 1 } }; fail").status).toBe("complete");
    expect(run("all { exists x { x + 1 } }; fail").answers).toEqual([]);
  });

  it("keeps inner branches local and retains them for inspection", () => {
    const result = run("all { 1 | fail | 2 }");
    expect(result.snapshot.branches).toHaveLength(1);
    const inner = result.snapshot.branches[0]?.searches?.[0]?.snapshot;
    expect(inner?.branches.map((branch) => branch.status)).toEqual([
      "succeeded",
      "failed",
      "succeeded",
    ]);
    expect(result.events.filter((event) => event.kind === "fork")).toEqual([]);
    expect(result.events.some((event) => event.searchEvent?.kind === "fork")).toBe(true);
    expect(() => JSON.stringify(result.snapshot)).not.toThrow();
  });

  it("budgets nested execution and resumes without replaying search work", () => {
    const source = "all { all { x := (1 | 2); x * 10 } | all { 3 } }";
    const expected = run(source);
    const machine = new Machine(parse(source));
    const first = machine.run(10);
    expect(first.status).toBe("limited");
    expect(first.answers).toEqual([]);
    expect(first.events).toHaveLength(10);
    const rest = machine.run();
    expect([...first.events, ...rest.events]).toEqual(expected.events);
    expect(rest.snapshot).toEqual(expected.snapshot);
    expect(rest.answers).toEqual(expected.answers);
  });

  it("can interrupt a divergent inner search", () => {
    const machine = new Machine(parse("all { f := ((x: any) => x(x)); f(f) }"));
    expect(machine.run(40).status).toBe("limited");
    const next = machine.run(10);
    expect(next.status).toBe("limited");
    expect(next.snapshot.steps).toBe(50);
    expect(next.answers).toEqual([]);
  });

  it("freshens unknowns separately for each result, preserving aliases within a result", () => {
    const source = `answers := all { exists x { (x, x) | (x, x) } };
      exists a, b { answers = ((a, a), (b, b)); a = 1; b = 2; answers }`;
    expect(run(source).answers.map((answer) => answer.text)).toEqual(["((1, 1), (2, 2))"]);
    expect(run("answers := all { exists x { (x, x) } }; answers = ((1, 2),)").answers).toEqual([]);
  });

  it("moves returned closures and their captured bindings into the caller", () => {
    const result = run(`functions := all { x := (1 | 2); (ignored: any) => x };
      first := functions[0]; second := functions[1];
      a := first(); b := second(); (a, b)`);
    expect(result.answers.map((answer) => answer.text)).toEqual(["(1, 2)"]);
  });

  it("preserves sharing between a returned unknown and a closure capturing it", () => {
    const result = run(`answers := all { exists x { (x, ((ignored: any) => x)) } };
      exists value, f { answers = ((value, f),); value = 7; f() }`);
    expect(result.answers.map((answer) => answer.text)).toEqual(["7"]);
  });

  it("copies a closure that captures its own binding without looping", () => {
    const result = run(
      "functions := all { f := ((ignored: any) => f); f }; g := functions[0]; g()",
    );
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(["<function ignored>"]);
  });

  it("preserves source ranges on inner transitions", () => {
    const source = "all { x := (1 | 2); x * 10 }";
    const result = run(source);
    const calculation = result.events.find(
      (event) => event.searchEvent?.operation === "arithmetic",
    );
    expect(
      calculation?.source && source.slice(calculation.source.start, calculation.source.end),
    ).toBe("x * 10");
    expect(calculation?.searchEvent?.source).toEqual(calculation?.source);
  });
});
