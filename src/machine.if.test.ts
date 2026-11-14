import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string, budget = 1000) {
  return new Machine(parse(source)).run(budget);
}

describe("if", () => {
  it.each([
    ["if (1 = 1) then { 10 } else { 20 }", ["10"]],
    ["x := 7; if (x = 0) then { 10 } else { 20 }", ["20"]],
    ["exists x { a := if (x = 0) then { 10 } else { 20 }; x = 7; a }", ["20"]],
    ["exists x { a := if (x = 0) then { 10 } else { 20 }; x = 0; a }", ["10"]],
    // The selected body keeps all of its results.
    ["if (1 = 1) then { 10 | 20 } else { 99 }", ["10", "20"]],
    // A failing then body does not fall back to else.
    ["if (1 = 1) then { fail } else { 99 }", []],
    ["if (fail) then { 1 } else { 2 | 3 }", ["2", "3"]],
    // The condition backtracks internally, then commits to its first success.
    ["if (y := (1 | 2 | 3); y > 1) then { y * 10 } else { 0 }", ["20"]],
    ["if (y := (1 | 2); y > 5) then { y } else { 0 }", ["0"]],
    // Declarations later in the condition's sequence also scope over then.
    ["x := 4; if (x > 1; y := x + 1) then { (x, y) } else { 0 }", ["(4, 5)"]],
    // A condition variable may stay unknown and be constrained later.
    ["if (exists z { z }) then { 5 } else { 6 }", ["5"]],
    // The common shape: a final declaration names what the condition found.
    [
      "xs := (3, 8, 9); if (i := (0 | 1 | 2); y := xs[i]; y > 5) then { (i, y) } else { 0 }",
      ["(1, 8)"],
    ],
    // Each outer alternative decides separately.
    ["x := (0 | 1); if (x = 0) then { 10 } else { 20 }", ["10", "20"]],
    ["if (if (1 = 2) then { 1 } else { fail }) then { 1 } else { 2 }", ["2"]],
    ["all { if (1 = 1) then { 1 | 2 } else { 3 } }", ["(1, 2)"]],
  ] satisfies [string, string[]][])("runs %s", (source, answers) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(answers);
  });

  it.each([
    // Variables the condition linked stay linked in then.
    ["if (exists x, y { x = y; 1 }) then { x = 1; y = 2; (x, y) } else { 0 }", []],
    ["if (exists x, y { x = y; 1 }) then { x = 1; (x, y) } else { 0 }", ["(1, 1)"]],
    // Sharing through a tuple: x holds y's cell, not a copy of it.
    ["if (exists x, y { x = (y, 1); 1 }) then { y = 5; x } else { 0 }", ["(5, 1)"]],
    // Sharing through a closure capture.
    ["if (exists f, y { f = ((u: any) => y); 1 }) then { y = 3; f(()) } else { 0 }", ["3"]],
  ] satisfies [string, string[]][])(
    "keeps sharing between condition variables: %s",
    (source, answers) => {
      const result = run(source);
      expect(result.status).toBe("complete");
      expect(result.answers.map((answer) => answer.text)).toEqual(answers);
    },
  );

  it("gives each condition variable exactly one cell", () => {
    const result = run("if (exists x, y { x = (1, 2); y = x; 1 }) then { (x, y) } else { 0 }");
    expect(result.answers.map((answer) => answer.text)).toEqual(["((1, 2), (1, 2))"]);
    const names = result.snapshot.branches[0]?.bindings.map((binding) => binding.name) ?? [];
    expect(names.filter((name) => name === "x" || name === "y")).toEqual(["x", "y"]);
  });

  it("waits for an outer input instead of taking else", () => {
    const result = run("exists x { if (x = 0) then { 10 } else { 20 } }");
    expect(result.status).toBe("stuck");
    expect(result.snapshot.branches[0]?.work[0]?.waiting?.message).toBe(
      "if waits: its condition is unresolved.",
    );
  });

  it("orders choices in a selected body after earlier choices", () => {
    const result = run("a := if (1 = 1) then { 1 | 2 } else { 0 }; b := (10 | 20); (a, b)");
    expect(result.answers.map((answer) => answer.text)).toEqual([
      "(1, 10)",
      "(1, 20)",
      "(2, 10)",
      "(2, 20)",
    ]);
  });

  it("keeps the condition as an inspectable search and records its decision", () => {
    const result = run("if (y := (1 | 2 | 3); y > 1) then { y * 10 } else { 0 }");
    const search = result.snapshot.branches[0]?.searches?.[0];
    expect(search?.kind).toBe("if");
    expect(search?.snapshot.branches.map((branch) => branch.status)).toEqual([
      "failed",
      "succeeded",
      "pruned",
    ]);
    const messages = result.events.map((event) => event.message);
    expect(messages).toContain("if: check the condition y = (1 | (2 | 3)); y > 1, declaring y.");
    const decision = result.events.find((event) => event.kind === "commit");
    expect(decision?.message).toBe("Condition holds with y = 2, so if runs then: y * 10.");
    // Each condition variable becomes one cell of the enclosing branch.
    const names = result.snapshot.branches[0]?.bindings.map((binding) => binding.name);
    expect(names?.filter((name) => name === "y")).toEqual(["y"]);
    // No thunk or call appears: the then body runs directly in the branch.
    expect(result.events.some((event) => event.operation === "apply")).toBe(false);
  });

  it("records taking else", () => {
    const result = run("x := 7; if (x = 0) then { 10 } else { 20 }");
    const decision = result.events.find((event) => event.kind === "commit");
    expect(decision?.message).toBe("Condition fails, so if runs else: 20.");
  });

  it.each([
    ["if (y := (fail | 4)) then { y + 1 } else { 0 }", ["5"]],
    ["if (y := (fail | 4);) then { y + 1 } else { 0 }", ["5"]],
  ] satisfies [string, string[]][])(
    "lets a condition end with a declaration: %s",
    (source, answers) => {
      expect(run(source).answers.map((answer) => answer.text)).toEqual(answers);
    },
  );

  it.each([
    ["if (1 = 1) then 1 else { 2 }", "Expected '{'."],
    ["if (1 = 1) then { 1 }", "Expected 'else'."],
    ["if 1 = 1 then { 1 } else { 2 }", "Expected '('."],
  ])("rejects %s", (source, message) => {
    expect(() => parse(source)).toThrow(message);
  });

  it("keeps condition variables out of else", () => {
    expect(() => parseAndValidate("if (y := 1; y > 5) then { y } else { y }")).toThrow(
      "Unbound variable: y",
    );
  });

  it("rejects a condition variable declared twice", () => {
    expect(() => parse("if (y := 1; y := 2) then { y } else { 0 }")).toThrow(
      "y is already declared in this block.",
    );
  });

  it("scopes a condition variable over the whole condition, as a block", () => {
    // The condition's y, declared after its use, shadows the outer one.
    const result = run("y := 1; if (y > 0; y := 2) then { y } else { 0 }");
    expect(result.answers.map((answer) => answer.text)).toEqual(["2"]);
  });

  it("supports manual ASTs", () => {
    const y = ast.variable("y");
    const program = ast.conditional(
      ast.exists(
        "y",
        ast.sequence(ast.equal(y, ast.integer(3)), ast.compare(">", y, ast.integer(1))),
      ),
      ast.arithmetic("+", y, ast.integer(1)),
      ast.integer(0),
    );
    expect(new Machine(program).run().answers.map((answer) => answer.text)).toEqual(["4"]);
  });
});

function parseAndValidate(source: string): Machine {
  return new Machine(parse(source));
}
