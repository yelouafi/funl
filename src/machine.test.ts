import { describe, expect, it } from "vite-plus/test";

import * as ast from "./ast.ts";
import type { Expression } from "./ast.ts";
import { constrainedSum, delayedFunctionChoice, reverseIndex, sharedChoice } from "./examples.ts";
import { parse } from "./parser.ts";
import { Machine } from "./machine.ts";

const x = ast.variable("x");
const y = ast.variable("y");
const f = ast.variable("f");

function expectAnswers(program: Expression, expected: readonly string[]): void {
  const result = new Machine(program).run();
  expect(result.status).toBe("complete");
  expect(result.answers.map((answer) => answer.text)).toEqual(expected);
}

describe("choice and branch isolation", () => {
  it("shares each choice across all occurrences of its variable", () => {
    expectAnswers(sharedChoice, ["(1, 1)", "(2, 2)"]);
  });

  it("preserves nested-loop order and duplicate results", () => {
    const program = ast.letIn(
      "x",
      ast.choice(ast.integer(1), ast.integer(1)),
      ast.letIn("y", ast.choice(ast.integer(10), ast.integer(20)), ast.tuple(x, y)),
    );
    expectAnswers(program, ["(1, 10)", "(1, 20)", "(1, 10)", "(1, 20)"]);
  });

  it("keeps branch bindings local even when an earlier alternative fails", () => {
    const program = ast.exists(
      "x",
      ast.sequence(
        ast.choice(
          ast.sequence(ast.equal(x, ast.integer(1)), ast.fail),
          ast.equal(x, ast.integer(2)),
        ),
        x,
      ),
    );
    expectAnswers(program, ["2"]);
  });

  it("retains the multiplicity and failure of unused bindings", () => {
    expectAnswers(ast.letIn("x", ast.choice(ast.integer(1), ast.integer(2)), ast.integer(42)), [
      "42",
      "42",
    ]);
    expectAnswers(ast.letIn("x", ast.fail, ast.integer(42)), []);
  });

  it("lets a later choice overtake a call whose function is unknown, as Essential Verse", () => {
    // A stuck call is choice-free (Verse measured K2): b's choice splits first.
    const result = new Machine(delayedFunctionChoice).run();
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual([
      "(1, 10)",
      "(2, 10)",
      "(1, 20)",
      "(2, 20)",
    ]);
    // The choice never waits for the call.
    expect(
      result.events.some((event) => event.kind === "suspend" && event.operation === "choose"),
    ).toBe(false);
  });
});

describe("unification", () => {
  it("unifies partially known tuples in both directions", () => {
    expectAnswers(
      ast.exists(
        ["x", "y"],
        ast.sequence(
          ast.equal(ast.tuple(x, ast.integer(3)), ast.tuple(ast.integer(2), y)),
          ast.tuple(x, y),
        ),
      ),
      ["(2, 3)"],
    );
  });

  it("propagates a later binding through aliases and existing tuples", () => {
    const pair = ast.variable("pair");
    expectAnswers(
      ast.exists(
        ["x", "y", "pair"],
        ast.sequence(
          ast.equal(x, y),
          ast.equal(pair, ast.tuple(x, y)),
          ast.equal(y, ast.integer(9)),
          pair,
        ),
      ),
      ["(9, 9)"],
    );
  });

  it("rejects contradictory integers and incompatible tuple shapes", () => {
    expectAnswers(
      ast.exists("x", ast.sequence(ast.equal(x, ast.integer(3)), ast.equal(x, ast.integer(4)), x)),
      [],
    );
    expectAnswers(ast.equal(ast.tuple(ast.integer(1)), ast.tuple()), []);
    expectAnswers(ast.equal(ast.integer(1), ast.tuple()), []);
  });

  // Essential Verse has no occurs check: `x = (x, 1)` is an equation no rule
  // reduces (measured: `x:any; x = (x, 1); 5` is stuck), until x gets a value
  // elsewhere (`x = (x, 1); x = (1, 1)` fails).
  it("holds a tuple cycle, including one through aliases, until the unknown is known", () => {
    for (const program of [
      ast.exists("x", ast.equal(x, ast.tuple(ast.integer(1), x))),
      ast.exists(
        ["x", "y"],
        ast.sequence(ast.equal(x, y), ast.equal(y, ast.tuple(ast.integer(1), x)), y),
      ),
    ]) {
      const result = new Machine(program).run();
      expect(result.status).toBe("stuck");
      expect(result.answers).toEqual([]);
      expect(result.events.some((event) => event.message.includes("contains itself"))).toBe(true);
    }
    const known = ast.exists(
      "x",
      ast.sequence(
        ast.equal(x, ast.tuple(x, ast.integer(1))),
        ast.equal(x, ast.tuple(ast.integer(1), ast.integer(1))),
      ),
    );
    expect(new Machine(known).run()).toMatchObject({ status: "complete", answers: [] });
  });

  it("holds reflexive equality at once, as Essential Verse's EqVal does", () => {
    const program = ast.exists("x", ast.sequence(ast.equal(x, x), ast.equal(x, ast.integer(5)), x));
    expectAnswers(program, ["5"]);
    // Measured R1: `x:any; x = x; 5` gives 5 (the VC paper waits instead).
    expect(new Machine(ast.exists("x", ast.equal(x, x))).run().status).toBe("complete");
  });

  it("keeps the equality of two different functions unsupported", () => {
    // f = f holds at once; f, now the identity, is not compared with another function.
    const g = ast.variable("g");
    const program = ast.exists(
      ["f", "g"],
      ast.sequence(
        ast.equal(f, f),
        ast.equal(f, ast.lambda("x", x)),
        ast.equal(g, ast.lambda("y", ast.variable("y"))),
        ast.equal(f, g),
        ast.integer(1),
      ),
    );
    const result = new Machine(program).run();
    expect(result.status).toBe("stuck");
    expect(result.answers).toEqual([]);
    expect(
      result.snapshot.branches
        .flatMap((branch) => branch.work)
        .some((work) => work.waiting?.reason === "unsupported"),
    ).toBe(true);
    // The same function, reached through two names, equals itself.
    expect(
      new Machine(
        ast.exists(
          ["f", "g"],
          ast.sequence(
            ast.equal(f, ast.lambda("x", x)),
            ast.equal(g, f),
            ast.equal(f, g),
            ast.integer(1),
          ),
        ),
      ).run().status,
    ).toBe("complete");
  });
});

describe("suspension and primitives", () => {
  it("copies suspended work into choices and checks an already constrained output", () => {
    const result = new Machine(constrainedSum).run();
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(["(2, 10, 12)"]);
    expect(
      result.events.some((event) => event.kind === "suspend" && event.operation === "arithmetic"),
    ).toBe(true);
    expect(
      result.events.filter((event) => event.resumed && event.operation === "arithmetic"),
    ).toHaveLength(3);
    expect(result.snapshot.branches.map((branch) => branch.status)).toEqual([
      "failed",
      "succeeded",
      "failed",
    ]);
  });

  it("wakes an operation when a later equation supplies its input", () => {
    expectAnswers(
      ast.exists(
        ["x", "y"],
        ast.sequence(
          ast.equal(y, ast.arithmetic("+", x, ast.integer(1))),
          ast.equal(x, ast.integer(7)),
          y,
        ),
      ),
      ["8"],
    );
  });

  it("resuspends on an alias and wakes when the alias receives a value", () => {
    expectAnswers(
      ast.exists(
        ["x", "y"],
        ast.sequence(
          ast.arithmetic("+", x, ast.integer(1)),
          ast.equal(x, y),
          ast.equal(y, ast.integer(7)),
          x,
        ),
      ),
      ["7"],
    );
  });

  it("filters choices with a comparison that starts suspended", () => {
    expectAnswers(
      ast.exists(
        "x",
        ast.sequence(
          ast.compare(">", x, ast.integer(1)),
          ast.equal(x, ast.choice(ast.integer(1), ast.choice(ast.integer(2), ast.integer(3)))),
          x,
        ),
      ),
      ["2", "3"],
    );
  });

  it("does not invert arithmetic or treat an available output as completion", () => {
    const inverse = ast.exists(
      "x",
      ast.sequence(ast.equal(ast.integer(8), ast.arithmetic("+", x, ast.integer(1))), x),
    );
    const unused = ast.exists(
      "x",
      ast.sequence(ast.arithmetic("+", x, ast.integer(1)), ast.integer(42)),
    );
    for (const program of [inverse, unused]) {
      const result = new Machine(program).run();
      expect(result.status).toBe("stuck");
      expect(result.answers).toEqual([]);
    }
  });

  it("allows explicit failure to eliminate a branch with suspended work", () => {
    expectAnswers(ast.exists("f", ast.sequence(ast.apply(f, ast.integer(0)), ast.fail)), []);
  });

  it.each([
    ["+", 7n, 4n, "11"],
    ["-", 4n, 7n, "-3"],
    ["*", 9007199254740993n, 2n, "18014398509481986"],
  ] satisfies [ast.ArithmeticOperator, bigint, bigint, string][])(
    "evaluates %s with exact integers",
    (operator, left, right, expected) => {
      expectAnswers(ast.arithmetic(operator, ast.integer(left), ast.integer(right)), [expected]);
    },
  );

  it.each([
    ["<", 1, 2, ["1"]],
    ["<", 2, 2, []],
    ["<=", 2, 2, ["2"]],
    ["<=", 3, 2, []],
    [">", 3, 2, ["3"]],
    [">", 2, 2, []],
    [">=", 2, 2, ["2"]],
    [">=", 1, 2, []],
  ] satisfies [ast.ComparisonOperator, number, number, string[]][])(
    "comparison %s on %s and %s produces %j",
    (operator, left, right, expected) => {
      expectAnswers(ast.compare(operator, ast.integer(left), ast.integer(right)), expected);
    },
  );

  it("reports unsupported operand types as stuck instead of a host exception or failure", () => {
    const result = new Machine(ast.arithmetic("+", ast.tuple(), ast.integer(1))).run();
    expect(result.status).toBe("stuck");
    expect(result.answers).toEqual([]);
  });
});

describe("functions and tuple application", () => {
  it("lets a function determine an unknown argument", () => {
    const parameter = ast.variable("parameter");
    const functionValue = ast.lambda(
      "parameter",
      ast.sequence(ast.equal(parameter, ast.integer(7)), parameter),
    );
    expectAnswers(ast.exists("x", ast.sequence(ast.apply(functionValue, x), x)), ["7"]);
  });

  it("constrains an input through the result of a tuple projection", () => {
    const p = ast.variable("p");
    const a = ast.variable("a");
    const b = ast.variable("b");
    const first = ast.lambda(
      "p",
      ast.exists(["a", "b"], ast.sequence(ast.equal(p, ast.tuple(a, b)), a)),
    );
    expectAnswers(
      ast.exists(
        "x",
        ast.sequence(ast.equal(ast.integer(7), ast.apply(first, ast.tuple(x, ast.integer(9)))), x),
      ),
      ["7"],
    );
  });

  it("captures lexical scope rather than a later shadowing binding", () => {
    expectAnswers(
      ast.letIn(
        "x",
        ast.integer(7),
        ast.letIn(
          "f",
          ast.lambda("ignored", x),
          ast.letIn("x", ast.integer(99), ast.apply(f, ast.integer(0))),
        ),
      ),
      ["7"],
    );
  });

  it("allocates fresh parameters and local variables on every call", () => {
    const a = ast.variable("a");
    const b = ast.variable("b");
    const local = ast.variable("local");
    const identity = ast.lambda("x", ast.exists("local", ast.sequence(ast.equal(local, x), local)));
    expectAnswers(
      ast.letIn(
        "f",
        identity,
        ast.exists(
          ["a", "b"],
          ast.sequence(
            ast.equal(a, ast.apply(f, ast.integer(1))),
            ast.equal(b, ast.apply(f, ast.integer(2))),
            ast.tuple(a, b),
          ),
        ),
      ),
      ["(1, 2)"],
    );
  });

  it("supports higher-order application", () => {
    const use = ast.lambda("f", ast.apply(f, ast.integer(5)));
    const increment = ast.lambda("x", ast.arithmetic("+", x, ast.integer(1)));
    expectAnswers(ast.apply(use, increment), ["6"]);
  });

  it("resolves a captured unknown using the current branch's store", () => {
    expectAnswers(
      ast.exists(
        "x",
        ast.letIn(
          "f",
          ast.lambda("ignored", x),
          ast.sequence(
            ast.equal(x, ast.choice(ast.integer(1), ast.integer(2))),
            ast.apply(f, ast.integer(0)),
          ),
        ),
      ),
      ["1", "2"],
    );
  });

  it("enumerates matching indices when the index is unknown", () => {
    expectAnswers(reverseIndex, ["0", "2"]);
  });

  it("handles known indices, empty tuples, and out-of-range big integers", () => {
    const items = ast.tuple(ast.integer(10), ast.integer(20));
    expectAnswers(ast.apply(items, ast.integer(1)), ["20"]);
    expectAnswers(ast.apply(items, ast.integer(-1)), []);
    expectAnswers(ast.apply(items, ast.integer(9007199254740993n)), []);
    expectAnswers(ast.exists("x", ast.apply(ast.tuple(), x)), []);
  });
});

describe("inspection and bounded execution", () => {
  it("reports residual unknown values separately from suspended operations", () => {
    const result = new Machine(ast.exists("x", ast.tuple(x, x))).run();
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(["(?x#1, ?x#1)"]);
  });

  it("does not run a later alternative behind an unresolved earlier one", () => {
    // Head-first, as Essential Verse's iter ALL (measured: 42 is never reduced).
    const stuck = ast.exists("x", ast.arithmetic("+", x, ast.integer(1)));
    const result = new Machine(
      ast.choice(ast.integer(1), ast.choice(stuck, ast.integer(42))),
    ).run();
    expect(result.status).toBe("stuck");
    expect(result.answers.map((answer) => answer.text)).toEqual(["1"]);
    expect(result.snapshot.branches.map((branch) => branch.status)).toEqual([
      "succeeded",
      "stuck",
      "running",
    ]);
  });

  it("supports single stepping and detached inspection snapshots", () => {
    const machine = new Machine(constrainedSum);
    const before = machine.snapshot();
    expect(machine.step()?.step).toBe(1);
    expect(before.steps).toBe(0);
    expect(before.branches[0]?.work[0]?.description).toMatch(
      /^exists x \{ exists y \{ exists total \{ .*… → program result$/,
    );
    const result = machine.run();
    expect(result.answers.map((answer) => answer.text)).toEqual(["(2, 10, 12)"]);
    expect(machine.step()).toBeNull();
    expect(before.branches[0]?.bindings).toHaveLength(1);
  });

  it("resumes from an exhausted budget without losing work", () => {
    const machine = new Machine(constrainedSum);
    expect(machine.run(3).status).toBe("limited");
    const result = machine.run();
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(["(2, 10, 12)"]);
  });

  it("bounds self-application without consuming the JavaScript call stack", () => {
    const self = ast.lambda("x", ast.apply(x, x));
    const result = new Machine(ast.apply(self, self)).run(200);
    expect(result.status).toBe("limited");
    expect(result.events).toHaveLength(200);
    expect(result.answers).toEqual([]);
  });

  it("does not share mutable execution state between machines using the same AST", () => {
    expectAnswers(constrainedSum, ["(2, 10, 12)"]);
    expectAnswers(constrainedSum, ["(2, 10, 12)"]);
  });

  it("rejects invalid names, integer literals, and step budgets at the API boundary", () => {
    expect(() => new Machine(x)).toThrow("Unbound variable");
    expect(() => new Machine(ast.lambda("y", x))).toThrow("Unbound variable");
    expect(() => ast.integer(0.5)).toThrow("safe integers");
    expect(() => ast.integer(Number.MAX_SAFE_INTEGER + 1)).toThrow("safe integers");
    expect(() => new Machine(ast.integer(1)).run(-1)).toThrow("step budget");
    expect(new Machine(ast.integer(1)).run(0).status).toBe("limited");
  });
});

describe("task descriptions", () => {
  /** Descriptions of the visible pending tasks after each transition. */
  function pendingAfterEachStep(source: string): string[][] {
    const machine = new Machine(parse(source));
    const states: string[][] = [];
    do {
      const branch = machine.snapshot().branches[0];
      states.push(
        branch?.work.filter((task) => !task.internal).map((task) => task.description) ?? [],
      );
    } while (machine.step() !== null);
    return states;
  }

  it("shows each task's code and destination, so expansion is visible", () => {
    expect(pendingAfterEachStep("x := 7; x + 1").slice(0, 4)).toEqual([
      ["exists x { x = 7; x + 1 } → program result"],
      ["x = 7; x + 1 → program result"],
      ["x = 7 → unused result", "x + 1 → program result"],
      ["7 → ?x#1", "x + 1 → program result"],
    ]);
  });

  it("names a bound destination instead of showing only its value", () => {
    const states = pendingAfterEachStep("x := 1; x = 2; x");
    expect(states.flat()).toContain("2 → x (is 1)");
  });

  it("lists fork alternatives and shows tuple lookups as indexing", () => {
    const choice = pendingAfterEachStep("x := (1 | 2 | 3); x").flat();
    expect(choice).toContain("Fork: 1 | (2 | 3)");
    const lookup = pendingAfterEachStep("exists i { 10 = (10, 20, 10)[i]; i }").flat();
    expect(lookup).toContain("(10, 20, 10)[?i#1] → 10");
    expect(lookup).toContain("Fork: ?i#1 = 0 | ?i#1 = 1 | ?i#1 = 2");
  });

  it("records the step that created each task", () => {
    const machine = new Machine(parse("x := (1 | 2); x"));
    expect(machine.snapshot().branches[0]?.work.map((task) => task.created)).toEqual([0]);
    machine.run(4);
    const fork = machine.peek();
    expect(fork?.kind).toBe("fork");
    machine.step();
    // Children copy inherited work and receive the alternative's tasks at the fork step.
    const child = machine.snapshot().branches[0];
    expect(child?.work.map((task) => task.created)).toContain(fork?.step);
    expect(Math.max(...(child?.work.map((task) => task.created) ?? []))).toBe(fork?.step);
  });

  it("words trace messages in terms of the code each transition worked on", () => {
    const messages = new Machine(parse("x := 7; x + 1")).run().events.map((event) => event.message);
    expect(messages).toEqual([
      "Create unknown ?x#1 for x.",
      "Sequence: run x = 7 (value unused), then x + 1.",
      "Equation x = 7: evaluate 7 into x.",
      "Value 7 must match ?x#1.",
      "Bind ?x#1 to 7.",
      "Record unused result from 7.",
      "Resolve names in x + 1.",
      "Calculate 7 + 1 = 8.",
      "Record program result from 8.",
      "Branch succeeds with 8.",
    ]);
    const failed = new Machine(parse("x := 1; x = 2; x")).run().events.at(-1);
    expect(failed?.message).toBe("x (is 1) does not match 2.");
  });
});
