import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string, budget = 1000) {
  return new Machine(parse(source)).run(budget);
}

describe("one searches", () => {
  it.each([
    ["one { 1 | 2 }", ["1"]],
    ["one { fail | 7 | 8 }", ["7"]],
    ["one { fail | fail }", []],
    ["one { x := (1 | 2 | 3); x > 1; x }", ["2"]],
    ["x := one { 1 | 2 }; x = 2; x", []],
    ["2 = one { 1 | 2 }", []],
    ["all { one { 1 | 2 } | one { fail } | 3 }", ["(1, 3)"]],
    ["one { all { 1 | 2 } | 3 }", ["(1, 2)"]],
    ["one { one { fail | 4 } | 5 }", ["4"]],
    ["x := (1 | 2); y := one { 10 | 20 }; (x, y)", ["(1, 10)", "(2, 10)"]],
    ["exists x { a := one { (x = 1; 10) | 99 }; x = 2; a }", ["99"]],
    ["exists x { a := one { (x = 1; 10) | 99 }; x = 1; a }", ["10"]],
    ["exists x { a := one { y := x; y = 1; 10 }; x = 2; a }", []],
    ["exists x { a := one { one { x + 1 } }; x = 4; a }", ["5"]],
    ["exists x { a := one { x | 2 }; a = 7; x }", ["7"]],
    ["a := one { exists x { (x, x) } }; a = (1, 2); a", []],
    ["a := one { exists x { (x, x) } }; a = (7, 7); a", ["(7, 7)"]],
    ["f := one { x := 5; (n: any) => x + n }; f(2)", ["7"]],
    ["exists x { f := one { (ignored: any) => x }; x = 8; f() }", ["8"]],
    ["one { exists i { x := (10, 20, 30)[i]; x > 10; (i, x) } }", ["(1, 20)"]],
  ] satisfies [string, string[]][])("runs %s", (source, answers) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(answers);
  });

  it("holds a later choice back while it waits, as Essential Verse's iter IF", () => {
    // x is the one's outer unknown: the one waits for it, and the choice
    // that would give it waits for the one. Verse measured: stuck.
    expect(run("exists x { a := one { (x = 1; 10) | 99 }; x = (1 | 2); (x, a) }").status).toBe(
      "stuck",
    );
  });

  it("supports manual ASTs and preserves discarded pending tasks", () => {
    const result = new Machine(ast.one(ast.choice(ast.integer(1), ast.integer(2)))).run();
    expect(result.answers.map((answer) => answer.text)).toEqual(["1"]);
    const search = result.snapshot.branches[0]?.searches?.[0];
    expect(search?.kind).toBe("one");
    expect(search?.snapshot.branches.map((branch) => branch.status)).toEqual([
      "succeeded",
      "pruned",
    ]);
    expect(search?.snapshot.branches[1]?.work[0]?.description).toContain("2");
    expect(search?.snapshot.nextStep).toBeNull();
    expect(result.events.some((event) => event.kind === "commit")).toBe(true);
  });

  it("keeps failed alternatives distinct from pruned alternatives", () => {
    const result = run("one { x := (1 | 2 | 3); x > 1; x }");
    expect(
      result.snapshot.branches[0]?.searches?.[0]?.snapshot.branches.map((b) => b.status),
    ).toEqual(["failed", "succeeded", "pruned"]);
  });

  it.each([
    "one { 42 | (exists x { x + 1 }) }",
    "loop := ((ignored: any) => loop()); one { 42 | loop() }",
  ])("never executes a discarded alternative: %s", (source) => {
    const result = run(source, 100);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(["42"]);
    expect(result.events.some((event) => event.searchEvent?.branchId === "root.1")).toBe(false);
  });

  it.each([
    "exists x { one { (x = 1; 10) | 99 } }",
    "loop := ((ignored: any) => loop()); exists x { one { (x = 1; 10) | loop() } }",
  ])("does not overtake a suspended earlier alternative: %s", (source) => {
    const result = run(source, 100);
    expect(result.status).toBe("stuck");
    expect(result.answers).toEqual([]);
    expect(
      result.snapshot.branches[0]?.searches?.[0]?.snapshot.branches.map((b) => b.status),
    ).toEqual(["stuck", "running"]);
  });

  it("yields to outer work even when the fallback diverges", () => {
    const result = run(
      "loop := ((ignored: any) => loop()); exists x { a := one { (x = 1; 10) | loop() }; x = 1; a }",
    );
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(["10"]);
  });

  it("does not treat a step limit as failure and resumes the same search", () => {
    const machine = new Machine(parse("one { x := (1 | 2); x > 1; x }"));
    expect(machine.run(5).status).toBe("limited");
    const result = machine.run();
    expect(result.answers.map((answer) => answer.text)).toEqual(["2"]);
    const divergent = run("loop := ((ignored: any) => loop()); one { loop() | 42 }", 100);
    expect(divergent.status).toBe("limited");
    expect(divergent.answers).toEqual([]);
    expect(divergent.snapshot.branches[0]?.searches?.[0]?.snapshot.branches[1]?.status).toBe(
      "running",
    );
  });

  it("peeks across commitment without pruning the live search", () => {
    const machine = new Machine(parse("one { 1 | 2 }"));
    while (machine.peek()?.kind !== "commit") {
      if (machine.step() === null) throw new Error("Expected a commitment");
    }
    const before = machine.snapshot();
    const next = machine.peek();
    expect(machine.snapshot()).toEqual(before);
    expect(before.branches[0]?.searches?.[0]?.snapshot.branches[1]?.status).toBe("running");
    expect(machine.step()).toEqual(next);
    expect(machine.snapshot().branches[0]?.searches?.[0]?.snapshot.branches[1]?.status).toBe(
      "pruned",
    );
  });
});
