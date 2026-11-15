import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string, budget = 1000) {
  return new Machine(parse(source)).run(budget);
}

describe("for", () => {
  it.each([
    // The examples of the VC paper, §2.6.
    ["for (x := (2 | 3 | 5)) { x + 1 }", ["(3, 4, 6)"]],
    // A failing condition alternative filters.
    ["for (x := (2 | 3 | 5); x > 2) { x + 1 }", ["(4, 6)"]],
    // Nested iteration needs nothing special.
    ["for (x := (10 | 20); y := (1 | 2 | 3)) { x + y }", ["(11, 12, 13, 21, 22, 23)"]],
    // Map, not flatMap: a body with two results gives one tuple per combination.
    ["for (x := (10 | 20)) { x | x + 1 }", ["(10, 20)", "(10, 21)", "(11, 20)", "(11, 21)"]],
    // Iterating over a tuple's indices, without stating its bounds.
    ["xs := (3, 8, 9); for (exists i, x { x = xs[i] }) { x + i }", ["(3, 9, 11)"]],
    ["xs := (3, 8, 9); for (exists i { x := xs[i]; x > 4 }) { (i, x) }", ["((1, 8), (2, 9))"]],
    // No success: the empty tuple, not failure.
    ["for (x := (1 | 2); x > 5) { x }", ["()"]],
    // A condition with no declarations still counts its successes.
    ["for (1 | 2 | 3) { 0 }", ["(0, 0, 0)"]],
    // Each outer alternative iterates separately.
    ["n := (1 | 2); for (x := (0 | 1); x < n) { x }", ["(0,)", "(0, 1)"]],
    // Inside a function, with the call's parameter in the condition.
    ["upto := (n: any) => for (x := (1 | 2 | 3); x <= n) { x * x }; upto(2)", ["(1, 4)"]],
  ] satisfies [string, string[]][])("runs %s", (source, answers) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(answers);
  });

  it("fails as a whole when one body fails, unlike a failing condition", () => {
    expect(run("for (x := (1 | 2 | 3)) { x < 3; x }").answers).toEqual([]);
    expect(run("for (x := (1 | 2 | 3); x < 3) { x }").answers.map((a) => a.text)).toEqual([
      "(1, 2)",
    ]);
  });

  it("keeps each success's variables apart", () => {
    // Each body sees the y of its own success, even when y is linked to x there.
    const result = run("for (exists x, y { x = y; x = (1 | 2) }) { (x, y) }");
    expect(result.answers.map((answer) => answer.text)).toEqual(["((1, 1), (2, 2))"]);
  });

  it("labels each round's variables, item and body work with the round", () => {
    const machine = new Machine(parse("for (x := (10 | 20)) { y := x + 1; y }"));
    // Step until the for takes its first success: the body and the for's
    // continuation replace it.
    const tasks = () => machine.snapshot().branches[0]?.work ?? [];
    while (!tasks().some((task) => task.frame !== null) && machine.step() !== null);
    expect(tasks().map((task) => [task.frame, task.operation])).toEqual([
      ["for #1", "evaluate"],
      [null, "for-next"],
    ]);
    const result = machine.run(1000);
    const bindings = result.snapshot.branches[0]?.bindings ?? [];
    const framesOf = (name: string) =>
      bindings.filter((binding) => binding.name === name).map((binding) => binding.frame);
    expect(framesOf("x")).toEqual(["for #1", "for #2"]);
    expect(framesOf("y")).toEqual(["for #1", "for #2"]);
    expect(framesOf("$item1")).toEqual(["for #1"]);
  });

  it("nests a round's label inside its call", () => {
    // (With a name as the body, the body's match is MAll: an all, with no rounds.)
    const result = run("f := (n: any) => for (x := (n | 5)) { x + 1 }; f[1]");
    const bindings = result.snapshot.branches[0]?.bindings ?? [];
    expect(
      bindings.filter((binding) => binding.name === "x").map((binding) => binding.frame),
    ).toEqual(["f[1] › for #1", "f[1] › for #2"]);
  });

  it("waits for an outer input before counting successes", () => {
    const result = run("exists n { r := for (x := (1 | 2 | 3); x < n) { x }; n = 3; r }");
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(["(1, 2)"]);
  });

  it("records the condition search and a decision per success", () => {
    const result = run("for (x := (2 | 3 | 5); x > 2) { x + 1 }");
    const search = result.snapshot.branches[0]?.searches?.[0];
    expect(search?.kind).toBe("for");
    expect(search?.snapshot.branches.map((branch) => branch.status)).toEqual([
      "failed",
      "succeeded",
      "succeeded",
    ]);
    const messages = result.events.map((event) => event.message);
    expect(messages).toContain(
      "for: search the condition x = (2 | (3 | 5)); x > 2 one success at a time, declaring x.",
    );
    const decisions = result.events.filter((event) => event.kind === "commit");
    expect(decisions.map((event) => event.message)).toEqual([
      "Condition holds with x = 3, so for runs x + 1 as for #1, then looks for the next success.",
      "Condition holds with x = 5, so for runs x + 1 as for #2, then looks for the next success.",
      "Condition has no more successes, so for gives its 2 items.",
    ]);
    expect(result.events.find((event) => event.message.startsWith("Condition never"))).toBe(
      undefined,
    );
  });

  it("records an empty iteration", () => {
    const result = run("for (x := (1 | 2); x > 5) { x }");
    expect(result.events.find((event) => event.kind === "commit")?.message).toBe(
      "Condition never holds, so for gives ().",
    );
  });

  it("gives its tuple only once every body is a value, as Essential Verse's IFor", () => {
    // Round 1's x + 1 waits for x, which only the tuple could give.
    const result = run(
      "x: any; ys := for (i := 1 | 2) { if (i = 1) then { x + 1 } else { 7 } }; x = ys[1]; ys",
    );
    expect(result.status).toBe("stuck");
    expect(result.snapshot.branches[0]?.work.map((task) => task.waiting?.message)).toContain(
      "for waits: round 1's body is unfinished, so its tuple is not complete yet.",
    );
    // An unknown is a value: the tuple holds it, and a later equation binds it.
    expect(
      run(
        "x: any; ys := for (i := 1 | 2) { if (i = 1) then { x } else { 7 } }; x = ys[1]; ys",
      ).answers.map((answer) => answer.text),
    ).toEqual(["(7, 7)"]);
    // A body's failure fails the for, even before the tuple is there.
    expect(run("x: any; y := for (i := 1 | (x = 7; 2)) { i > 1 }; y").answers).toEqual([]);
  });

  it.each([
    ["for x := 1 { x }", "Expected '('."],
    ["for (x := 1) x", "Expected '{'."],
  ])("rejects %s", (source, message) => {
    expect(() => parse(source)).toThrow(message);
  });

  it("keeps condition variables inside the for", () => {
    expect(() => new Machine(parse("r := for (x := 1) { x }; x"))).toThrow("Unbound variable: x");
  });

  it("supports manual ASTs", () => {
    const x = ast.variable("x");
    const program = ast.forEach(
      ast.exists("x", ast.equal(x, ast.choice(ast.integer(1), ast.integer(2)))),
      ast.arithmetic("*", x, ast.integer(10)),
    );
    expect(new Machine(program).run().answers.map((answer) => answer.text)).toEqual(["(10, 20)"]);
  });
});
