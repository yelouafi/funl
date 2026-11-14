import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string, budget = 1000) {
  return new Machine(parse(source)).run(budget);
}

describe("outer variables in all", () => {
  it.each([
    ["offset := 10; all { x := (1 | 2); x + offset }", ["(11, 12)"]],
    ["exists x { answers := all { x + 1 }; x = 10; answers }", ["(11,)"]],
    ["exists x { answers := all { x = 1; 99 }; x = 2; (x, answers) }", ["(2, ())"]],
    ["exists x { answers := all { x = 1; 99 }; x = 1; (x, answers) }", ["(1, (99,))"]],
    ["x := 99; all { x := (1 | 2); x }", ["(1, 2)"]],
    ["f := ((x: any) => all { x + 1 }); f(4)", ["(5,)"]],
    ["xs := (2, 4, 6); all { exists i { x := xs[i]; x * 10 } }", ["(20, 40, 60)"]],
    ["exists x { a := all { y := x; y = 1; y }; x = 2; (x, a) }", ["(2, ())"]],
    ["exists x { a := all { exists y { x = y; y = 1; y } }; x = 2; (x, a) }", ["(2, ())"]],
    ["exists x { a := all { all { x + 1 } }; x = 2; a }", ["((3,),)"]],
    ["all { exists x { a := all { x + 1 }; x = 2; a } }", ["((3,),)"]],
    ["exists x { a := all { x = 1; x }; x = (1 | 2); (x, a) }", ["(1, (1,))", "(2, ())"]],
    ["exists x { a := all { (x = 1; 10) | (x = 2; 20) }; x = 2; a }", ["(20,)"]],
    ["exists x { a := all { x }; a = (7,); x }", ["7"]],
    ["exists x { a := all { all { x } }; a = ((7,),); x }", ["7"]],
    ["exists x { a := all { x | x }; a = (1, 2); x }", []],
    ["exists x { a := all { 1 | x + 1 }; x = 2; a }", ["(1, 3)"]],
    ["exists i { a := all { (10, 20)[i] }; i = 1; a }", ["(20,)"]],
    ["exists x, y { a := all { x + 1 }; x = y; y = 4; a }", ["(5,)"]],
    [
      "exists x, y { pair := (x, y); a := all { pair = (1, 2); pair }; x = 1; y = 2; a }",
      ["((1, 2),)"],
    ],
    ["exists pair, x { a := all { pair = (1, 2); pair }; pair = (1, x); x = 3; a }", ["()"]],
    ["exists x { f := ((ignored: any) => x = 1); a := all { f[] }; x = 2; a }", ["()"]],
    ["exists f, x { a := all { f() }; f = ((ignored: any) => x + 1); x = 3; a }", ["(4,)"]],
    ["exists x { functions := all { (ignored: any) => x }; f := functions[0]; x = 7; f() }", ["7"]],
    ["exists x { functions := all { (ignored: any) => x = 7 }; f := functions[0]; f[]; x }", ["7"]],
    ["f := ((x: any) => x + 1); all { f(2) }", ["(3,)"]],
    [
      "f := ((ignored: any) => f); functions := all { f() }; g := functions[0]; g()",
      ["<function ignored>"],
    ],
    ["exists x, y { a := all { x = y; 99 }; x = y; y = 3; a }", ["(99,)"]],
    [
      "exists x { a := all { all { x = 1; 99 } }; x = (1 | 2); (x, a) }",
      ["(1, ((99,),))", "(2, ((),))"],
    ],
    [
      "exists x { functions := all { (ignored: any) => x = 1 }; f := functions[0]; a := all { f[] }; x = 2; a }",
      ["()"],
    ],
  ] satisfies [string, string[]][])("runs %s", (source, answers) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(answers);
  });

  it("supports capture and wakeup through manual ASTs", () => {
    const x = ast.variable("x");
    const answers = ast.variable("answers");
    const result = new Machine(
      ast.exists(
        ["x", "answers"],
        ast.sequence(
          ast.equal(answers, ast.all(ast.sequence(ast.equal(x, ast.integer(1)), ast.integer(99)))),
          ast.equal(x, ast.integer(2)),
          ast.tuple(x, answers),
        ),
      ),
    ).run();
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(["(2, ())"]);
  });

  it.each([
    "exists x { all { x = 1; x } }",
    "exists x { all { y := x; y = 1; y } }",
    "exists x { all { exists y { x = y; y = 1; y } } }",
    "exists x { all { x = (1 | 2); x } }",
    "exists x { f := ((ignored: any) => x = 1); all { f() } }",
    "exists i { all { (10, 20)[i] } }",
  ])("does not bind an outer unknown from %s", (source) => {
    const result = run(source);
    expect(result.status).toBe("stuck");
    expect(result.answers).toEqual([]);
    const outer = result.snapshot.branches[0];
    expect(
      outer?.bindings.find((binding) => binding.name === "x" || binding.name === "i")?.binding,
    ).toBeNull();
  });

  it("wakes the original inner task instead of restarting the search", () => {
    const result = run("exists x { a := all { x = 1; 99 }; x = 1; a }");
    const suspended = result.events.find((event) => event.searchEvent?.kind === "suspend");
    const resumed = result.events.find((event) => event.searchEvent?.resumed);
    expect(suspended?.searchEvent?.taskId).toBeDefined();
    expect(resumed?.searchEvent?.taskId).toBe(suspended?.searchEvent?.taskId);
    expect(
      result.events.filter((event) => event.message.startsWith("Start search all {")),
    ).toHaveLength(1);
    expect(
      result.events.filter(
        (event) => event.searchEvent?.message === "Sequence: run x = 1 (value unused), then 99.",
      ),
    ).toHaveLength(1);
    expect(result.events.map((event) => event.step)).toEqual(
      Array.from({ length: result.events.length }, (_, i) => i + 1),
    );
  });

  it("preserves state when a budget expires across suspension and wakeup", () => {
    const source = "exists x { a := all { x = 1; 99 }; x = 1; a }";
    const expected = run(source);
    for (let budget = 1; budget < expected.events.length; budget++) {
      const machine = new Machine(parse(source));
      const first = machine.run(budget);
      const second = machine.run();
      expect([...first.events, ...second.events]).toEqual(expected.events);
      expect(second.snapshot).toEqual(expected.snapshot);
    }
  });

  it("does not restart permanently stuck work on unrelated outer progress", () => {
    const result = run("exists x { a := all { x = 1; 99 }; y := 2; z := y + 3; a }", 100);
    expect(result.status).toBe("stuck");
    expect(result.events.filter((event) => event.searchEvent?.kind === "stuck")).toHaveLength(1);
  });

  it("shows outer variable identities in cloneable snapshots", () => {
    const result = run("exists x { all { x = 1; x } }");
    const outer = result.snapshot.branches[0];
    const x = outer?.bindings.find((binding) => binding.name === "x");
    const inner = outer?.searches?.[0]?.snapshot.branches[0];
    expect(inner?.bindings.find((binding) => binding.name === "x")?.outerId).toBe(x?.id);
    expect(inner?.work.some((task) => task.waiting?.reason === "rigid")).toBe(true);
    expect(structuredClone(result.snapshot)).toEqual(result.snapshot);
    expect(() => JSON.stringify(result.snapshot)).not.toThrow();
  });

  it("still rejects truly unbound names inside all and closures", () => {
    expect(() => new Machine(parse("all { missing }"))).toThrow("Unbound variable: missing");
    expect(() => new Machine(parse("all { (ignored: any) => missing }"))).toThrow(
      "Unbound variable: missing",
    );
  });
});
