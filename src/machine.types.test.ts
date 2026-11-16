import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string, budget = 1000) {
  return new Machine(parse(source)).run(budget);
}

function answers(source: string): readonly string[] {
  const result = run(source);
  expect(result.status).toBe("complete");
  return result.answers.map((answer) => answer.text);
}

describe("types as checks", () => {
  it.each([
    // A type returns its argument when the argument has the type, and fails otherwise.
    ["int[3]", ["3"]],
    ["int[-2]", ["-2"]],
    ["int[(1, 2)]", []],
    ["int[()]", []],
    ["int[(n: any) => n]", []],
    ["tuple[(1, 2)]", ["(1, 2)"]],
    ["tuple[()]", ["()"]],
    ["tuple[3]", []],
    ["tuple[int]", []],
    // Only the shape matters: a tuple's items may stay unknown.
    ["exists a { p := tuple[(a, 2)]; a = 1; p }", ["(1, 2)"]],
    // A check after a choice filters it, as a comparison would.
    ["x := (1 | (2, 3) | 4); int[x]", ["1", "4"]],
    // An unknown argument waits, whichever side supplies it later.
    ["exists x { int[x]; x = 5 }", ["5"]],
    ["exists x { int[x]; x = (1 | (2, 3)) }", ["1"]],
    // A type returns an unknown argument at once; only its check waits.
    ["exists x { y := int[x]; y = 3; x }", ["3"]],
    ["exists x { y := int[x]; y = (1,); x }", []],
    // A resumed check tests the shape only, never comparing a tuple's items with themselves.
    ["exists p, a { q := tuple[p]; p = (a, 2); a = 1; q }", ["(1, 2)"]],
    ["exists p { q := tuple[p]; p = (int,); q }", ["(int,)"]],
    ["if (x: tuple; x = (int,)) then { 1 } else { 0 }", ["1"]],
    // Waiting checks do not hold back a later lookup's fork (the notes' i:int; as[i]).
    ["xs := (8, 4, 7); exists i { int[i]; i > 0; xs[i] }", ["4", "7"]],
    // The same through a name or a parameter: the callee is resolved, not read from source.
    ["t := int; exists i { t[i]; (8, 4, 7)[i] }", ["8", "4", "7"]],
    ["t := int; for (exists i { t[i]; (8, 4, 7)[i] }) { i }", ["(0, 1, 2)"]],
    ["t := int; one { exists i { t[i]; (8, 4, 7)[i] } }", ["8"]],
    ["keep(t: any, xs: any) := all { exists i { t[i]; xs[i] } }; keep(int, (8, 4))", ["(8, 4)"]],
    // A named type's failure is seen ahead of a fork too, so the recursion is cut short.
    ["loop() := (loop[] | 1); t := int; loop[]; t[()]", []],
    // Even when only later work reveals that the callee is a type.
    ["loop() := (loop[] | 1); exists t { loop[]; t[()]; t = int }", []],
    ["loop() := (loop[] | 1); one { (exists t { loop[]; t[()]; t = int }) | 9 }", ["9"]],
    // Types are values: passed, bound and applied like any function.
    ["is(t: any, v: any) := t[v]; is[int, 3] | is[tuple, 3]", ["3"]],
    ["t := tuple; t[(1,)]", ["(1,)"]],
    ["nat(n: any) := { int[n]; n >= 0 }; nat[3] | nat[-1] | nat[(1,)]", ["3"]],
    // Inside searches, a failed check is an ordinary failed alternative.
    ["for (x := (1 | (2, 3) | 4); int[x]) { x * 10 }", ["(10, 40)"]],
    ["one { int[(1, 2)] | 7 }", ["7"]],
    ["if (int[(5,)]) then { 1 } else { 0 }", ["0"]],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("explains a failed check", () => {
    const result = run("x := (1, 2); int[x]");
    expect(result.events.at(-1)?.message).toBe("int fails: x (is (1, 2)) is a tuple.");
    expect(run("tuple[(n: any) => n]").events.at(-1)?.message).toBe(
      "tuple fails: <function n> is a function.",
    );
  });

  it("explains a check that holds", () => {
    const messages = run("int[3]").events.map((event) => event.message);
    expect(messages).toContain("int holds: 3 is an integer, so the check returns it.");
  });

  it("waits, rather than failing or guessing, when the argument stays unknown", () => {
    const result = run("exists x { int[x] }");
    expect(result.status).toBe("stuck");
    const suspended = result.events.find((event) => event.kind === "suspend");
    expect(suspended?.message).toBe("int waits until its argument is known.");
  });

  it("unifies a fresh check's result, as an identity function would", () => {
    // The function inside (int,) is compared with itself, which holds, as
    // Essential Verse's EqVal (measured Q1, Q3: 1).
    expect(run("p := (int,); p = tuple[p]; 1").answers.map((a) => a.text)).toEqual(["1"]);
    expect(run("p := (int,); p = ((v: any) => v)(p); 1").answers.map((a) => a.text)).toEqual(["1"]);
  });

  it("treats a type as a function in unification", () => {
    // Like a closure, a type never equals data, and comparing functions is unsupported.
    const result = run("x := int; x = 3");
    expect(result.answers).toEqual([]);
    expect(result.events.at(-1)?.message).toBe(
      "x (is int) does not match 3: a function is not an integer.",
    );
    expect(run("int = tuple").status).toBe("stuck");
  });

  it("lets a fork's check ahead see a failing type check", () => {
    // int[y] fails whichever alternative x takes, so the fork is skipped.
    const result = run("y := (1, 2); x := (1 | 2); int[y]; x");
    expect(result.answers).toEqual([]);
    expect(result.snapshot.branches).toHaveLength(1);
    expect(result.events.at(-1)?.message).toBe(
      "Fork skipped: a later check fails in every alternative. int fails: y (is (1, 2)) is a tuple.",
    );
  });

  it.each([["int := 3; int"], ["int: any; 1"]])("reserves the names in %s", (source) => {
    expect(() => parse(source)).toThrow();
  });

  it("prints types in source and values", () => {
    const result = run("t := int; (t, tuple)");
    expect(result.answers.map((answer) => answer.text)).toEqual(["(int, tuple)"]);
  });

  it("supports manual ASTs", () => {
    const x = ast.variable("x");
    const program = ast.letIn(
      "x",
      ast.choice(ast.integer(1), ast.tuple(ast.integer(2))),
      ast.apply(ast.builtin("tuple"), x),
    );
    expect(new Machine(program).run().answers.map((answer) => answer.text)).toEqual(["(2,)"]);
  });
});

describe("type, the type of types", () => {
  // As in shipped Verse; Essential Verse's prelude has no `type` (see TypeName).
  it.each([
    // It holds of every function: a built-in type, itself, a closure, a type{…}, a built-in.
    ["type[int]", ["int"]],
    ["type[type]", ["type"]],
    ["type[any]", ["any"]],
    ["type[(x: any) => x]", ["<function x>"]],
    ["type[type{:int}][3]", ["3"]],
    ["type[alloc]", ["alloc"]],
    // And of nothing else: an integer, a tuple (even (), though it can be indexed), a reference.
    ["type[3]", []],
    ["type[(1, 2)]", []],
    ["type[()]", []],
    ["r := alloc(1); type[r]", []],
    ["x := (1 | int | (2,) | tuple); type[x]", ["int", "tuple"]],
    // A parameter or a name that is a type, then applied.
    ["t: type; t = int; t[5]", ["5"]],
    ["(t: type) = tuple; t[(1,)] | t[1]", ["(1,)"]],
    [
      "id(t: type, x: any) := t[x]; id[int, 5] | id[int, (1, 2)] | id[tuple, (1, 2)]",
      ["5", "(1, 2)"],
    ],
    ["id(t: type, x: any) := t[x]; id[3, 5]", []],
    [
      "nat := type{ n: int; n >= 0; n }; id(t: type, x: any) := t[x]; id[nat, 3] | id[nat, -1]",
      ["3"],
    ],
    // Run backwards: an unknown is returned at once, and the check waits for it.
    ["exists x { y := type[x]; x = int; y[4] }", ["4"]],
    ["exists x { type[x]; x = 3 }", []],
    ["id(t: type, x: any) := t[x]; t: any; r := id[t, 3]; t = int; r", ["3"]],
    // A contract whose domain is :type.
    ["f: type{(:type) => :int} = ((t: type) => t[3]); f(int) | f[3]", ["3"]],
    ["f: type{(:type) => :type} = ((t: type) => t); g := f(int); g[2]", ["2"]],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("waits on an unknown, and explains a failed check", () => {
    const waiting = run("exists x { type[x] }");
    expect(waiting.status).toBe("stuck");
    expect(waiting.events.find((event) => event.kind === "suspend")?.message).toBe(
      "type waits until its argument is known.",
    );
    expect(run("type[3]").events.at(-1)?.message).toBe("type fails: 3 is an integer.");
    expect(run("type[(1, 2)]").events.at(-1)?.message).toBe("type fails: (1, 2) is a tuple.");
  });

  it("rejects a function declared <iterates>: a type gives at most one result", () => {
    expect(answers("two(x: any)<iterates> := x | x; type[two]")).toEqual([]);
    expect(answers("type[(x: any)<iterates> => x]")).toEqual([]);
    expect(run("two(x: any)<iterates> := x | x; type[two]").events.at(-1)?.message).toBe(
      "type fails: two (is <function x>) is declared <iterates>, and a type gives at most one result.",
    );
    // A type{…} term and a built-in declare no count, and pass, whatever they give.
    expect(answers("t := type{1 | 1}; all{type[t][1]}")).toEqual(["(1, 1)"]);
    expect(answers("type[read]; type[write]; 1")).toEqual(["1"]);
    // A function with no count written is <succeeds>, and the other counts are types.
    expect(answers("type[(x: any) => x][1]")).toEqual(["1"]);
    expect(answers("d(x: any)<decides> := x; type[d][1]")).toEqual(["1"]);
    expect(answers("n(x: any)<fails> := { x = 1; x = 2 }; type[n][1]")).toEqual([]);
    expect(answers("type[int][1]")).toEqual(["1"]);
    // A function type's wrapper declares its type's count.
    expect(
      answers("g: type{(:any)<iterates> => :any} = ((x: any)<iterates> => x); type[g]"),
    ).toEqual([]);
    expect(
      answers("g: type{(:any)<decides> => :any} = ((x: any)<decides> => x); type[g][2]"),
    ).toEqual(["2"]);
    // A parameter `t: type` rejects it at the match: no call, no result.
    expect(
      answers("two(x: any)<iterates> := x | x; f(t: type, x: any)<decides> := t[x]; f[two, 1]"),
    ).toEqual([]);
    // Once bound, an unknown is checked the same way.
    expect(answers("two(x: any)<iterates> := x | x; exists t { type[t]; t = two }")).toEqual([]);
  });

  it("supports manual ASTs", () => {
    const program = ast.apply(ast.builtin("type"), ast.builtin("int"));
    expect(new Machine(program).run().answers.map((answer) => answer.text)).toEqual(["int"]);
    const failing = ast.apply(ast.builtin("type"), ast.integer(3));
    expect(new Machine(failing).run().answers).toEqual([]);
    // A function term built by hand, with no declared count, declares no <iterates>.
    const bare = ast.apply(ast.builtin("type"), ast.lambda("x", ast.variable("x")));
    expect(new Machine(bare).run().answers).toHaveLength(1);
    const iterates = ast.apply(
      ast.builtin("type"),
      ast.lambda("x", ast.choice(ast.variable("x"), ast.variable("x")), {
        effect: "iterates",
        domain: 0,
      }),
    );
    expect(new Machine(iterates).run().answers).toEqual([]);
  });
});

describe("the fork check ahead", () => {
  it("never runs a call ahead whose callee turns out to be an ordinary function", () => {
    const result = run(
      "loop() := (loop[] | 1); exists t { loop[]; t[()]; t = ((u: any) => u) }",
      200,
    );
    expect(result.status).toBe("limited");
  });
});
