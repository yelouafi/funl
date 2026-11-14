import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import type { Expression } from "./ast.ts";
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

/** Drop source ranges so a parsed program can be compared with its desugaring. */
function shape(value: unknown): unknown {
  if (Array.isArray(value)) return value.map(shape);
  if (typeof value !== "object" || value === null) return value;
  return Object.fromEntries(
    Object.entries(value).flatMap(([key, item]) => (key === "source" ? [] : [[key, shape(item)]])),
  );
}

describe("type annotations", () => {
  it.each([
    // x: t declares x and checks it: the notes' i:int; as[i].
    ["xs := (3, 7, 4); i: int; xs[i]", ["3", "7", "4"]],
    ["xs := (3, 7, 4); i: int; i > 0; xs[i]", ["7", "4"]],
    ["x: int; x = ((1, 2) | 5)", ["5"]],
    ["p: tuple; exists a { p = (a, 2); a = 1 }; p", ["(1, 2)"]],
    // Declarations work wherever := does, including conditions.
    ["all { i: int; (8, 4)[i] }", ["(8, 4)"]],
    ["for (i: int; x := (8, 4, 7)[i]; x > 5) { i }", ["(0, 2)"]],
    ["if (x: int; x = 3) then { x } else { 0 }", ["3"]],
    ["if (x: int; x = (3,)) then { x } else { 0 }", ["0"]],
    // A parameter's type is checked on entry, so a call outside it fails.
    ["succ := (x: int) => x + 1; succ[3] | succ[(1, 2)]", ["4"]],
    [
      "pick := ((a: int, b: any), c: tuple) => (a, b, c); pick[(1, 2), ()] | pick[((), 2), ()]",
      ["(1, 2, ())"],
    ],
    // Any function that returns its argument or fails is a type, including typed ones.
    ["nat := (n: int) => n >= 0; double := (k: nat) => k * 2; double[3] | double[-1]", ["6"]],
    // An annotation may use an earlier parameter: types are values.
    ["swap := (t: any, x: t, y: t) => (y, x); swap[int, 1, 2] | swap[int, 1, (2,)]", ["(2, 1)"]],
    ["grPair := (p: int, q: int) => { p > q; (p, q) }; grPair[3, 1] | grPair[1, 3]", ["(3, 1)"]],
    // A declaration in a nested block shadows, as := does.
    ["x := (1,); r := one { x: int; x = 2; x }; (r, x)", ["(2, (1,))"]],
    // x: t is x := :t, so x is the type's result, which need not be the argument.
    ["succ := (n: int) => n + 1; f := (x: succ) => x; f[3]", ["4"]],
    // Any parameter is a term matched against the argument.
    ["f := (0) => 1; f[0] | f[2]", ["1"]],
    ["f := (-1, x: any) => x; f[-1, 5] | f[1, 6]", ["5"]],
    ["f := (:int, y: any) => y; f[1, 2] | f[(), 3]", ["2"]],
    ["f := (x: int, y := x + 1) => (x, y); f[1, 2] | f[1, 3]", ["(1, 2)"]],
    ["f := (x := 1 | 2) => x; f[2] | f[3]", ["2"]],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("gets stuck when nothing gives the declared variable a value", () => {
    // The slides' example of a program that a check alone cannot run.
    expect(run("x: int; x = x * x").status).toBe("stuck");
  });

  it("explains a failed parameter check", () => {
    expect(run("succ := (x: int) => x + 1; succ[(1, 2)]").events.at(-1)?.message).toBe(
      "int fails: x' (is (1, 2)) is a tuple.",
    );
  });

  it("locates the check on the annotation", () => {
    const source = "f := (x: int) => x; f[1]";
    const located = run(source).events.find((event) => event.message.startsWith("int holds"));
    const range = located?.source;
    expect(range && source.slice(range.start, range.end)).toBe("x: int");
  });

  it.each<[string, Expression]>([
    ["i: int; i", ast.declare("i", ast.builtin("int"), ast.variable("i"))],
    [
      "(x: int, y: any) => y",
      // No count written: <succeeds>, as in Verse, marked as the parser's default.
      ast.lambda(
        ast.tuplePattern(ast.typedName("x"), "y"),
        ast.exists("x", ast.sequence(ast.typed("x", ast.builtin("int")), ast.variable("y"))),
        { effect: "succeeds", defaulted: true, domain: 1 },
      ),
    ],
    [
      "(0, :int, z := 1 | 2)<iterates> => z",
      ast.lambda(
        ast.tuplePattern("'1", "'2", "z"),
        ast.sequence(
          ast.equal(ast.variable("'1"), ast.integer(0)),
          ast.typeCheck(ast.builtin("int"), ast.variable("'2")),
          ast.equal(ast.variable("z"), ast.choice(ast.integer(1), ast.integer(2))),
          ast.variable("z"),
        ),
        { effect: "iterates", domain: 3 },
      ),
    ],
  ])("desugars %s", (source, expected) => {
    expect(shape(parse(source))).toEqual(shape(expected));
  });

  it.each([
    ["f := x: int => x; 1", "Put a typed parameter in parentheses"],
    ["x := 1; x: int; x", "x is already declared in this block."],
    ["f(1): int", "A type annotation x: t declares the name x"],
  ])("rejects %s", (source, message) => {
    expect(() => parse(source)).toThrow(message);
  });
});
