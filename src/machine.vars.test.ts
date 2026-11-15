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

/** Drop source ranges so a parsed program can be compared with a manual one. */
function shape(value: unknown): unknown {
  if (Array.isArray(value)) return value.map(shape);
  if (typeof value !== "object" || value === null) return value;
  return Object.fromEntries(
    Object.entries(value).flatMap(([key, item]) => (key === "source" ? [] : [[key, shape(item)]])),
  );
}

function messages(source: string): readonly string[] {
  return run(source).events.map((event) => event.message);
}

describe("var and set", () => {
  it.each([
    ["var x := 0; set x = x + 1; set x = x * 10; x", ["10"]],
    // A read takes the value at its point in the program.
    ["var x := 1; y := x; set x = 5; (y, x)", ["(1, 5)"]],
    // set returns ().
    ["var x := 0; set x = 1", ["()"]],
    // The initial value is evaluated outside the var's scope.
    ["var x := 1; r := one { var x := x + 1; x }; r", ["2"]],
    // Other binders shadow a var, and the shadowing name reads nothing.
    ["var x := 0; f := (x: any) => x + 1; f(7)", ["8"]],
    ["var x := 0; r := one { x := 5; x }; (r, x)", ["(5, 0)"]],
    ["var x := 3; if (x := 1; x > 0) then { x } else { 0 }", ["1"]],
    // A var holds any value, including one with unknowns.
    ["var x := 0; exists v { set x = v; v = 3; x }", ["3"]],
    ["var p := (1, 2); exists a, b { (a, b) = p; set p = (b, a); p }", ["(2, 1)"]],
    // A use in an equation reads, then unifies.
    ["var x := 0; x = 0; set x = 2; x = 2", ["2"]],
    ["var x := 0; x = 1", []],
    // Writes are transactional, as for references.
    ["var x := 0; if (set x = 1; fail) then { 1 } else { 2 }; x", ["0"]],
    ["var x := 0; if (set x = 1) then { x } else { 2 }", ["1"]],
    ["var x := 0; one { (set x = 1; fail) | set x = 2 }; x", ["2"]],
    // Each branch of a fork has its own var.
    ["var x := 0; set x = (1 | 2); x", ["1", "2"]],
    // for bodies run in order; all and for conditions may read.
    ["var n := 0; for (i := (1 | 2 | 3)) { set n = n + i }; n", ["6"]],
    ["var x := 5; all { x | 2 }", ["(5, 2)"]],
    ["var lo := 1; for (i := (0 | 1 | 2); i > lo) { i }", ["(2,)"]],
    // A function captures the var, not its value.
    [
      "var c := 0; inc := () => { set c = c + 1; c }; a := inc(); b := inc(); (a, b, c)",
      ["(1, 2, 2)"],
    ],
    // A var created inside one survives the commit.
    ["one { var x := 1; set x = x + 1; x }", ["2"]],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("explains each read and set", () => {
    const trace = messages("var x := 0; set x = x + 1; x");
    expect(trace).toContain(
      "Declare var x: allocate a reference holding 0, then run set x = x + 1; x.",
    );
    expect(trace).toContain("set x: evaluate x + 1, then write it to x's reference.");
    expect(trace).toContain("Read x: ref1 holds 0. Resolve names in x + 1.");
    expect(trace).toContain("Write 1 to ref1, replacing 0.");
    expect(trace).toContain("Read x: ref1 holds 1. Value x must match program result.");
  });

  it("reads in program order, after an earlier call that might set", () => {
    const source = "var x := 0; exists f { f(); y := x; f = (() => set x = 5); y }";
    expect(answers(source)).toEqual(["5"]);
    expect(messages(source)).toContain(
      "Reading x waits its turn: earlier work may still use references.",
    );
  });

  it("threads sets through the alternatives of all", () => {
    expect(answers("var n := 0; s := all { x := (1 | 2 | 3); set n = n + x; n }; (s, n)")).toEqual([
      "((1, 3, 6), 6)",
    ]);
  });

  it.each([
    // The condition's set happens before its body reads x.
    ["var x := 0; ys := for (i := (1 | 2); set x = x + i) { x }; (ys, x)", "((1, 3), 3)"],
    // The condition reads what the earlier bodies set.
    ["var t := 0; for (i := (1 | 2 | 3); s := t) { set t = t + i; s }", "(0, 1, 3)"],
  ])("threads sets between a for's condition and bodies: %s", (source, answer) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((item) => item.text)).toEqual([answer]);
  });

  it.each([
    ["set y = 1", "set y needs a var y in scope."],
    ["y := 1; set y = 2", "set y needs a var y in scope."],
    ["var x := 0; f := ((x: any) => set x = 1); 1", "set x needs a var x in scope."],
    ["var x := 0;", "A var needs code after it that uses it."],
    ["var := 1; 2", "Expected a variable name."],
  ])("rejects %s", (source, message) => {
    expect(() => parse(source)).toThrow(message);
  });

  it("resolves a var's uses to reads", () => {
    const parsed = parse("var x := 0; f := () => x; (x, f)");
    const expected = ast.declareVar(
      "x",
      ast.integer(0),
      ast.letIn(
        "f",
        // `()` is MTup with no items: '1 = (), then MFun's p, '2 = (), and
        // MFun's q, the read matched against the result.
        ast.lambda(
          "'1",
          ast.exists(
            ["'2", "'u1"],
            ast.sequence(
              ast.equal(ast.variable("'1"), ast.tuple()),
              ast.equal(ast.variable("'2"), ast.tuple()),
              ast.equal(ast.variable("'u1"), ast.current("x")),
              ast.variable("'u1"),
            ),
          ),
          { effect: "succeeds", defaulted: true, domain: 2 },
        ),
        ast.tuple(ast.current("x"), ast.variable("f")),
      ),
    );
    expect(shape(parsed)).toEqual(shape(expected));
  });
});
