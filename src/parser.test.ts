import { describe, expect, it } from "vite-plus/test";
import { bodySpine, unreachable } from "./ast.ts";
import type { Expression } from "./ast.ts";
import { printCore } from "./coreView.ts";
import { examples } from "./examples.ts";
import { Machine } from "./machine.ts";
import type { MachineSnapshot, StepEvent } from "./machine.ts";
import { parse } from "./parser.ts";
import { ParseError, ScopeError } from "./source.ts";

import { catalog } from "./ui/catalog.ts";

/** The scope check's rejection of a program that parses. */
function scopeError(source: string): ScopeError {
  try {
    new Machine(parse(source));
  } catch (error) {
    if (error instanceof ScopeError) return error;
    throw error;
  }
  throw new Error("Expected a scope error");
}

function children(expression: Expression): readonly Expression[] {
  switch (expression.kind) {
    case "integer":
    case "variable":
    case "current":
    case "builtin":
    case "fail":
      return [];
    case "var":
      return [expression.value, expression.body];
    case "set":
      return [expression.value];
    case "tuple":
      return expression.items;
    case "lambda":
    case "one":
    case "all":
    case "check":
    case "exists":
      return [expression.body];
    case "sequence":
      return [expression.first, expression.second];
    case "choice":
    case "equal":
    case "arithmetic":
    case "compare":
      return [expression.left, expression.right];
    case "apply":
      return [expression.callee, expression.argument];
    case "ofType":
      return [expression.value, expression.type];
    case "ascription":
      return [expression.body];
    case "if":
      return [expression.condition, expression.thenBody, expression.elseBody];
    case "for":
      return [expression.condition, expression.body];
    default:
      return unreachable(expression);
  }
}

function sourceText(source: string, expression: Expression): string {
  if (expression.source === undefined) throw new Error("Missing source range");
  return source.slice(expression.source.start, expression.source.end);
}

function withoutEventSource(event: StepEvent): StepEvent {
  return {
    ...event,
    source: null,
    ...(event.searchEvent ? { searchEvent: withoutEventSource(event.searchEvent) } : {}),
  };
}

function withoutSnapshotSource(snapshot: MachineSnapshot): MachineSnapshot {
  return {
    ...snapshot,
    branches: snapshot.branches.map((branch) => ({
      ...branch,
      lastStep: branch.lastStep ? withoutEventSource(branch.lastStep) : null,
      lastVisibleStep: branch.lastVisibleStep ? withoutEventSource(branch.lastVisibleStep) : null,
      work: branch.work.map((task) => ({ ...task, source: null })),
      choices: branch.choices.map((choice) => ({ ...choice, forkSource: null, source: null })),
      ...(branch.searches
        ? {
            searches: branch.searches.map((search) => ({
              ...search,
              source: null,
              snapshot: withoutSnapshotSource(search.snapshot),
            })),
          }
        : {}),
    })),
  };
}

describe("parsed programs", () => {
  it.each(catalog)(
    "matches the manual $id AST's results and complete execution trace",
    (example) => {
      const parsed = new Machine(parse(example.source)).run();
      const manual = new Machine(examples[example.id]).run();
      // Source metadata is intentionally absent from the independent manual ASTs.
      expect(parsed.events.map(withoutEventSource)).toEqual(manual.events);
      expect(withoutSnapshotSource(parsed.snapshot)).toEqual(manual.snapshot);
      expect(parsed.answers.map((answer) => answer.text)).toEqual(
        manual.answers.map((answer) => answer.text),
      );
      expect(parsed.status).toBe(manual.status);
    },
  );

  it.each([
    ["1 | 1 | fail | 2", ["1", "1", "2"]],
    ["x := (1 | 2); y := (10 | 20); (x, y)", ["(1, 10)", "(1, 20)", "(2, 10)", "(2, 20)"]],
    ["exists x, y { (x, 3) = (2, y); (x, y) }", ["(2, 3)"]],
    ["exists x { x > 1; x = (1 | 2 | 3); x }", ["2", "3"]],
    ["exists x { x >= 2; x = (1 | 2); x }", ["2"]],
    ["1 < 2", ["1"]],
    ["2 <= 1", []],
    ["9007199254740993 * 2", ["18014398509481986"]],
    ["4 - -3", ["7"]],
    ["n := 2 * 3; 1 + n", ["7"]],
    ["(10, 20)[-1]", []],
    ["(10, 20)(1)", ["20"]],
    ["()", ["()"]],
    ["(7,)", ["(7,)"]],
    ["(7)", ["7"]],
    ["((ignored: any) => 7)()", ["7"]],
    ["f := ((pair: any) => pair[1]); f(10, 20)", ["20"]],
    ["f := ((x: any) => { x = 7; x }); exists y { f[y]; y }", ["7"]],
    ["x := 7; f := ((ignored: any) => x); r := one { x := 99; f(0) }; r", ["7"]],
    // A name scopes over its whole block, so a use may come before the declaration.
    ["y := x + 1; x := 2; y", ["3"]],
    ["f := () => g(); g := () => 5; f()", ["5"]],
    // Braces and parentheses group without opening a block.
    ["{ x := 1 }; (y := x + 1); y", ["2"]],
    // Each choice branch is a block, so its names stay in it.
    ["(x := 1; x) | (x := 2; x)", ["1", "2"]],
    // A grouped var keeps its own body when a later statement declares a name.
    ["{ var a := 0; fail }; x := 2; x", []],
    // A parameter's own declarations are made afresh for each call.
    ["f := (x := { y := x; y }) => x; f(1); f(2)", ["2"]],
    // A block may end with a declaration, whose value is the value bound.
    ["x := 1", ["1"]],
    ["x := 1;", ["1"]],
    ["// comment\r\nexists x { x = -12; x; } // eof", ["-12"]],
    ["{ 1; 2 };", ["2"]],
  ] satisfies [string, string[]][])("runs %s", (source, answers) => {
    const result = new Machine(parse(source)).run();
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(answers);
  });

  it("reads type on its own as the built-in, and type followed by { as type{…}", () => {
    expect(parse("type")).toMatchObject({ kind: "builtin", name: "type" });
    expect(parse("type{:int}").kind).toBe("lambda");
    // Across a space or a line too: no other reading of `type {` parses (`int {1}` does not).
    expect(parse("type {:int}").kind).toBe("lambda");
    expect(new Machine(parse("t: type\n{ 1 }")).run().answers.map((a) => a.text)).toEqual(["1"]);
    expect(() => parse("t: int\n{ 1 }")).toThrow("Expected end of program.");
    // In every place a built-in type can be written.
    const runs = (source: string) =>
      new Machine(parse(source)).run().answers.map((answer) => answer.text);
    expect(runs("t: type; t = int; t[5]")).toEqual(["5"]);
    expect(runs("x: type = int; x")).toEqual(["int"]);
    expect(runs("f := (:type) => 1; f[int] | f[2]")).toEqual(["1"]);
    expect(runs("type[type{:int}][3]")).toEqual(["3"]);
    expect(runs("F := type{(:type) => :int}; f: F = ((t: type) => t[3]); f(int)")).toEqual(["3"]);
    expect(runs("(type, int)")).toEqual(["(type, int)"]);
    // Reserved, as the other built-ins are.
    expect(() => parse("type := 3; type")).toThrow();
    expect(() => parse("f := (type: any) => 1; 0")).toThrow();
  });

  it("retains suspension and validates scope separately from syntax", () => {
    expect(new Machine(parse("exists x { x + 1 }")).run().status).toBe("stuck");
    expect(parse("missing").kind).toBe("variable");
    expect(() => new Machine(parse("missing"))).toThrow("Unbound variable: missing");
  });

  it("associates choices to the right and gives them tighter precedence than equations", () => {
    // As Essential Verse's parser: `1 = (1 | (2 | 3))`.
    const expression = parse("1 = 1 | 2 | 3");
    const right = expression.kind === "exists" ? expression.body : expression;
    const choice = right.kind === "sequence" ? right.first : right;
    const value = choice.kind === "equal" ? choice.right : choice;
    expect(value.kind).toBe("choice");
    if (value.kind !== "choice") throw new Error("Expected choice");
    expect(value.right.kind).toBe("choice");
  });

  it.each([
    // Measured against the authors' tester (docs/verse precedence, P*/Q*).
    ["x: any; x = 1 | 7; x", ["1", "7"]],
    ["x := 1 | 2; x", ["1", "2"]],
    ["x: any; x | 6 = 5; x", ["5"]],
    ["x := 0; x < 1 | 2", ["0", "0"]],
    ["3 < 1 | 5", ["3"]],
    ["1 | 2 < 3", ["1", "2"]],
    ["1 + 2 | 10 * 3", ["3", "30"]],
    ["1 < 2 < 3", ["1"]],
    ["1 < 3 < 2", []],
    ["3 > 2 > 1", ["3"]],
    ["x: any; y: any; x = y = 3; (x, y)", ["(3, 3)"]],
    ["x: any; x = 1 | 2 = 2; x", ["2"]],
    ["1 | 2 = 1 | 2", ["1", "2"]],
    ["(1; 2, 3)", ["(2, 3)"]],
    ["(1, 2; 3)", ["3"]],
    ["x: int = 3; x", ["3"]],
    ["x: int = 2 | 3; x", ["2", "3"]],
    ["5 <= 4 | 6", ["5"]],
    ["3 > 2 < 5", ["3"]],
    ["x := 2; x > 1 | 0 < 3", ["2", "2"]],
    ["3 > 2 >= 1", ["3"]],
    ["1 <= 2 < 3", ["1"]],
  ])("reads %s with Essential Verse's precedence", (source, expected) => {
    const result = new Machine(parse(source)).run();
    expect(result.answers.map((answer) => answer.text)).toEqual(expected);
  });
});

describe("unnamed parameter parts", () => {
  const core = (source: string) => printCore(parse(source)).text;

  it("numbers a function term's parts after the item it is matched against", () => {
    // The wrapper for (1) => 3 calls the outer part '1 from inside a lambda
    // that declares the inner function's parts, so those start at '2, and
    // the outer function's later parts ('4) come after them.
    expect(core("((1) => 3) => 7")).toBe(
      [
        "(('1: any) => {",
        "  exists '4 {",
        "    exists 'u3 {",
        "      '4 = (('2: any) => {",
        "        exists '3 {",
        "          exists 'u2 {",
        "            '2 = 1;",
        "            '3 = '2;",
        "            'u2 = '1['3];",
        "            'u2 = 3;",
        "            'u2",
        "          }",
        "        }",
        "      });",
        "      'u3 = 7;",
        "      'u3",
        "    }",
        "  }",
        "})",
      ].join("\n"),
    );
    // In a tuple, the item's part is '1, after x's x'.
    expect(core("(x: int, ((1) => 3)) => 7")).toContain("'u2 = '1['3];");
    // Nested twice: each wrapper calls the part of the item it was matched against.
    const nested = core("(((1) => 3) => 7) => 9");
    expect(nested).toContain("'u2 = '2['4];");
    expect(nested).toContain("'u4 = '1['5];");
  });
});

describe("source origins", () => {
  it.each(catalog)("retains nested, nonempty ranges on every node of $id", ({ source }) => {
    function visit(expression: Expression): void {
      const range = expression.source;
      if (range === undefined) throw new Error(`Missing range on ${expression.kind}`);
      expect(range.start).toBeGreaterThanOrEqual(0);
      expect(range.end).toBeGreaterThan(range.start);
      expect(range.end).toBeLessThanOrEqual(source.length);
      for (const child of children(expression)) {
        expect(child.source?.start).toBeGreaterThanOrEqual(range.start);
        expect(child.source?.end).toBeLessThanOrEqual(range.end);
        visit(child);
      }
    }
    visit(parse(source));
  });

  it("preserves exact UTF-16 ranges, grouping, and distinct variable occurrences", () => {
    const source = "// 🧭\r\n  exists x { x = (-12); x }  ";
    const expression = parse(source);
    expect(expression.source).toEqual({ start: 9, end: source.length - 2 });
    if (
      expression.kind !== "exists" ||
      expression.body.kind !== "sequence" ||
      expression.body.first.kind !== "equal"
    )
      throw new Error("Expected equation sequence");
    const equation = expression.body.first;
    expect(sourceText(source, equation)).toBe("x = (-12)");
    expect(sourceText(source, equation.right)).toBe("(-12)");
    expect(sourceText(source, equation.left)).toBe("x");
    expect(sourceText(source, expression.body.second)).toBe("x");
    expect(equation.left.source).not.toEqual(expression.body.second.source);
  });

  it("maps lowered declarations and nested binders back to surface syntax", () => {
    const source = "x := 1; exists y, z { (x, y, z) }";
    const expression = parse(source);
    expect(sourceText(source, expression)).toBe(source);
    if (expression.kind !== "exists" || expression.body.kind !== "sequence")
      throw new Error("Expected declaration");
    expect(sourceText(source, expression.body)).toBe(source);
    expect(sourceText(source, expression.body.first)).toBe("x := 1");
    const nested = expression.body.second;
    if (nested.kind !== "exists" || nested.body.kind !== "exists")
      throw new Error("Expected nested binders");
    expect(nested.source).toEqual(nested.body.source);
    expect(sourceText(source, nested)).toBe("exists y, z { (x, y, z) }");
    expect(sourceText(source, nested.body.body)).toBe("(x, y, z)");
  });

  it("keeps function body origins through closure creation", () => {
    const source = "f := ((x: any) => x + 1); f";
    const answer = new Machine(parse(source)).run().answers[0]?.value;
    if (answer?.kind !== "closure") throw new Error("Expected closure");
    // The body starts with the parameter's match, x = any[x'], at `x: any`.
    expect(sourceText(source, answer.body)).toBe("x: any) => x + 1");
    const domain = answer.lambda?.declared?.domain ?? 0;
    expect(sourceText(source, bodySpine(answer.body, domain).rest)).toBe("x + 1");
  });
});

describe("parse errors", () => {
  it.each([
    "",
    "// only a comment",
    "1 2",
    "1 |",
    "1 +",
    "1 / 2",
    "@",
    "1.5",
    "exists {}",
    "exists x, { x }",
    "exists x { x",
    "exists fail { 1 }",
    "(1, 2",
    "(,)",
    "(1,,2)",
    "1; ; 2",
    "x := 1; x := 2",
    "exists x { x := 1 }",
    "x := 1; f := y => y; f := 2",
    "(x := 1; x := 2; x) | 3",
    "(y: any, x := (y := 1)) => x",
    "(x =>)",
    "(x: any, x: any) => x",
    "(x: int, x: any) => x",
    "(x, y => x",
    "-x",
    "1 | x := 2",
    // A function needs brackets where the reference would make the whole
    // declaration its parameter and funl cannot: a `:=` value with a where,
    // a var, a set.
    "x := 1 where (y: int) => y; x",
    "var f := (x: int) => x; f[1]",
    "var f := 0; set f = (x: int) => x; 0",
    "1 where {2 = 2} | 5",
    "x := 1 where {2 = 2} | 5; x",
    "x: any; x = 1 where {2 = 2} = 1; x",
    // A nested := in those positions too.
    "x := 1 where f := (y: int) => y; x",
    "var x := 0; set x = f := (y: int) => y; 0",
    "var x := f := (y: int) => y; 0",
    // Where the reference reads < … > as a specifier.
    "x := 2; y := 3; x < y > 0",
    "x := 2; y := 3; x < y >= 0",
    "(1,2)[0",
  ])("rejects invalid syntax: %s", (source) => {
    expect(() => parse(source)).toThrow(ParseError);
  });

  it("keeps a block's delimiters in its range when it places an exists", () => {
    expect(parse("(x := 1; x)").source).toEqual({ start: 0, end: 11 });
    const program = parse("f := (x: any) => { y := 1; y }; f(0)");
    const lambda =
      program.kind === "exists" && program.body.kind === "sequence" ? program.body.first : null;
    const body =
      lambda?.kind === "equal" && lambda.right.kind === "lambda"
        ? bodySpine(lambda.right.body, lambda.right.declared?.domain ?? 0).rest
        : null;
    // The block after the parameter's match, x = any[x'].
    expect(body?.source).toEqual({ start: 17, end: 30 });
  });

  it.each([
    ["1 + 2 * 3", ["7"]],
    ["1 + 2 + 3", ["6"]],
    ["(1 + 2, 3)", ["(3, 3)"]],
    ["f := (x: any) => x * 10; f(1 + 2)", ["30"]],
    ["f := (x: any) => (y: any) => x + y; f(0)(1)", ["1"]],
    ["(1 | 2) + 3", ["4", "5"]],
    ["(1 + 2) = 3", ["3"]],
    ["xs := (5, 6, 7); xs[1 + 1]", ["7"]],
    // Declarations inside operands belong to the enclosing block.
    ["(x := 1, x + 1)", ["(1, 2)"]],
    // Operands are named left to right, so choices keep their source order.
    ["f := (x: any) => x; f(1 | 2) + (10 | 20)", ["11", "21", "12", "22"]],
    // And so do effects: the read comes before the write it feeds.
    ["r := alloc(0); write(r, read(r) + 1); read(r)", ["1"]],
    // A var is read where it is written, even when a later operand runs first.
    ["var x := 0; x + { set x = 1; x }", ["1"]],
    ["var x := 0; (x, { set x = 1; x })", ["(0, 1)"]],
    ["var x := 0; ((1 + 2, x), { set x = 1; x })", ["((3, 0), 1)"]],
  ] satisfies [string, string[]][])("names compound operands: %s", (source, expected) => {
    const result = new Machine(parse(source)).run(1000);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(expected);
  });

  it("flattens a grouped operand's steps, and leaves plain variables in place", () => {
    expect(printCore(parse("f := (x: any) => x; f(1 + 2 * 3)")).text).toBe(
      "exists f {\n  f = ((x': any) => {\n    exists x {\n      exists '1 {\n        exists 'u1 {\n          x = any[x'];\n          '1 = x;\n          'u1 = x;\n          'u1\n        }\n      }\n    }\n  });\n  exists $1 {\n    exists $2 {\n      $1 = 2 * 3;\n      $2 = 1 + $1;\n      check<succeeds> { f[$2] }\n    }\n  }\n}",
    );
    expect(printCore(parse("y := 5; y + (1 + 2)")).text).toBe(
      "exists y {\n  y = 5;\n  exists $1 {\n    $1 = 1 + 2;\n    y + $1\n  }\n}",
    );
  });

  it("names compound operands with fresh $ names, in one flat list of steps", () => {
    const program = parse("r := alloc(0); write(r, read(r) + 1)");
    expect(printCore(program).text).toBe(
      "exists r {\n  r = alloc[0];\n  exists $1 {\n    exists $2 {\n      $1 = read[r];\n      $2 = $1 + 1;\n      write[r, $2]\n    }\n  }\n}",
    );
  });

  it.each(["\n", "\r\n", "\r"])("reports a precise error range with %j newlines", (newline) => {
    const source = `exists x {${newline}  x = ;${newline}}`;
    try {
      parse(source);
      throw new Error("Expected parse error");
    } catch (error) {
      if (!(error instanceof ParseError)) throw error;
      expect(error.line).toBe(2);
      expect(error.column).toBe(7);
      expect(source.slice(error.range.start, error.range.end)).toBe(";");
      expect(error.message).toContain("(2:7)");
    }
  });

  // A bare name in a parameter is an occurrence: the scope check, which
  // Machine runs, rejects one not in scope at its range, with a hint to bind it.
  it.each([
    ["f := (y) => 1; f[2]", "y", 6],
    ["f := y => 1; f[2]", "y", 5],
    ["f := (a: int, (b, c: int)) => a; 0", "b", 15],
    // Bound only inside another function: not where this one is.
    ["g := (y: any) => y; f := (y) => 1; 0", "y", 26],
  ])("rejects a parameter name that is not in scope: %s", (source, name, start) => {
    expect(() => parse(source)).not.toThrow();
    const error = scopeError(source);
    expect(error.range).toEqual({ start, end: start + name.length });
    expect(error.message).toBe(
      `${name} is not in scope. A name in a parameter is an occurrence; to bind it, write ${name}: any (or ${name}: int, …).`,
    );
  });

  // Any other unbound name, in a parameter or not, is not an occurrence: a
  // type, a callee, a condition, or a name in the term. The plain message, located.
  it.each([
    ["f := (x: nat) => x; 0", "nat", 9],
    ["f := (g: type{(:int) => :nat}) => 1; 0", "nat", 25],
    ["f := (x: type{y}) => 1; 0", "y", 14],
    ["t := type{(:nat) => :int}; 0", "nat", 12],
    ["f := (x: int where y > 0) => x; 0", "y", 19],
    ["f := (g := (y: any) => z) => 1; 0", "z", 23],
    ["f := (x := h[2]) => x; 0", "h", 11],
    ["f := (x + 1) => 1; 0", "x", 6],
    ["f := (x > 7; y: int) => 1; 0", "x", 6],
  ])("names any other unbound name plainly: %s", (source, name, start) => {
    const error = scopeError(source);
    expect(error.message).toBe(`Unbound variable: ${name}`);
    expect(error.range).toEqual({ start, end: start + name.length });
  });

  it("locates any other unbound name, like a choice branch's binder used in the body", () => {
    const source = "f := ((a: int, b: int) | (a: int, b: int, c: int)) => a; 0";
    const error = scopeError(source);
    expect(error.message).toBe("Unbound variable: a");
    expect(error.range).toEqual({ start: source.length - 4, end: source.length - 3 });
  });

  it.each([
    "where := 1; where",
    "_ := 1; 2",
    "f := (-x) => 1",
    "any := 1; any",
    "f := (where) => 1",
    "1 where",
    "(x: any) => x where",
  ])("reserves where and any: %s", (source) => {
    expect(() => parse(source)).toThrow(ParseError);
  });

  it("points missing delimiters at the empty EOF range", () => {
    const source = "exists x { x";
    try {
      parse(source);
      throw new Error("Expected parse error");
    } catch (error) {
      if (!(error instanceof ParseError)) throw error;
      expect(error.range).toEqual({ start: source.length, end: source.length });
      expect(error.message).toContain("Expected '}'");
    }
  });
});

describe("declared effects", () => {
  function lambdaOf(source: string) {
    const program = parse(source);
    if (program.kind !== "exists" || program.body.kind !== "sequence") throw new Error("Shape");
    const definition = program.body.first;
    if (definition.kind !== "equal" || definition.right.kind !== "lambda") throw new Error("Shape");
    return definition.right;
  }

  it("records the effect and how many parameter matches come first", () => {
    expect(lambdaOf("f := (n: any)<decides> => n; f").declared).toEqual({
      effect: "decides",
      domain: 2,
    });
    expect(lambdaOf("f := (n: int, m: int)<succeeds> => n; f").declared).toEqual({
      effect: "succeeds",
      domain: 4,
    });
    expect(lambdaOf("f := (n: any)<iterates> => n; f").declared).toEqual({
      effect: "iterates",
      domain: 2,
    });
  });

  it("gives a function with no count written <succeeds>, as Verse does, and marks it", () => {
    expect(lambdaOf("f := (n: any) => n; f").declared).toEqual({
      effect: "succeeds",
      defaulted: true,
      domain: 2,
    });
    expect(lambdaOf("f := (n: int)<reads> => n; f").declared).toEqual({
      effect: "succeeds",
      defaulted: true,
      heap: ["reads"],
      domain: 2,
    });
    // The core shows the function as written.
    expect(printCore(parse("f := (n: any) => n; f")).text).toContain("((n': any) => {");
  });

  it("reads check<iterates>{e} as e's block, which allows any count", () => {
    expect(printCore(parse("check<iterates>{ 1 | 2 }")).text).not.toContain("check");
    const run = new Machine(parse("check<iterates>{ 1 | 2 } + 10")).run();
    expect(run.answers.map((answer) => answer.text)).toEqual(["11", "12"]);
    expect(
      new Machine(parse("check<iterates>{ fail } | 3")).run().answers.map((a) => a.text),
    ).toEqual(["3"]);
  });

  it("prints the effect in the core and leaves the run unchanged", () => {
    const declared = "f := (n: int)<succeeds> => n | 0; f[1]";
    expect(printCore(parse(declared)).text).toContain("(n': any)<succeeds> =>");
    const plain = new Machine(parse("f := (n: int) => n | 0; f[1]")).run();
    const run = new Machine(parse(declared)).run();
    expect(run.answers.map((answer) => answer.text)).toEqual(["1", "0"]);
    expect(run.answers.map((answer) => answer.text)).toEqual(
      plain.answers.map((answer) => answer.text),
    );
  });

  it("takes the arrow right after the effect", () => {
    expect(
      new Machine(parse("f := (x: any)<decides>=>x; f[1]")).run().answers.map((a) => a.text),
    ).toEqual(["1"]);
  });

  it("still reads (x) < y as a comparison", () => {
    expect(new Machine(parse("x := 1; (x) < 2")).run().answers.map((a) => a.text)).toEqual(["1"]);
  });

  it("records heap effects, each written in its own brackets", () => {
    expect(lambdaOf("f := (n: any)<decides><writes><reads> => n; f").declared).toEqual({
      effect: "decides",
      heap: ["reads", "writes"],
      domain: 2,
    });
    expect(lambdaOf("f := (n: any)<computes> => n; f").declared).toEqual({
      effect: "succeeds",
      defaulted: true,
      heap: [],
      domain: 2,
    });
    expect(lambdaOf("f := (n: any)<transacts><fails> => n; f").declared).toEqual({
      effect: "fails",
      heap: ["reads", "writes", "allocates"],
      domain: 2,
    });
    expect(printCore(parse("f := (n: any)<allocates><succeeds> => n; f")).text).toContain(
      "(n': any)<succeeds><allocates> =>",
    );
    expect(printCore(parse("f := (n: any)<transacts> => n; f")).text).toContain(
      "(n': any)<transacts> =>",
    );
  });

  it("checks the result against a declared range, which may mention the parameters", () => {
    const run = (source: string) =>
      new Machine(parse(source)).run().answers.map((answer) => answer.text);
    const nat = "nat := ((k: any) => { k >= 0; k }); ";
    // Essential Verse's `e |> t` in the range is check<succeeds>{t[q]}: a
    // result outside the range breaks the check, whatever the effect (the
    // rewriter is stuck on `nat(k:any) := {k >= 0; k}; f(n:int)<decides>:nat
    // := n - 5; f[3]`), and t's one result is the call's.
    expect(run(`${nat}f(n: int)<decides>: nat := n - 5; all{ f[7] }`)).toEqual(["(2,)"]);
    const broken = new Machine(parse(`${nat}f(n: int)<decides>: nat := n - 5; f[3]`)).run();
    expect(broken.status).toBe("stuck");
    expect(printCore(parse(`${nat}f(n: int): nat := n; f`)).text).toContain(
      "check<succeeds> { nat['u2] }",
    );
    expect(run(`${nat}f(n: int): nat := n; f[4]`)).toEqual(["4"]);
    expect(run("g(n: int)<succeeds>: ((r: any) => { r > n; r }) := n + 1; g(4)")).toEqual(["5"]);
    // A range that changes the value gives what it returns.
    expect(run("f(n: int): ((r: any) => r * 10) := n; f[4]")).toEqual(["40"]);
    // The range's domain is the parameter's matches: n = any[n'], then MFun's '1 = n.
    expect(lambdaOf(`f(n: any)<decides>: int := n; f`).range?.domain).toBe(2);
    expect(lambdaOf(`f := (n: any) => n; f`).range).toBeUndefined();
  });

  it.each([
    "f := (n)<maybe> => n; f",
    "f := (n)<decides => n; f",
    "f := n<decides> => n; f",
    "f := (n)<succeeds><decides> => n; f",
    "f := (n)<reads><reads> => n; f",
    "f := (n)<computes><reads> => n; f",
    "f := (n)<writes><transacts> => n; f",
    "f := (n)<pure> => n; f",
    // A function type's range is after its arrow, and no `=>` has a range
    // after its effects (the reference's tester stops with NotImplemented).
    "f := (h: type{(:int)<succeeds>: int => :int}) => h; 0",
    "f := (n: int)<decides>: int => n; f",
    // The type has no effects after it (NotImplemented in the reference).
    "f(n: int): int<decides> := n; f",
    // Bad LHS to := in the reference's desugarer.
    "f[n: int] := n; f",
    "f(n: int)<maybe> := n; f",
    // Approved gaps: forms the reference reads and funl rejects.
    "f(n: int)<closed> := n; f",
    "f(n: int)<open> := n; f",
    "(f)(n: int) := n; f",
    "(f(n: int)) := n; f",
    "(f(n: int)): int := n; f",
    "h := ((): int => 7); h",
    "int(n: int) := n; 0",
  ])("rejects %s", (source) => {
    expect(() => parse(source)).toThrow(ParseError);
  });
});

describe("all syntax", () => {
  it("keeps the boundary and body source ranges separate", () => {
    const source = "  all { 1 | 2 } ";
    const expression = parse(source);
    expect(expression.kind).toBe("all");
    expect(sourceText(source, expression)).toBe("all { 1 | 2 }");
    if (expression.kind !== "all") throw new Error("Expected all");
    expect(sourceText(source, expression.body)).toBe("1 | 2");
  });
  it.each(["all {}", "all 1", "all { 1", "all := 1; all"])("rejects %s", (source) => {
    expect(() => parse(source)).toThrow(ParseError);
  });
});
