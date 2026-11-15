import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import { printCore } from "./coreView.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string, budget = 2000) {
  return new Machine(parse(source)).run(budget);
}

describe("parameter patterns", () => {
  it.each([
    ["add := (a: any, b: any) => a + b; add(2, 3)", ["5"]],
    ["swap := (a: any, b: any) => (b, a); swap(1, 2)", ["(2, 1)"]],
    ["f := ((a: any, b: any), c: any) => (a, b, c); f((1, 2), 3)", ["(1, 2, 3)"]],
    ["f := (x: any) => x + 1; f(1)", ["2"]],
    ["f := (x: any,) => x + 1; f((4,))", ["5"]],
    ["f := () => 9; f()", ["9"]],
    // The argument is unified with the pattern: another shape fails the call.
    ["add := (a: any, b: any) => a + b; add[1, 2, 3]", []],
    ["add := (a: any, b: any) => a + b; add[7]", []],
    ["add := (a: any, b: any) => a + b; p := ((1, 2) | (3, 4)); add(p)", ["3", "7"]],
    // An unknown argument receives the pattern's shape, and its parts are filled in later.
    ["exists p { s := ((a: any, b: any) => a + b)(p); p = (1, 2); s }", ["3"]],
    ["exists p { first := (a: any, b: any) => a; x := first(p); p = (5, 6); x }", ["5"]],
  ] satisfies [string, string[]][])("runs %s", (source, answers) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(answers);
  });

  it("names the parameter in the call, and splits a tuple by MTup", () => {
    const messages = run("add := (a: any, b: any) => a + b; add[2, 3]").events.map(
      (e) => e.message,
    );
    // The core pattern is one name; the tuple is its match, '1 = (a', b').
    expect(messages.find((message) => message.startsWith("Call function"))).toMatch(
      /^Call function '1 => …: create parameter \?'1#\d+\.$/,
    );
    expect(messages).toContain("Match (2, 3) with (?a'#6, ?b'#7) element by element.");
    const unit = run("f := () => 9; f[]").events.map((e) => e.message);
    expect(unit).toContain("Equation '1 = (): evaluate () into '1.");
  });

  it("parses patterns with their source", () => {
    const expression = parse("((lo: any, hi: any), n: any) => n");
    if (expression.kind !== "lambda") throw new Error("Expected a function");
    // The core pattern is the argument's name; its MTup matches give the tuple.
    expect(ast.patternText(expression.parameter)).toBe("'2");
    expect(ast.patternText(ast.parameterPattern(expression))).toBe("((lo', hi'), n')");
    expect(ast.parameterSource(expression)).toBe("((lo, hi), n)");
    expect(expression.parameter.source).toEqual({ start: 0, end: 28 });
  });

  it("supports manual ASTs", () => {
    const add = ast.lambda(
      ast.tuplePattern("a", "b"),
      ast.arithmetic("+", ast.variable("a"), ast.variable("b")),
    );
    const result = new Machine(ast.apply(add, ast.tuple(ast.integer(2), ast.integer(5)))).run();
    expect(result.answers.map((answer) => answer.text)).toEqual(["7"]);
  });

  // Plain calls f[x] keep each call's work in this branch, where frames stack up;
  // f(x) runs each call in a check of its own (see machine.check.test.ts).
  const factorial = `fact := (n: any) => if (n = 0) then { 1 } else {
  m := n - 1;
  r := fact[m];
  n * r
};
fact[3]`;

  it("labels each call's work with the call, like a stack frame", () => {
    const machine = new Machine(parse(factorial));
    const frames = () => machine.snapshot().branches[0]?.work.map((task) => task.frame) ?? [];
    // Step until the innermost call, fact[1], is running: its parameter binding,
    // still part of the call site in fact[2], comes first.
    while (frames()[0] !== "fact[1]" && machine.step() !== null);
    // Innermost call first, as in a stack; one call may still have several tasks.
    expect([...new Set(frames())]).toEqual(["fact[1]", "fact[2]", "fact[3]"]);
    const root = machine.snapshot().branches[0];
    expect(root?.searches?.map((search) => search.frame)).toEqual(["fact[3]", "fact[2]"]);
  });

  it("labels each variable with the call that created it", () => {
    const result = new Machine(parse(factorial)).run(1000);
    const bindings = result.snapshot.branches[0]?.bindings ?? [];
    const framesOf = (name: string) =>
      bindings.filter((binding) => binding.name === name).map((binding) => binding.frame);
    // A parameter belongs to its own call, not to the caller that created the call.
    expect(framesOf("n")).toEqual(["fact[3]", "fact[2]", "fact[1]", "fact[0]"]);
    expect(framesOf("m")).toEqual(["fact[3]", "fact[2]", "fact[1]"]);
    expect(framesOf("fact")).toEqual([null]);
    // Pattern parameters too.
    const pair =
      run("add := (a: any, b: any) => a + b; add[1, 2]").snapshot.branches[0]?.bindings ?? [];
    expect(pair.filter((binding) => binding.name === "a").map((binding) => binding.frame)).toEqual([
      "add[1, 2]",
    ]);
  });

  it("prints a call with a tuple argument between the brackets", () => {
    const result = run("add := (a: any, b: any) => (a, b); add[1, 2]");
    const call = result.events.find((event) => event.message.startsWith("Call function"));
    expect(call).toBeDefined();
    expect(result.events.some((event) => event.frame === "add[1, 2]")).toBe(true);
    expect(result.events.some((event) => event.message.includes("add[1, 2]"))).toBe(true);
  });
});

// As in Essential Verse, a parameter is any term matched against the argument,
// and a name in it is an occurrence of a variable in scope.
describe("parameters as terms", () => {
  const answers = (source: string) => {
    const result = run(source);
    return [result.status, ...result.answers.map((answer) => answer.text)];
  };

  it.each([
    // A name is an occurrence: f's domain is the value of the outer x.
    ["x := 3; f := (x) => x + 1; f[3]", ["complete", "4"]],
    ["x := 3; f := (x) => x + 1; f[5]", ["complete"]],
    ["x := 3; f := x => 7; f[3] | f[4]", ["complete", "7"]],
    // The outer name may be declared after the function, anywhere in its block.
    ["f := (x) => 1; x := 2; f[2] | f[3]", ["complete", "1"]],
    // An occurrence inside a tuple, beside a binder.
    ["x := 3; f := (x, y: int) => y; f[3, 4] | f[4, 4]", ["complete", "4"]],
    // A name the parameter binds is in scope in the rest of it.
    ["f := (x: any, x) => x; f[3, 3] | f[3, 4]", ["complete", "3"]],
    // A choice: the argument must match one alternative.
    ["f := (1 | 2) => 77; f[1] | f[2] | f[3]", ["complete", "77", "77"]],
    ["f2 := (1 | 2) => 77; all{ y: int; f2[y]; y }", ["complete", "(1, 2)"]],
    // A sequence: x > 7 runs as it is, and the argument matches x: int.
    ["f := (x > 7; x: int) => x + 1; f[9]", ["complete", "10"]],
    ["f := (x > 7; x: int) => x + 1; f[5]", ["complete"]],
    // where: the condition runs after the match, and its names reach the body.
    ["f := (x: int where y := 2 * x) => y; f[3]", ["complete", "6"]],
    ["f := (x: int where x > 0) => x; f[3] | f[-1]", ["complete", "3"]],
    ["f := ((a: any, b: any) where a > b) => a; f[3, 1] | f[1, 3]", ["complete", "3"]],
    // As an expression, e1 where e2 is e1's value, once e2 holds.
    ["x := 1 | 2 where x > 1; x", ["complete", "2"]],
    ["(1 where 2 = 3) | 4", ["complete", "4"]],
    // any accepts every value and returns it.
    ["any[3] | any[(1, 2)] | any[(n: any) => n][5]", ["complete", "3", "(1, 2)", "5"]],
    ["f := (x: any) => x; f[(1, 2)]", ["complete", "(1, 2)"]],
    ["f := (:any) => 1; f[()]", ["complete", "1"]],
    ["exists u { v := any[u]; v = 4; u }", ["complete", "4"]],
    // _ matches anything and binds nothing (MWild).
    ["f := (_) => 1; f[(2, 3)]", ["complete", "1"]],
    ["f := (_, y: int) => y; f[(), 4] | f[5]", ["complete", "4"]],
    ["f := _ => 1; f[2]", ["complete", "1"]],
    // _: t is :t (DSWILD2): checked, nothing bound.
    ["f := (_: int) => 1; f[2] | f[()]", ["complete", "1"]],
    ["f := (_: any, y: int) => y; f[(), 3]", ["complete", "3"]],
    ["f := (y := _) => y; f[4]", ["complete", "4"]],
    // A choice of tuples matches either shape.
    ["f := ((_, _) | (_, _, _)) => 1; f[1, 2] | f[1, 2, 3] | f[1]", ["complete", "1", "1"]],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("leaves no exists for a name the match replaced", () => {
    const core = (source: string) => printCore(parse(source)).text;
    expect(core("((x: int) | (y: int)) => 7")).toBe(
      "(('1: any) => {\n  exists '2 {\n    exists 'u1 {\n      '2 = (\n        {\n          exists x { x = int['1] }\n        }\n      |\n        {\n          exists y { y = int['1] }\n        }\n      );\n      'u1 = 7;\n      'u1\n    }\n  }\n})",
    );
    // In a sequence, x' goes too: the block's binder no statement mentions.
    expect(core("(x > 7; x: int) => x")).not.toContain("x'");
    // :='s value includes where: x := ((1 | 2) where x > 1).
    expect(core("x := 1 | 2 where x > 1; x")).toBe(
      "exists x {\n  x = {\n    exists $1 {\n      $1 = (1 | 2);\n      x > 1;\n      $1\n    }\n  };\n  x\n}",
    );
    // _: t is :t (DSWILD2), any included; t's result is MFun's p.
    expect(core("(_: any) => 1")).toBe(
      "(('1: any) => {\n  exists '2 {\n    exists 'u1 {\n      '2 = any['1];\n      'u1 = 1;\n      'u1\n    }\n  }\n})",
    );
    expect(core("(_: int) => 1")).toBe(
      "(('1: any) => {\n  exists '2 {\n    exists 'u1 {\n      '2 = int['1];\n      'u1 = 1;\n      'u1\n    }\n  }\n})",
    );
  });

  it("lowers x: any and :any as any x: t and :t, by MDef and MColon2", () => {
    const core = (source: string) => printCore(parse(source)).text;
    expect(core("f := (x: any, :any) => x; 0")).toBe(
      "exists f {\n  f = (('3: any) => {\n    exists x {\n      exists x' {\n        exists '1 {\n          exists '2 {\n            exists '4 {\n              exists 'u1 {\n                '3 = (x', '1);\n                x = any[x'];\n                '2 = any['1];\n                '4 = (x, '2);\n                'u1 = x;\n                'u1\n              }\n            }\n          }\n        }\n      }\n    }\n  });\n  0\n}",
    );
    // An occurrence is an equation at the start of the body, part of the domain.
    expect(core("x := 3; f := (x) => 1; 0")).toBe(
      "exists x {\n  x = 3;\n  exists f {\n    f = (('1: any) => {\n      exists '2 {\n        exists 'u1 {\n          '1 = x;\n          '2 = '1;\n          'u1 = 1;\n          'u1\n        }\n      }\n    });\n    0\n  }\n}",
    );
  });
});

describe("if, check and for terms", () => {
  const answers = (source: string) => {
    const result = run(source, 4000);
    return [result.status, ...result.answers.map((answer) => answer.text)];
  };
  const core = (source: string) => printCore(parse(source)).text;

  it.each([
    // MIf: a function term in a branch is a contract, not a value to equal.
    [
      "f := (g := if (1 = 1) then { (:int) => :int } else { 0 }) => g[3]; f[(x: int) => x + 1]",
      ["complete", "4"],
    ],
    [
      "f := (g := if (1 = 2) then { (:int) => :int } else { 0 }) => g; f[0] | f[1]",
      ["complete", "0"],
    ],
    // The condition's names scope over the then branch, and its first success commits.
    [
      "f := (y := if (z := 1 | 2; z > 1) then { z } else { 0 }) => y; f[2] | f[1]",
      ["complete", "2"],
    ],
    // Each branch is matched: a tuple term item by item.
    [
      "f := (if (1 = 2) then { :int } else { (n: int, 0) }) => 9; f[(4, 0)] | f[(4, 1)] | f[4]",
      ["complete", "9"],
    ],
    // MCheck: the argument equals the check's value, its body computed.
    ["f := (x := check<decides>{ 1 }) => x; f[1] | f[2]", ["complete", "1"]],
    ["f := (x := check<iterates>{ 1 | 2 }) => x; f[2] | f[3]", ["complete", "2"]],
    // check<iterates> is its block, but as a term it is still an equation:
    // equating a function with a function waits, it is not a contract.
    ["f := (check<iterates>{ (:int) => :int }) => 0; f[(n: int) => n]", ["stuck"]],
    // Mfail: nothing matches fail.
    ["f := (fail) => 1; f[1]", ["complete"]],
    // MFor: one item per success of the condition, each matched against the body.
    [
      "f := (gs := for (1 | 2) { (:int) => :int }) => gs[1][3]; f[((x: int) => x + 1, (x: int) => x * 2)]",
      ["complete", "6"],
    ],
    // A tuple of the wrong length, or not a tuple, fails.
    ["f := (gs := for (1 | 2) { (:int) => :int }) => 0; f[((x: int) => x,)]", ["complete"]],
    ["f := (gs := for (1 | 2) { (:int) => :int }) => 0; f[3]", ["complete"]],
    [
      "f := (xs := for (y := 1 | 2) { :int }) => xs; f[(5, 6)] | f[(5, ())]",
      ["complete", "(5, 6)"],
    ],
    // Each item is matched in the context of its success.
    ["f := (for (y := 1 | 2) { z := y }) => 0; f[(1, 2)] | f[(1, 3)]", ["complete", "0"]],
    ["f := (xs := for (y := 1 | 2; y > 5) { :int }) => xs; f[()]", ["complete", "()"]],
    // MAll: a name as the body is all{t0; i}.
    ["f := (xs := for (y := 1 | 2) { y }) => xs; f[(1, 2)] | f[(2, 1)]", ["complete", "(1, 2)"]],
    // On an unknown argument the match narrows: a tuple of t0's length, the
    // choices of its items in order, left to right.
    [
      "f := (xs := for (y := 1 | 2) { 0 | 1 }) => xs; exists x { f[x] }",
      ["complete", "(0, 0)", "(0, 1)", "(1, 0)", "(1, 1)"],
    ],
    [
      "f := (xs := for (y := 1 | 2) { :int }) => xs; exists x { r := f[x]; x = (3, 4); r }",
      ["complete", "(3, 4)"],
    ],
    ["f := (for (y := 1 | 2) { y }) => 0; exists x { f[x]; x }", ["complete", "(1, 2)"]],
    // Through an if: the then branch's :int waits for the argument.
    [
      "f := (y := if (z := 1 | 2) then { :int } else { 0 }) => y; exists x { r := f[x]; x = 5; r }",
      ["complete", "5"],
    ],
    [
      "f := (if (z := 1 | 2) then { (1 | 2) } else { 0 }) => 0; all { exists x { f[x]; x } }",
      ["complete", "(1, 2)"],
    ],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("applies MChoice and MSemi whatever the alternatives are", () => {
    // Not '1 = (1 | 2): each branch is matched, '1 ⇝ 1 and '1 ⇝ 2.
    expect(core("(1 | 2) => 7")).toBe(
      "(('1: any) => {\n  exists '2 {\n    exists 'u1 {\n      '2 = (\n        {\n          '1 = 1;\n          '1\n        }\n      |\n        {\n          '1 = 2;\n          '1\n        }\n      );\n      'u1 = 7;\n      'u1\n    }\n  }\n})",
    );
    // Not 'u1 = (y = 2; y + 1): the earlier statement runs as it is, the last is matched.
    expect(core("(x := (y := 2; y + 1)) => x")).toBe(
      "(('u1: any) => {\n  exists x {\n    exists '1 {\n      exists 'u2 {\n        exists y {\n          x = {\n            y = 2;\n            'u1 = y + 1;\n            'u1\n          };\n          '1 = x;\n          'u2 = x;\n          'u2\n        }\n      }\n    }\n  }\n})",
    );
  });

  it("matches each branch of an if, after its condition", () => {
    expect(core("(if (z := 1 | 2) then { z } else { :int }) => 0")).toBe(
      "(('1: any) => {\n  exists '2 {\n    exists 'u1 {\n      '2 = if (\n        exists z { z = (1 | 2) }\n      ) then {\n        '1 = z;\n        '1\n      } else { int['1] };\n      'u1 = 0;\n      'u1\n    }\n  }\n})",
    );
  });

  it("matches one{e} as the reference's if (x := e) then x else fail, by MIf", () => {
    expect(core("(one{1 | 2}) => 7")).toBe(
      "(('1: any) => {\n  exists '2 {\n    exists 'u2 {\n      '2 = if (\n        exists 'u1 { 'u1 = (1 | 2) }\n      ) then {\n        '1 = 'u1;\n        '1\n      } else { fail };\n      'u2 = 7;\n      'u2\n    }\n  }\n})",
    );
    expect(answers("f := (one{1 | 2}) => 7; f[1] | f[2]")).toEqual(["complete", "7"]);
    expect(answers("f := (x := one{ y: int; y = 1 | 2; y }) => x; f[1] | f[2]")).toEqual([
      "complete",
      "1",
    ]);
    expect(answers("f := (one{fail}) => 7; f[1]")).toEqual(["complete"]);
  });

  it("equates the argument with a check", () => {
    // MDef then MCheck: x = ('u1 = check<decides>{…}; 'u1).
    expect(core("(x := check<decides>{ 1 | 2 }) => x")).toBe(
      "(('u1: any) => {\n  exists x {\n    exists '1 {\n      exists 'u2 {\n        x = {\n          'u1 = check<decides> { (1 | 2) };\n          'u1\n        };\n        '1 = x;\n        'u2 = x;\n        'u2\n      }\n    }\n  }\n})",
    );
    // check<iterates>{t} is t's block, computed: an equation, not a contract.
    expect(core("(check<iterates>{ (:int) => :int }) => 0")).toMatch(
      /^\(\('1: any\) => \{\n {2}exists '2 \{\n {4}exists 'u2 \{\n {6}'1 = /,
    );
  });

  it("matches a for as the reference's iter FOR does, and a name as the body as all", () => {
    expect(core("(xs := for (y := 1 | 2) { y }) => xs")).toBe(
      "(('u1: any) => {\n  exists xs {\n    exists '1 {\n      exists 'u2 {\n        xs = {\n          'u1 = all {\n            exists y {\n              y = (1 | 2);\n              y\n            }\n          };\n          'u1\n        };\n        '1 = xs;\n        'u2 = xs;\n        'u2\n      }\n    }\n  }\n})",
    );
    // The core's for matches the argument itself (MFor): each round matches a
    // new unknown 'u1 against the body, and no all splits the result.
    expect(core("(for (y := 1 | 2) { :int }) => 0")).toBe(
      [
        "(('1: any) => {",
        "  exists '2 {",
        "    exists 'u2 {",
        "      '2 = '1 ⇝ for (",
        "        exists y { y = (1 | 2) }",
        "      ) 'u1 => { int['u1] };",
        "      'u2 = 0;",
        "      'u2",
        "    }",
        "  }",
        "})",
      ].join("\n"),
    );
    expect(core("(for (y := 1 | 2) { :int }) => 0")).not.toContain("all");
  });

  it("matches each item in its round, before the condition's next success", () => {
    // Round 1's match binds q, which the condition's second success waits for.
    expect(answers("exists q { f := (for (1 | (q > 0; 2)) { (q = 3) }) => 0; f[(3, 3)] }")).toEqual(
      ["complete", "0"],
    );
    // Effects interleave as in an expression for: condition, item, condition, item.
    expect(
      answers(
        "var c := 0; f := (xs := for (y := 1 | 2; set c = c + y) { (set c = c * 10; c) }) => (xs, c); exists a { f[a] }",
      ),
    ).toEqual(["complete", "((10, 120), 120)"]);
  });
});
