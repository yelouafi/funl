import { describe, expect, it } from "vite-plus/test";
import { printCore } from "./coreView.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";

function run(source: string, budget = 3000) {
  return new Machine(parse(source)).run(budget);
}

function answers(source: string): readonly string[] {
  const result = run(source);
  expect(result.status).toBe("complete");
  return result.answers.map((answer) => answer.text);
}

const intToInt = "type{(:int) => :int}";

describe("function contracts", () => {
  it.each([
    // The authors' test EV15: x: t wraps succ, and x[0] calls the wrapper.
    [`t := ${intToInt}; f := (x: t) => x[0]; succ := (x: int) => x + 1; f[succ]`, ["1"]],
    // The wrapper checks the argument on the way in and the result on the way out.
    [`apply := (g: ${intToInt}, x: any) => g[x]; apply[((n: any) => n + 1), 3]`, ["4"]],
    [`apply := (g: ${intToInt}, x: any) => g[x]; apply[((n: any) => (n,)), 3]`, []],
    [`apply := (g: ${intToInt}, x: any) => g[x]; apply[((n: any) => n), (1,)]`, []],
    // The function passes the wrap itself: any value can be wrapped.
    [`apply := (g: ${intToInt}) => 1; apply[3]`, ["1"]],
    // A contract's range can be any term: the result must equal it.
    [
      "f := (g := (x: int) => x + 1) => g[5]; f[((n: any) => n + 1)] | f[((n: any) => n * 2)]",
      ["6"],
    ],
    // Wrappers nest: a function taking a function.
    [
      `hi := (h: type{(f: ${intToInt}) => :int}) => h[((n: any) => n * 10)]; hi[((k: any) => k[2] + 1)]`,
      ["21"],
    ],
    // A function term as a parameter item: its wrapper calls the argument,
    // not its own parameter (the wrapper once captured the part's name '1).
    ["f := (((1) => 3) => 7); f[(n: int) => n + 2]", ["7"]],
    ["f := ((x: int, ((1) => 3)) => 7); f[(1, (n: int) => n + 2)]", ["7"]],
    ["f := (g := (((1) => 3) => 7)) => g[(n: int) => n + 2]; f[(k: any) => { k[1]; 7 }]", ["7"]],
    ["f := (g := (((1) => 3) => 7)) => g[(n: int) => n + 1]; f[(k: any) => { k[1]; 7 }]", []],
    ["f := (((1) => 3) => 7) => 9; f[(h: any) => h[(n: int) => n + 2]]", ["9"]],
    [
      `hi := (h: type{(f: ${intToInt}) => :int}) => h[((n: any) => (n,))]; hi[((k: any) => k[2])]`,
      [],
    ],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("is stuck when f(x) on a wrapper gets other than one result", () => {
    // The wrapper calls g[x], a plain call; f(x) checks the wrapper's results.
    expect(
      run(`apply := (g: ${intToInt}, x: any) => g(x); apply(((n: any) => (n,)), 3)`).status,
    ).toBe("stuck");
    expect(
      run(`apply := (g: ${intToInt}, x: any) => g(x); apply[((n: any) => n | n + 1), 3]`).status,
    ).toBe("stuck");
  });

  it("shows the wrapper's checks in the trace", () => {
    const messages = run(
      `apply := (g: ${intToInt}, x: any) => g[x]; apply[((n: any) => (n,)), 3]`,
    ).events.map((event) => event.message);
    expect(messages).toContain("int holds: '1 (is 3) is an integer, so the check returns it.");
    expect(messages).toContain("Assertion 'u5 |> int runs as the call int['u5].");
    expect(messages.at(-1)).toBe("int fails: 'u5 (is (3,)) is a tuple.");
  });

  it("compiles the wrapper as MFUN does: match the domain, call, match the range", () => {
    // type{t} is function(x := t){x}: x ('u3) is the wrapper, p ('u4) is x.
    // In the wrapper, p is '2, the domain's value, and the range's :int is
    // the assertion 'u5 |> int (Mcolon1).
    expect(printCore(parse(intToInt)).text).toBe(
      "(('u1: any) => {\n  exists 'u3 {\n    exists 'u4 {\n      'u4 = {\n        'u3 = (('1: any) => {\n          exists '2 {\n            exists 'u5 {\n              '2 = int['1];\n              'u5 = 'u1['2];\n              'u5 |> int\n            }\n          }\n        })\n      };\n      'u3\n    }\n  }\n})",
    );
  });

  it("binds MFUN's p to the parameter's value and calls the wrapped function with it", () => {
    // λu. p := (u ⇝ at); q := f[p]; q ⇝ bt: for a tuple parameter p is the
    // tuple of its items' values, named like the parameter's parts.
    const core = printCore(parse("type{(a: int, b: int) => :int}")).text;
    expect(core).toContain("'2 = (a, b);");
    expect(core).toContain("'u5 = 'u1['2];");
  });
});

describe("type{t}", () => {
  it.each([
    // A tuple term matches item by item, so a function item is wrapped (MTUP).
    ["T := type{((:int) => :int,)}; w := T[(((n: any) => n + 1),)]; w[0][3]", ["4"]],
    ["T := type{((:int) => :int,)}; w := T[(((n: any) => (n,)),)]; w[0][3]", []],
    // A choice of terms matches either.
    ["T := type{0 | (:tuple)}; T[0] | T[1] | T[(1,)]", ["0", "(1,)"]],
    // A range annotation keeps its meaning when it declares names.
    [
      "inc := (n: any) => n + 1; T := type{(x: int) => :{t := inc; t}}; T[((n: any) => n)][3]",
      ["4"],
    ],
    // Generated names stay fresh: nested wrappers never capture each other's names.
    ["f := (g := type{0}) => g[0]; f[((n: any) => n)]", ["0"]],
    ["T := type{(:int) => (:int) => :int}; T[((x: any) => ((n: any) => n + 1))][0][3]", ["4"]],
    // A tuple's other items keep the steps that compute them, in order.
    ["T := type{(1 + 2 * 3, :int)}; T[(7, 4)] | T[(8, 4)]", ["(7, 4)"]],
    ["id := (x: any) => x; T := type{(id(:int), :int)}; T[(1, 2)]", ["(1, 2)"]],
    ["inc := (n: any) => n + 1; T := type{(:{t := inc; t},)}; T[(3,)]", ["(4,)"]],
    // A sequence's earlier statements run; its last expression is the term.
    ["type{0; (:int) => :int}[((n: any) => n + 1)][3]", ["4"]],
    // Declarations before a term, nested tuples, and definitions match through.
    ["type{y := 1; (:int) => :int}[((n: any) => n + 1)][3]", ["4"]],
    ["K := (x: any) => 42; T := type{((:K,), :int)}; T[((3,), 4)]", ["((42,), 4)"]],
    ["K := (x: any) => 42; T := type{x := :K}; T[3]", ["42"]],
    ["T := type{f := (:int) => :int}; T[((n: any) => n + 1)][3]", ["4"]],
    // Items are computed and matched in turn, so choices keep the source order.
    [
      "A := (x: any) => x | x + 10; T := type{(:A, 1 | 2)}; exists y { T[(0, y)] }",
      ["(0, 1)", "(0, 2)", "(10, 1)", "(10, 2)"],
    ],
    // Annotations, equations and var scopes are terms too.
    ["K := (x: any) => 42; type{x: K}[3]", ["42"]],
    ["K := (x: any) => 42; type{(:K) = (:K)}[3]", ["42"]],
    ["type{var v := 0; (:int) => :int}[((n: any) => n + 1)][3]", ["4"]],
    ["T := type{(f: type{(:int) => :int},)}; T[(((n: any) => n + 1),)][0][3]", ["4"]],
    // A tuple rejects a wrong item before computing the next one.
    ["type{(0, int(()))}[(1, 2)] | 42", ["42"]],
    // type{t} is itself a function term, (x := t) => x.
    ["type{type{0}}[((n: any) => n)][0]", ["0"]],
    ["type{type{0}}[((n: any) => n)][1]", []],
    // Any term is a type: its values are the ones that match it.
    ["t := type{0 | 1}; f := (x: t) => x + 1; f[0] | f[2] | f[1]", ["1", "2"]],
    ["t := type{:int}; t[3] | t[(3,)]", ["3"]],
    ["t := type{(:int, :int)}; t[(1, 2)] | t[3] | t[(1, ())]", ["(1, 2)"]],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });
});

describe("equations as terms", () => {
  it("match both sides and unify the results", () => {
    // Both sides become int, the same function, so they unify (measured
    // Q2: the rewriter gives int).
    expect(run("type{exists x, y { x = y }}[int]").answers.map((a) => a.text)).toEqual(["int"]);
  });
});

describe(":t as an expression", () => {
  it("is an unknown of type t, as ∃u. u ⇝ :t", () => {
    expect(answers("x := :int; x = 4; x")).toEqual(["4"]);
    expect(answers("x := :int; x = (4,); x")).toEqual([]);
    expect(run(":int").status).toBe("stuck");
  });

  it("makes a function that returns an unknown of its type", () => {
    expect(answers("f := (:int) => :int; y := f[1]; y = 7; y")).toEqual(["7"]);
  });
});
