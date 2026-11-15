import { describe, expect, it } from "vite-plus/test";
import type { Expression } from "./ast.ts";
import { corePrinted, printCore } from "./coreView.ts";
import { infer } from "./infer.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { countText, shapeText } from "./shape.ts";
import { catalog } from "./ui/catalog.ts";

function shown(info: ReturnType<ReturnType<typeof infer>["info"]>): string {
  if (info === undefined) return "unreached";
  const parts = [shapeText(info.shape), info.count === null ? "no result" : countText(info.count)];
  if (info.binder !== null) parts.push(`${info.binder.name}: ${shapeText(info.binder.shape)}`);
  return [...parts, ...info.notes].join(" · ");
}

/** The whole program's shape and count. */
function program(source: string): string {
  const parsed = parse(source);
  return shown(infer(parsed).info(parsed));
}

/** Every node, in pre-order, with the source text it came from. */
function nodes(parsed: Expression, source: string): { node: Expression; text: string }[] {
  return printCore(parsed).printed.map(({ expression }) => ({
    node: expression,
    text: expression.source ? source.slice(expression.source.start, expression.source.end) : "",
  }));
}

/** The outermost node of a kind whose source is exactly text. */
function at(source: string, kind: Expression["kind"], text: string): string {
  const parsed = parse(source);
  const found = nodes(parsed, source).find(
    (entry) => entry.node.kind === kind && entry.text === text,
  );
  if (found === undefined) throw new Error(`No ${kind} node for ${text}`);
  return shown(infer(parsed).info(found.node));
}

/** The facts shown at the outermost node of a kind whose source is exactly text. */
function factsAt(source: string, kind: Expression["kind"], text: string): readonly string[] {
  const parsed = parse(source);
  const found = nodes(parsed, source).find(
    (entry) => entry.node.kind === kind && entry.text === text,
  );
  if (found === undefined) throw new Error(`No ${kind} node for ${text}`);
  return infer(parsed).info(found.node)?.facts ?? [];
}

describe("facts", () => {
  it.each([
    // A comparison that holds is shown once it succeeds, in source names.
    ["f := (x: int) => { x > 5; x }; f[7]", "compare", "x > 5", ["x ≥ 6"]],
    ["f := (x: int, y: int) => { x < y; x }; f[1, 2]", "compare", "x < y", ["x ≤ y - 1"]],
    // An else knows the negation of a single comparison.
    [
      "f := (x: int) => if (x > 5) then { 0 } else { x > 0; x }; f[1]",
      "compare",
      "x > 0",
      ["x ≤ 5", "x ≥ 1"],
    ],
    // Facts inside all{} do not hold after it.
    ["f := (x: int) => { all{ x > 5 }; x }; f[1]", "variable", "x", []],
  ] as const)("%s shows at %s %s: %j", (source, kind, text, expected) => {
    expect(factsAt(source, kind, text)).toEqual(expected);
  });

  it.each([
    // The facts decide comparisons, so counts sharpen.
    ["x := 7; x > 3", "int · succeeds · x: int"],
    ["x := 7; x > 9", "none · fails · x: int"],
    ["x := 1 | 2; y := if (x > 1) then { x } else { 2 }; y = 2", "int · 2..2 · x: int"],
    ["(3, 7)[1]", "int · succeeds"],
    ["(3, 7)[2]", "none · fails"],
  ])("%s gives %s", (source, expected) => {
    expect(program(source)).toBe(expected);
  });

  it.each([
    // A value an if only tested keeps its facts after it.
    "f := (x: int)<succeeds> => { if (x > 9) then { 0 } else { 0 }; if (x > 5) then { x > 3; 0 } else { 0 } }",
    "f := (a: int)<succeeds> => { b := if (a > 0) then { a } else { 1 }; if (b > a) then { b > a; 0 } else { 0 } }",
    // Facts about dead temporaries make room for new ones.
    `f := (x: int, y: int)<decides> => { ${Array.from({ length: 40 }, (_, i) => `v${i} := y * ${i + 2}; v${i} > 0;`).join(" ")} check<succeeds>{ if (x > 5) then { x > 3; 0 } else { 0 } } }`,
  ])("verifies %s", (source) => {
    const inference = infer(parse(`${source}; 0`));
    expect(inference.complete).toBe(true);
    expect(inference.diagnostics.map((diagnostic) => diagnostic.message)).toEqual([]);
  });
});

describe("inferred shapes", () => {
  it.each([
    ["42", "int · succeeds"],
    ["(1, (2, 3))", "(int, (int, int)) · succeeds"],
    ["1 | (2, 3)", "int | (int, int) · 2..2"],
    // Tuples of one arity join item by item.
    ["(1, 2) | (3, (4, 5))", "(int, int | (int, int)) · 2..2"],
    ["all{1 | 2 | 3}", "(int, int, int) · succeeds"],
    // A count that is not exact collects into a tuple of any length.
    ["all{x := 1 | 2 | 3; x > 1}", "[]int · succeeds"],
    ["f := (x: any) => x; f", "function · succeeds · f: function"],
    ["var r := (1, 2); r", "(int, int) · succeeds · r: (int, int)"],
    // any returns its argument as it is, whatever its shape, exactly once.
    ["any[1 | (2, 3)]", "int | (int, int) · 2..2 · $1: int | (int, int)"],
    ["exists u { any[u] }", "any · succeeds · u: any"],
    ["x: any; x", "any · succeeds · x: any"],
    // type is a partial identity on functions, as int is on integers.
    ["type[int]", "function · succeeds"],
    ["type[3]", "none · fails"],
    ["t: type; t", "function · succeeds · t: function"],
    ["f := (t: type)<fails> => int[t]; f[int]", "none · fails · f: function"],
  ])("%s gives %s", (source, expected) => {
    expect(program(source)).toBe(expected);
  });

  // The tuple alternative is stuck at the sum, so it may give no result.
  it("narrows a variable with each equation, as unification binds it", () => {
    expect(at("x := 1 | (2, 3); y := x + 1; y", "exists", "x := 1 | (2, 3); y := x + 1; y")).toBe(
      "int · 0..2 · x: int",
    );
  });

  it("analyzes a call with the argument's shape", () => {
    expect(program("id := (x: any) => x; (id[3], id[(1, 2)])")).toBe(
      "(int, (int, int)) · succeeds · id: function",
    );
  });

  it("follows aliases between unknowns", () => {
    expect(program("exists x, y { x = y; y = 7; x }")).toBe("int · succeeds · x: int");
  });

  it("shows a function no call reaches with an unknown argument", () => {
    const source = "f := (x: any) => (x, x + 1); 0";
    expect(at(source, "lambda", "(x: any) => (x, x + 1)")).toBe("function · succeeds");
    // The body is MTup on the result: its tuple of fresh unknowns is shaped
    // before the items' matches bind them (the analysis runs forward).
    expect(at(source, "tuple", "(x, x + 1)")).toBe("(any, any) · succeeds");
  });

  it("joins every write to a reference", () => {
    // A var's content is every value written to it anywhere, in any order.
    expect(program("var c := 0; set c = (1, 2); c")).toBe(
      "int | (int, int) · succeeds · c: int | (int, int)",
    );
  });
});

describe("function signatures", () => {
  /** The shape of the name a program's first declaration binds, as the Core view shows it. */
  function bound(source: string): string {
    const parsed = parse(source);
    const inference = infer(parsed);
    const binder = inference.info(parsed)?.binder;
    if (binder == null) throw new Error("The program declares no name first.");
    return inference.shapeText(binder.shape);
  }

  it.each([
    ["positive := (n: any) => { n > 0; n }; positive[5]", "(int)<decides> => int"],
    [
      "fact := (n: any) => if (n = 0) then { 1 } else { n * fact(n - 1) }; fact(5)",
      "(int)<succeeds> => int",
    ],
    ["nat := (n: any) => n | nat[n + 1]; nat[0]", "(int)<1..∞> => int"],
    // A tuple domain is the parameter list; a function in it is a signature too.
    [
      "twice := (f: type{(:int) => :int}, x: int) => f[f[x]]; twice[((n: any) => n + 1), 3]",
      "(((int)<succeeds> => int), int)<succeeds> => int",
    ],
    // A function no call reaches takes any argument; its parameter still binds surely.
    // The analysis does not see that MTup's split of a new unknown cannot fail.
    ["pair := (x: any) => (x, x); 0", "(any)<decides> => (any, any)"],
    [
      "f := ((x: any) => x) | ((x: any) => (x,)); f[1]",
      "((int)<succeeds> => int) | ((int)<succeeds> => (int,))",
    ],
    // A built-in function is a signature too, never confused with an integer.
    ["wrap := (f: any) => f[3]; wrap[int]; wrap", "((any)<decides> => int)<succeeds> => int"],
    ["x := 1 | int; x", "int | ((any)<decides> => int)"],
    ["t := any; t", "(any)<succeeds> => any"],
    // A function inside a tuple or array is grouped.
    // 1 > 0 surely holds, so all collects exactly one function.
    ["xs := all{f := (x: any) => x; 1 > 0; f}; xs", "(((any)<succeeds> => any),)"],
  ])("%s gives %s", (source, expected) => {
    expect(bound(source)).toBe(expected);
  });

  it("writes a shared signature out a bounded number of times", () => {
    const many = Array.from({ length: 100 }, () => "id").join(", ");
    const text = bound(`id := (x: any) => x; id[(${many})]`);
    expect(text.length).toBeLessThanOrEqual(401);
    expect(text).toContain("function");
  });
});

describe("inferred counts", () => {
  it.each([
    ["1 | 2", "2..2"],
    ["fail", "fails"],
    ["x := 1 | 2; x > 1", "0..2"],
    ["one{1 | 2}", "succeeds"],
    ["one{x := 1 | 2; x > 1}", "decides"],
    // Neither 1 nor 2 is greater than 5: the facts say so.
    ["one{x := 1 | 2; x > 5}", "fails"],
    ["if (x := 1 | 2; x > 1) then { x } else { 0 }", "succeeds"],
    ["for (x := 1 | 2) { x | 10 }", "4..4"],
    ["for (x := 1 | 2) { x > 1 }", "decides"],
    // The index is unknown, so indexing forks over the three positions.
    ["xs := (3, 7, 4); exists i { xs[i] }", "3..3"],
    // A type check on an unknown waits; the binding later is where it may fail.
    ["xs := (3, 7, 4); i: int; i > 0; xs[i]", "0..3"],
    ["(1, 2) = 3", "fails"],
  ])("%s gives %s", (source, expected) => {
    expect(program(source).split(" · ")[1]).toBe(expected);
  });

  it("iterates a recursive function to a fixpoint", () => {
    const factorial = "fact := (n: any) => if (n = 0) then { 1 } else { n * fact(n - 1) }; fact(5)";
    expect(program(factorial)).toBe("int · succeeds · fact: function");
    // Earlier rounds, which saw the recursive call give no result yet, do not show.
    expect(at(factorial, "check", "fact(n - 1)")).toBe("int · succeeds");
    expect(program("nat := (n: any) => n | nat[n + 1]; nat[0]")).toBe("int · 1..∞ · nat: function");
    expect(program("loop := (x: any) => loop[x]; loop[1]")).toBe(
      "none · no result · loop: function",
    );
  });

  it("notes a check whose body's count may be wrong", () => {
    expect(at("f := (x: any) => x > 0; f(1)", "check", "f(1)")).toBe(
      "int · succeeds · may get stuck: its body gives 0 to 1 results",
    );
    expect(program("check<succeeds>{1 | 2}")).toBe(
      "none · fails · is stuck: its body gives 2 results",
    );
    expect(program("check<decides>{1 | fail}")).toBe("int · succeeds");
  });

  it("notes an equation whose sides cannot meet", () => {
    // (Not `x = (1, 2)`: a tuple is matched against x, MTup, a node of its own.)
    expect(at("x := 1; x = (1 + 1)", "equal", "x = (1 + 1)")).toBe(
      "none · fails · fails: the two sides cannot be equal",
    );
  });

  // Inference is not enforced, but it should never claim fewer or more
  // results than a finished run gives.
  it.each(catalog.filter((example) => example.expectedStatus === "complete"))(
    "is consistent with the run of $id",
    (example) => {
      const parsed = parse(example.source);
      const count = infer(parsed).info(parsed)?.count ?? null;
      const answers = example.expectedAnswers.length;
      if (count === null) expect(answers).toBe(0);
      else {
        expect(count.min).toBeLessThanOrEqual(answers);
        expect(count.max).toBeGreaterThanOrEqual(answers);
      }
    },
  );
});

describe("inference against runs", () => {
  // Each finished run's answers fall within the inferred count, and each
  // answer's shape within the inferred shape: closures keep their captures,
  // aliases survive tuples, results and parameters, a tuple that would
  // contain itself gives no result (the run is stuck on it, as Essential
  // Verse, which has no occurs check, is),
  // references join every write, and callees and paths stay isolated.
  it.each([
    "mk := (x: any) => (y: any) => x; f := mk[1] | mk[(2, 3)]; f[0]",
    // A body's analysis stands for every argument of its call key: a
    // constant inside an argument must not specialize it.
    "f := (p: any) => { p[0] > 0; 0 }; f[(5, 1)] | f[(-5, 1)]",
    "f := (n: any) => if (n = 0) then { 1 } else { n * f[n - 1] }; f[3]",
    "n := 5; f := (x: any) => { n > 3; x }; f[1] | f[2]",
    "exists n { ((n = 5) | (n = -5)); f := (x: any) => { n > 3; x }; f[1] }",
    "exists n { ((n = 5) | (n = -5)); f := (x: any) => { n > 3; x }; f[1] | f[2] }",
    // A capture's constant inside a callee must not reach a cached result
    // that another path, where the capture differs, reuses.
    "exists a { g := ((n: any) => { a > 5; n }); x := (0 | 1); if (x = 0) then { a = 7; g[0] } else { a = 1; g[0] } }",
    "wrap := (f: any) => (x: any) => f[x]; id := (x: any) => x; g := wrap[id]; h := wrap[g]; h[1]",
    "r := alloc[0]; s := r; write[s, (1, 2)]; read[r]",
    "var r := 0; all{set r = (1, 2); 0}; r",
    "var r := 0; (set r = (r,); r) | (set r = (r,); r)",
    "var r := 0; for (x := 1 | 2) { set r = (r,); 0 }; r",
    "var r := 0; f := (n: any) => { set r = (r,); if (n = 0) then { 0 } else { f[n - 1] } }; f[2]; r",
    "f := int | tuple; exists x { f[x]; x = 0; x }",
    "exists i { ((i = 0) | 1); (3, 7)[i] }",
    "id := (x: any) => x; exists i { j := id[i]; (3, 7)[j] }",
    "exists i, j { (j,) = (i,); (3, 7)[j] }",
    "f := (i: any,) => (3, 7)[i]; exists i { f[(i,)] }",
    "if (exists i { 1 }) then { (3, 7)[i] } else { 0 }",
    "exists x { x = (x,); 0 }",
    "for (1 > 2) { loop := (x: any) => loop[x]; loop[0] } | 1",
    // Values that may hide unknowns: joins, nested results, indexed items, reference contents.
    "exists x { y := all{int[x]}; x = (); y }",
    "exists i { for (1 | 2) { (3,7)[i] } }",
    "exists x,y { ((x=y) | (x=y)); x=(y,); 0 }",
    "exists i { j := i | i; (3,7)[j] }",
    "exists x { x = one{(x,)}; 0 }",
    "f := one{exists i { (x: any) => (3,7)[i] }}; f[0]",
    "exists i { j := (i,)[0]; (3,7)[j] }",
    "exists i { r := alloc[i]; j := read[r]; (3,7)[j] }",
    // Shared terms, later for iterations, and indices that may hide unknowns.
    "f := (x: any) => f[(x,x)]; 0",
    "for (exists i { 1 | 2 }) { (3,7)[i] }",
    "exists i { for (x := 1 | (2 > 1)) { i = x } }",
    "exists i { var j := i; (3,7)[j] }",
    "f := all{exists i { (x: any) => (3,7)[i] }}[0]; f[0]",
    // Effects of approximated and unknown calls, containment by alternative, unused closures.
    "exists i { f := (n: any) => if (n=0) then { (3,7)[i] } else { f[n-1]; i=0 }; f[1] }",
    "all{1 > 0; (all{1 > 0} | ((1,), (2,)))} | (((1,), 2),)",
    "r := alloc[0]; f := (x: any) => write[r,x]; f[0]; g := one{f | int | tuple | alloc | read | write | ((x: any) => x)}; g[(1,2)]; read[r]",
    "f := (x: any) => (y: any) => f[x]; 0",
    // Waiting arithmetic, transitive closure state, opacity in fixpoints, bounded work.
    "exists i { i = i + 0; (3,7)[i] }",
    "exists i { g := (x: any) => (3,7)[i]; bind := (x: any) => i=0; f := (n: any) => if (n=0) then { g[0] } else { bind[0]; f[n-1] }; f[1] }",
    "f := (n: any) => if (n=0) then { 0=0; 0 } else { i := f[n-1]; (3,7)[i]; :int }; j := f[2]; (3,7)[j]",
    "f := (x: any) => (f[((y: any) => x[y])], f[((y: any) => x[y])]); 0",
    // No result times a pending recursion is none; shapes built from shared parts stay small.
    "f := (x: any) => {fail; f[x]}; for (1 > 0) {f[0]}",
    "all{f := (x: any) => {fail; f[x]}; for (1 > 0) {f[0]}}",
    "u := (z: any) => { id := (y: any) => y; x0 := 0; x1 := all{x0 | x0}; x2 := all{x1 | x1}; x3 := all{x2 | x2}; x4 := all{x3 | x3}; x5 := all{x4 | x4}; x6 := all{x5 | x5}; x7 := all{x6 | x6}; x8 := all{x7 | x7}; x9 := all{x8 | x8}; x10 := all{x9 | x9}; x11 := all{x10 | x10}; x12 := all{x11 | x11}; x13 := all{x12 | x12}; x14 := all{x13 | x13}; x15 := all{x14 | x14}; x16 := all{x15 | x15}; x17 := all{x16 | x16}; x18 := all{x17 | x17}; x19 := all{x18 | x18}; x20 := all{x19 | x19}; x21 := all{x20 | x20}; x22 := all{x21 | x21}; x23 := all{x22 | x22}; x24 := all{x23 | x23}; id[x24] }; 0",
    // Closures nested in tuples bring their state to call keys; wide shared shapes stay small.
    "exists i { g := (x: any) => (3,7)[i]; bind := (x: any) => i=0; f := (n: any, ((g: any,b: any),)) => if (n=0) then { g[0] } else { b[0]; f[n-1, all{(g,b)}] }; f[1, all{(g,bind)}] }",
    // Waiting sums as pending cells, in bindings and in call keys; partial keys.
    "f := (n: any,i: any) => if(n=0) then {(3,7)[i]} else {j:=i+0; f[n-1,j]; i=5}; i:int; f[1,i]",
    "exists i { box := all{((x: any) => (3,7)[i], (x: any) => i=0)}; w := (x: any) => box; f := (n: any,(((w: any,),),)) => exists g,b { ((g,b),)=w[0]; if(n=0) then {g[0]} else {b[0]; f[n-1,all{((w,),)}]} }; f[1,all{((w,),)}] }",
    "exists i { i = i + 0; (3,7)[i] }",
    "exists x, y { x = y + 3; x = 7; y = 5; x }",
    "exists x, y { x = y + 3; y = 5; x }",
    // A recursion hit releases what captured helpers can bind.
    "exists i { b := (x: any) => i=x; f := (n: any) => if (n=0) then {b[0]} else {f[n-1]; b[1]}; f[1] }",
    // Arithmetic on a value that may not be an integer; items rebuilt from unsure cells.
    "x := 1 | (); x+1; int[x]",
    "all{x := 1 | (); x+1; int[x]}",
    "exists i { t := (i,) | (0,); j := t[0]; (3,7)[j] }",
    // Wide shared terms, hidden aliases, call keys with captured state, callee containment.
    "f := (x: any) => f[(x,x,x,x,x,x,x,x)]; 0",
    "exists i,j { ((i = (j,)) | 0); j = i; 0 }",
    "exists i { f := (n: any) => if (n = 0) then { (3,7)[i] } else { i = 0; f[n-1] }; f[1] }",
    "f := (x: any) => (x,); g := (x: any) => x; xs := (f,) | all{1 > 0; g}; xs[0][3]",
  ])("%s", (source) => {
    const parsed = parse(source);
    const run = new Machine(parsed).run(5000);
    // A run stuck for good has given all its answers.
    expect(["complete", "stuck"]).toContain(run.status);
    const info = infer(parsed).info(parsed);
    const answers = run.answers.length;
    if (info?.count == null) expect(answers).toBe(0);
    else {
      if (run.status === "complete") expect(info.count.min).toBeLessThanOrEqual(answers);
      expect(info.count.max).toBeGreaterThanOrEqual(answers);
    }
  });

  it("bounds its walks through terms that share their parts", () => {
    // Its call keys are cut short, so the recursion is left unknown rather
    // than reused. <iterates>: a declared count would summarize the call.
    expect(program("f := (x: any)<iterates> => f[(x, x, x)]; f[0]")).toBe(
      "any · iterates · f: function",
    );
    expect(
      program("f := (x: any)<iterates> => f[(x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x)]; 0"),
    ).toBe("int · succeeds · f: function");
  });

  it("bounds how deep analysis nests, so the host stack holds", () => {
    const deep = `f := (x: any) => { ${"0; ".repeat(300)}f[((y: any) => x[y])] }; 0`;
    const parsed = parse(deep);
    expect(infer(parsed).complete).toBe(false);
    expect(program(deep)).toBe("int · succeeds · f: function");
  });

  it("bounds the size of shapes built from shared parts", () => {
    const rows = [1, 2, 3, 4, 5].map((n) => {
      const xs = Array.from({ length: 48 }, () => `x${n - 1}`).join(", ");
      const ys = Array.from({ length: 48 }, () => `y${n - 1}`).join(", ");
      return `x${n} := (${xs}) | (${ys}); y${n} := x${n}`;
    });
    const source = `u := (z: any) => { x0 := 0; y0 := 0; ${rows.join("; ")}; x5 }; 0`;
    expect(program(source)).toBe("int · succeeds · u: function");
  });

  it("gives a condition's declaration the count of its own body", () => {
    const source = "if (1 | 2; x := 3) then { x } else { 0 }";
    expect(at(source, "exists", "x := 3")).toBe("int · succeeds · x: int");
  });

  it("keeps identity where the shapes alone would lose it", () => {
    expect(program("id := (x: any) => x; exists i { j := id[i]; (3, 7)[j] }")).toBe(
      "int · 2..2 · id: function",
    );
    // x ⇝ (x,) is MTup: x is a tuple of one new part before that part meets x.
    expect(program("exists x { x = (x,); 0 }")).toBe("int · fails · x: (any,)");
    expect(program("mk := (x: any) => (y: any) => x; f := mk[1] | mk[(2, 3)]; f[0]")).toBe(
      "int | (int, int) · 2..2 · mk: function",
    );
  });
});

describe("corePrinted", () => {
  it("finds the node printed at a range, and the innermost node at an offset", () => {
    const view = printCore(parse("x := 1 | 2; x + 1"));
    const sum = view.text.indexOf("x + 1");
    const exact = corePrinted(view, { start: sum, end: sum + 5 });
    expect(exact?.expression.kind).toBe("arithmetic");
    const one = view.text.indexOf("1 |");
    expect(corePrinted(view, { start: one, end: one })?.expression.kind).toBe("integer");
  });

  it("finds a node printed twice at the occurrence clicked", () => {
    const view = printCore(parse("twice := (f: type{(:int) => :int}, x: int) => f[f[x]]; 0"));
    const last = view.text.lastIndexOf("'u3");
    expect(last).toBeGreaterThan(view.text.indexOf("'u3"));
    expect(corePrinted(view, { start: last, end: last })?.core.start).toBe(last);
  });
});

describe("verify", () => {
  /** Each diagnostic as its node's source, message and culprits' sources. */
  function diagnosed(source: string): string[] {
    const text = (node: Expression) =>
      node.source === undefined ? "?" : source.slice(node.source.start, node.source.end);
    return infer(parse(source)).diagnostics.map(
      (diagnostic) =>
        `${text(diagnostic.node)}: ${diagnostic.message}${diagnostic.culprits
          .map((culprit) => ` @ ${text(culprit)}`)
          .join("")}`,
    );
  }

  it.each([
    "positive := (n: int)<decides> => { n > 0; n }; positive[1]",
    // The parameter's matches are the domain, outside the check.
    "double := (n: int)<succeeds> => n + n; double[1]",
    "swap := (a: any, b: any)<succeeds> => (b, a); swap[1, 2]",
    "fact := (n: int)<succeeds> => if (n = 0) then { 1 } else { n * fact[n - 1] }; fact[3]",
    "abs := (n: int)<succeeds> => if (n > 0) then { n } else { 0 - n }; abs(3)",
    "never := (n: int)<fails> => { n = (n, 1) }; 0",
    // A function with no effect is <succeeds>, as in Verse.
    "id := (n: int) => n; id[1]",
    // <iterates> allows any number of results: no count is checked.
    "range := (n: int)<iterates> => (n | n + 1 | n + 2); range[1]",
    "none := (n: int)<iterates> => { n = (n, 1) }; 0",
    // Verify assumes an unknown function keeps its contract, tuple ranges too.
    "apply := (f: type{(:int)<decides> => :int}, x: int)<decides> => f[x]; 0",
    "k := (f: type{(:int)<succeeds> => :int})<succeeds> => f[1] + 1; k[((n: any) => n)]",
    "k := (f: type{(:int)<succeeds> => (:int, :int)})<succeeds> => f[1]; k[((n: any) => (n, n))]",
  ])("accepts %s", (source) => {
    expect(diagnosed(source)).toEqual([]);
  });

  it.each([
    [
      "safe := (n: int)<succeeds> => { n > 0; n }; safe[3]",
      "(n: int)<succeeds> => { n > 0; n }: declared <succeeds>, but this function may fail @ n > 0",
    ],
    [
      "pick := (n: int)<decides> => (n | n + 1); pick[3]",
      "(n: int)<decides> => (n | n + 1): declared <decides>, but this function may give several results @ (n | n + 1)",
    ],
    [
      "z := (n: int)<fails> => { n = 1 }; z[1]",
      "(n: int)<fails> => { n = 1 }: declared <fails>, but this function may succeed",
    ],
    [
      "f := (x: any)<succeeds> => fail; 0",
      "(x: any)<succeeds> => fail: declared <succeeds>, but this function fails @ fail",
    ],
    // An if condition is a failure context: the culprit is in the then body.
    [
      "f := (n: int)<succeeds> => if (n > 0) then { n = 1 } else { 0 }; 0",
      "(n: int)<succeeds> => if (n > 0) then { n = 1 } else { 0 }: declared <succeeds>, but this function may fail @ { n = 1 }",
    ],
    // An equation on an assumed result only decides.
    [
      "k := (f: type{(:int)<succeeds> => :int})<succeeds> => { f[1] = 2 }; 0",
      "(f: type{(:int)<succeeds> => :int})<succeeds> => { f[1] = 2 }: declared <succeeds>, but this function may fail @ { f[1] = 2 }",
    ],
    // A known function that breaks a contract's effect, at its own culprit.
    [
      // apply is <iterates>: its call does give two results here, which the type forbids.
      "apply := (f: type{(:int)<decides> => :int}, x: int)<iterates> => f[x]; apply[((n: int)<iterates> => n | 0), 3]",
      "(:int)<decides> => :int: declared <decides>, but a function of this type may give several results @ n | 0",
    ],
    // f(x) is check<succeeds>{f[x]}, an effect written at the call.
    [
      "positive := (n: int)<decides> => { n > 0; n }; positive(-1)",
      "positive(-1): may get stuck: its body gives 0 to 1 results",
    ],
    // No count written: <succeeds>, and the message says it was not written.
    [
      "positive := (n: int) => { n > 0; n }; positive[1]",
      "(n: int) => { n > 0; n }: a function with no effect is <succeeds>, but this one may fail @ n > 0",
    ],
    // check<iterates> allows any count.
    [
      "f := (n: int)<succeeds> => check<iterates>{ n | n }; 0",
      "(n: int)<succeeds> => check<iterates>{ n | n }: declared <succeeds>, but this function may give several results @ check<iterates>{ n | n }",
    ],
  ])("diagnoses %s", (source, expected) => {
    expect(diagnosed(source)).toEqual([expected]);
  });

  // A body's own exists stays in the checked part, apart from the domain's
  // match on the outer x (see bodySpine).
  it.each([
    "x := 3; f := (x)<succeeds> => { x := 4; x }; f(3)",
    "f := (x)<succeeds> => { x: int; x + 1 }; x := 5; f[5]",
  ])("finds nothing wrong in %s", (source) => {
    expect(diagnosed(source)).toEqual([]);
  });

  // Review repros: each must keep its verdict.
  it.each([
    // An equation on a contract's unknown tuple may fail on its length.
    [
      "k := (f: type{(:int)<succeeds> => :tuple})<succeeds> => { f[1] = () }; k[((n: any) => (1,))]",
      2,
    ],
    // Verify reads what its own call writes.
    ["f := (x: any)<fails> => { var r := 1; r + 1 }; 0", 1],
    ["f := (x: any)<succeeds> => { var r := 1; r + 1 }; 0", 0],
    // A closure made inside another call keeps the cells it captured.
    ["outer := (n: int)<succeeds> => (x: any)<succeeds> => n + 1; g := outer[2]; g[0]", 0],
    // A parameter that never matches leaves nothing to check.
    ["f := (x := fail)<fails> => 1; f[0]", 0],
    // A contract around functions the analysis follows sees what they bind;
    // verify takes the captured x as possibly bound already, so x=0 may fail.
    [
      "k := (u: any)<succeeds> => exists x { f := type{(:int)<succeeds> => :int}[one{((a: any)<decides> => {x=0; 0}) | ((a: any) => a)}]; f[1]; x=1 }; k[0]",
      2,
    ],
    // One around a value it lost track of is not trusted.
    [
      "k := (u: any)<succeeds> => exists x { f := type{(:int)<succeeds> => :int}[one{((a: any)<decides> => {x=0; 0}) | int | tuple | alloc | read | write | ((a: any) => a)}]; f[1]; x=1 }; k[0]",
      4,
    ],
    // f(x) is checked in verify too, and an uncalled function's pass reports nothing.
    ["k := (f: type{(:int)<decides> => :int})<succeeds> => f(1); k[((n: any) => n)]", 1],
    ["k := (f: type{(:int)<succeeds> => :int})<succeeds> => f(1); 0", 0],
    // A capture bound after the closure is made, on another branch.
    ["exists x { f := (u: any)<succeeds> => int[x]; (x=(); f[0]) | 0 }", 1],
    // A function whose shape was widened to any is not a skolem.
    [
      "k := (u: any)<decides> => { t := all{((((n: any)<iterates> => n | 0,),),)}; g := type{(:int)<decides> => :int}[t[0][0][0][0]]; g[1] }; k[0]",
      2,
    ],
    // Nor one made only inside another verify.
    [
      "mk := (x: any) => (y: any)<succeeds> => fail; f := (x: any)<succeeds> => (z: any)<succeeds> => mk[0]; 0",
      0,
    ],
    // A check no call can reach is not reported.
    ["f := (x := fail)<fails> => check<succeeds>{fail}; 0", 0],
    // A contract holds for ground arguments; an unknown one may give more.
    // The function passed declares <decides> too, so the wrapper's call to it
    // on the unknown i is checked where it is made, as any declared call.
    [
      "k := (f: type{(:int)<decides> => :int})<decides> => exists i { f[i] }; k[((i: any)<decides> => (1, 2)[i])]",
      4,
    ],
    // Nothing after an assumed call with no result runs.
    [
      "k := (f: type{(:int)<fails> => check<succeeds>{fail}})<fails> => f[0]; k[((n: any)<fails> => fail)]",
      0,
    ],
    // A write in one verify's call is seen by the functions verified after it.
    [
      "var r := 1; g := (u: any)<succeeds> => int[r]; f := (u: any)<succeeds> => { set r = (); all{g[0]} }; 0",
      1,
    ],
    // The domain's equations narrow the parameter for the body.
    ["f := (x := 0)<succeeds> => int[x]; f[0]", 0],
    ["f := (x := 0)<fails> => tuple[x]; f[0]", 0],
    // A reference argument may reach an unknown through its content.
    [
      "k := (f: type{(r: any)<decides> => :int})<decides> => exists i { p := alloc[i]; f[p] }; 0",
      1,
    ],
    // Nothing after a var whose initializer fails runs.
    ["f := (x: any)<fails> => { var r := fail; check<succeeds>{fail} }; 0", 0],
    // An argument of any shape may be a reference to an unknown.
    [
      "k := (f: type{(r: any)<decides> => :int}, r: any)<decides> => f[r]; exists i { k[((r: any)<iterates> => (1,2)[read[r]]), alloc[i]] }",
      3,
    ],
    // Nothing after a statement that never returns runs.
    [
      "var r := 1; loop := (x: any) => loop[x]; f := (u: any)<fails> => { var x := loop[0]; set r = () }; g := (u: any)<succeeds> => int[r]; g[0]",
      0,
    ],
    // A body whose parameter cannot match makes no closure and reaches no check.
    ["mk := () => (y: any)<succeeds> => fail; mk[0]", 0],
    // mk itself is verified, as every function term is (<succeeds> with no
    // effect written), and its verification reaches the check.
    ["mk := () => check<succeeds>{fail}; mk[0]", 2],
    // Parts unpacked from an assumed result are values to come too.
    [
      "k := (f: type{(:int)<succeeds> => :tuple})<succeeds> => if (exists a { (a,) = f[0] }) then { a=0; 0 } else { 0 }; k[((n: any) => (1,))]",
      2,
    ],
    // An assumed callback may write what its captures reach.
    [
      "var r := 0; mutate := (n: any) => { set r = (); 0 }; k := (f: type{(:int)<succeeds> => :int})<succeeds> => { f[0]; int[r] }; k[mutate]",
      2,
    ],
    // A fresh reference stored where a callback can reach it escapes.
    [
      "var saved := alloc[0]; k := (f: type{(:int)<succeeds> => :int})<succeeds> => { r := alloc[0]; set saved = r; f[0]; int[read[r]] }; mutate := (n: any) => { write[saved, ()]; 0 }; k[mutate]",
      2,
    ],
    // A skolem stays trusted through a branch that keeps it.
    [
      "k := (f: any)<succeeds> => { if (int[f]) then {0} else {0}; g := type{(:int)<succeeds> => :int}[f]; g[0] }; k[((n: any) => n)]",
      0,
    ],
    // A widened function written to the heap may capture any cell.
    [
      "var saved := 0; k := (f: type{(:int)<succeeds> => :int})<succeeds> => exists x { set saved = one{((n: any)<decides> => {x=0; 0}) | int | tuple | alloc | read | write | ((n: any) => n)}; f[0]; x=1 }; k[((n: any)<iterates> => saved[n])]",
      4,
    ],
    // Parts past the walk's depth are values to come too.
    [
      "k := (f: type{(:int)<succeeds> => :tuple})<succeeds> => if (exists a { (((((((a,),),),),),),)=f[0] }) then { a=0 } else { 0 }; 0",
      1,
    ],
    // An assumed result binds a fresh unknown either way round.
    [
      "k := (f: type{(:int)<succeeds> => :int})<succeeds> => exists x { f[0] = x; x }; k[((n: any) => n)]",
      0,
    ],
    // A check carried into an outer search's unknown may still fail there.
    [
      "f := (u: any)<fails> => exists x { if (exists z { int[z]; z=x }) then {0} else {0}; x=(); 0 }; f[0]",
      1,
    ],
    [
      "k := (f: type{(:int)<succeeds> => :int})<decides> => exists x { int[x]; if (f[0]=x) then {0} else {0|0}; x=1; 0 }; k[((n: any)=>0)]",
      2,
    ],
    // An item of a skolem tuple is a skolem too.
    [
      "k := (p: tuple)<decides> => { g := type{(:int)<decides> => :int}[p[0]]; g[0] }; k[(((n: any) => n),)]",
      0,
    ],
    // A choice between a skolem and another value is not trusted.
    [
      "k := (p: tuple)<decides> => { t := all{((((n: any) => n | 0,),),)}; g := type{(:int)<decides> => :int}[one{p[0] | t[0][0][0][0]}]; g[1] }; 0",
      1,
    ],
    // Collecting a skolem keeps it one.
    [
      "k := (f: any)<decides> => { g := type{(:int)<decides> => :int}[all{f}[0]]; g[0] }; k[((n: any) => n)]",
      0,
    ],
    // A capture on a path that ended is still released.
    [
      "var saved := ((n: any)=>0); k := (f: type{(:int)<succeeds> => :int})<succeeds> => exists x { all{y:=x; set saved = ((n: any)<decides> => y=0)}; f[0]; x=1 }; k[((n: any)<iterates> => saved[0])]",
      4,
    ],
    // Trust is part of a recursive call's key.
    [
      "k := (f: any)<decides> => { bad := all{((((n: any) => n | 0,),),)}[0][0][0][0]; go := (g: any, n: any) => if (n=0) then { h := type{(:int)<decides> => :int}[g]; h[0] } else { go[bad,n-1] }; go[f,1] }; 0",
      1,
    ],
    // Skolems on every path, or in a tuple, stay trusted.
    [
      "k := (f: any,g: any)<decides> => { h:=type{(:int)<decides> => :int}[one{f|g}]; h[0] }; k[((n: any)=>n),((n: any)=>n)]",
      0,
    ],
    [
      "k := (f: any)<decides> => { h:=type{(:int)<decides> => :int}[all{(f,)}[0][0]]; h[0] }; k[((n: any)=>n)]",
      0,
    ],
    [
      "k := (f: any)<decides> => { h:=type{(:int)<decides> => :int}[all{(f,0)}[0][0]]; h[0] }; k[((n: any)=>n)]",
      0,
    ],
    // The machine goes on past a stuck statement, so a later check still errors.
    ["0[0]; check<succeeds>{fail}", 1],
    ["var x := 0[0]; check<succeeds>{fail}", 1],
    // Failure inside a block still stops what follows it.
    ["f := (u: any)<fails> => { exists x { fail }; check<succeeds>{fail} }; f[0]", 0],
    ["f := (u: any)<fails> => { (fail | fail); check<succeeds>{fail} }; f[0]", 0],
    ["f := (u: any)<fails> => { check<decides>{fail}; check<succeeds>{fail} }; f[0]", 0],
    // A value from stuck work is no mismatch: the machine goes on to the check.
    ["x := 0[0]; x = 1; check<succeeds>{fail}", 1],
    ["f := (x: any)<fails> => check<succeeds>{fail}; f[0[0]]", 1],
    // A sum still to come is not a value that mismatches.
    ["exists y { x := y + 1; x = (); check<succeeds>{fail} }", 1],
    // A stuck condition runs neither body.
    ["if (0[0]) then {0} else {fail}; check<succeeds>{fail}", 1],
    // Failures in for, set and type checks stop what follows.
    // A for's condition may suspend, so its body's failure is not passed on.
    ["for (1) { fail }; check<succeeds>{fail}", 1],
    ["var r := 0; set r = fail; check<succeeds>{fail}", 0],
    ["int[()]; check<succeeds>{fail}", 0],
    // A condition counted once may still be suspended.
    ["if (exists y { y+1 }) then {fail} else {fail}; check<succeeds>{fail}", 1],
    // A parameter mismatch is read before unifying narrows the argument.
    ["mk := () => (y: any)<succeeds> => fail; x: int; mk[x]", 0],
    // A range check's own unknowns are not trusted.
    [
      "var r:=0; t:=(x: any)=>exists g{set r=g;g}; k:=(f:type{(:int)<succeeds>=>:t})<decides>=>{g:=f[0]; r=((x: any)=>x|0); h:=type{(:int)<decides>=>:int}[g]; h[1]}; 0",
      1,
    ],
    // Verify proves an effect for ground arguments; a call with an unknown
    // in its argument is checked where it is made.
    ["f := (i: int)<decides> => (3,7)[i]; exists i { f[i] }", 1],
    // Composing contract calls: a contract's result is a ground value too.
    [
      "twice := (f: type{(:int)<succeeds> => :int}, x: int)<succeeds> => f[f[x]]; twice[((n: int) => n + 1), 3]",
      0,
    ],
    [
      "compose := (f: type{(:int)<succeeds> => :int}, g: type{(:int)<succeeds> => :int}) => (x: int)<succeeds> => f[g[x]]; h := compose[((n: int) => n + 1), ((n: int) => n * 2)]; h[3]",
      0,
    ],
    // A var near a callback, as a fold's accumulator.
    [
      "fold := (f: type{(:int, :int)<succeeds> => :int}, xs: tuple)<succeeds> => { var acc := 0; for (i: int; x := int[xs[i]]) { set acc = f[acc, x] }; acc }; fold[((a: int, b: int) => a + b), (1,2,3)]",
      0,
    ],
    [
      "k := (f: type{(:int)<succeeds> => :int})<succeeds> => { var total := 0; for (i := 1 | 2 | 3) { set total = total + f[i] }; total }; k[((n: any) => n)]",
      0,
    ],
    // A tuple argument from outside is ground.
    [
      "ap := (f: type{(:tuple)<succeeds> => :int}, x: tuple)<succeeds> => f[x]; ap[((n: any) => 1), (1,2)]",
      0,
    ],
    // The verdict does not depend on how often a function is called.
    [
      "inc := (n: int) => n + 1; twice := (n: int) => { step := (x: int)<succeeds> => inc[x]; step[step[n]] }; twice[1] + twice[2] + twice[3] + twice[4] + twice[5] + twice[6] + twice[7] + twice[8] + twice[9]",
      0,
    ],
    // A truncated unification left no cell surely free. Since a tuple is
    // matched by MTup, each level a new part, the analysis no longer sees
    // that a is bound to 5, and misses this function's failure: a miss of
    // the standalone analysis (verify's machine mode still reports it).
    [
      "f := (u: any)<succeeds> => if (exists a { (((((((a,),),),),),),) = (((((((5,),),),),),),) }) then { a = 0; 1 } else { 1 }; f[0]",
      0,
    ],
    // A call the analysis cannot follow may call any function, uncalled ones too.
    [
      "f := one{((a: any)<fails> => check<succeeds>{fail}) | int | tuple | alloc | read | write | ((a: any) => a)}; f[0]",
      1,
    ],
    // Verify assumes a callback keeps its contract and touches no state, as
    // the authors' rewriter has none; the calls above that break that are
    // checked where they are made. A cached call reads the heap as it is now.
    [
      "f := (x: any)<succeeds> => { var r := 0; get := (u: any)<decides> => int[r]; get[0]; set r = (); get[0] }; f[0]",
      1,
    ],
    // A cached call made in an undone round is analyzed again.
    [
      "mk := (u: any)<fails> => check<decides>{1 | 2}; go := (n: int)<decides> => if (n = 0) then { 0 } else { mk[0]; go[n - 1] }; go[2]",
      1,
    ],
    // A function defined after a call is bound when its block ends.
    [
      "id := (x: any) => x; main := (n: int)<succeeds> => helper[n]; z := id[0]; helper := (n: int)<succeeds> => n + 1; main[2]",
      0,
    ],
    [
      "main := (n: int)<succeeds> => helper[n]; z := (1 | 2); helper := (n: int)<succeeds> => n + 1; main[2]",
      0,
    ],
    // A call made while a capture is still unknown is checked at the call.
    ["exists x { f := (u: any)<decides> => (3,7)[x]; r := f[0]; ((x = 0) | (x = 1)); r }", 1],
    // A closure waits for every name it captures, inner and outer blocks alike.
    [
      "x := (if (1 = 1) then { a := (n: int)<succeeds> => b[n] + c[n]; b := (n: int)<succeeds> => n + 1; a } else { 0 }); c := (n: int)<succeeds> => n; x[1]",
      0,
    ],
    // Mutual recursion and forward chains wait for every name they reach.
    [
      "even := (n: int)<decides> => if (n = 0) then { 0 } else { odd[n - 1] }; odd := (n: int)<decides> => { n > 0; even[n - 1] }; even[4]",
      0,
    ],
    [
      "a := (n: int)<succeeds> => if (n > 0) then { b[n - 1] } else { 0 }; b := (n: int)<succeeds> => a[n]; a[3]",
      0,
    ],
    [
      "a := (n: int)<succeeds> => c[n]; b := (n: int)<succeeds> => a[n]; c := (n: int)<succeeds> => n + 1; b[3]",
      0,
    ],
    // A temporary linked to a captured name ending does not settle it.
    [
      "exists n { get := (u: any) => n; h := (u: any)<succeeds> => get[0] + 1; r := h[0]; n = 2; r }",
      0,
    ],
    [
      "outer := (n: int) => { get := (u: any)<succeeds> => n; h := (u: any)<succeeds> => get[0] + 1; h[0] }; exists y { r := outer[y]; y = 2; r }",
      0,
    ],
    // A condition's names end with its body.
    [
      "id := (x: any) => x; if (exists z { 1 = 1 }) then { a := (u: any)<succeeds> => b[0] + z; q := id[0]; b := (u: any)<succeeds> => 1; z = 3; a[0] } else { 0 }",
      0,
    ],
    // Two assumed results may differ.
    [
      "k := (f: type{(:int)<succeeds> => :int})<succeeds> => { f[0] = f[1] }; k[((n: any) => n)]",
      2,
    ],
    // A var the verify allocates is its own until a reference to it
    // escapes, so a callback cannot write it; an older reference of the
    // same site can be written.
    [
      "k := (f: type{(:int)<succeeds> => :int})<succeeds> => { var r := 0; f[0]; r + 1 }; k[((n: any) => n)]",
      0,
    ],
    [
      "mk := () => alloc[0]; old := mk[]; k := (f: type{(:int)<succeeds> => :int})<succeeds> => { mk[]; f[0]; int[read[old]] }; k[((n: any) => { write[old, ()]; 0 })]",
      2,
    ],
    // A callback may reach what the heap holds, closures and cells included.
    [
      "var saved := ((n: any) => 0); k := (f: type{(:int)<succeeds> => :int})<succeeds> => { r := alloc[0]; set saved = ((n: any) => { write[r, ()]; 0 }); f[0]; int[read[r]] }; k[((n: any)<iterates> => { saved[0]; 0 })]",
      5,
    ],
    [
      "var saved := 0; k := (f: type{(:int)<succeeds> => :int})<succeeds> => exists x { set saved = x; f[0]; x = 1 }; k[((n: any)<decides> => { saved = 0; 0 })]",
      2,
    ],
    // Each branch that makes a closure binds its captures differently.
    [
      "exists x { mk := (u: any) => (v: any)<succeeds> => int[x]; (x=0; mk[0][0]) | (x=(); mk[0][0]) }",
      1,
    ],
    [
      "exists x { mk := (u: any) => (v: any)<succeeds> => int[x]; (x=(); mk[0][0]) | (x=0; mk[0][0]) }",
      1,
    ],
    // As in the authors' verify, a closure made inside a verify is not
    // verified there, only where a run makes it.
    ["f := (x: any)<succeeds> => { var r := 0; g := (y: any)<succeeds> => r + 1; g[0] }; 0", 0],
    ["f := (x: any)<succeeds> => { var r := 0; g := (y: any)<fails> => r + 1; g[0] }; 0", 0],
    // Nor is one made only inside an uncalled function.
    ["outer := (x: any)<succeeds> => (y: any)<succeeds> => fail; 0", 0],
    // A contract's result keeps the trust its function had.
    [
      "k := (f: type{(:int)<succeeds> => (:int)<succeeds> => :int})<succeeds> => f[1][2]; k[((a: int) => (b: int) => a + b)]",
      0,
    ],
  ])("keeps the verdict on %s", (source, count) => {
    expect(diagnosed(source)).toHaveLength(count);
  });

  it("takes a declared effect as a call's summary only once verify proved it", () => {
    // bad's <succeeds> is wrong, so f's call to it is analyzed, and may fail.
    expect(
      diagnosed(
        "bad := (a: int)<succeeds> => { a > 2; a }; f := (x: int)<succeeds> => { bad[x]; 0 }; 0",
      ),
    ).toEqual([
      "(a: int)<succeeds> => { a > 2; a }: declared <succeeds>, but this function may fail @ a > 2",
      "(x: int)<succeeds> => { bad[x]; 0 }: declared <succeeds>, but this function may fail @ bad[x]",
    ]);
    // A proved one is a summary: the domain under the caller's facts, then its effect.
    expect(
      diagnosed(
        "nat := ((n: int)<decides> => { n >= 0; n }); half := (n: nat)<succeeds> => n; f := (x: int)<succeeds> => if (x >= 0) then { half(x) } else { 0 }; 0",
      ),
    ).toEqual([]);
  });

  it.each([
    // A declared type outside what verify proves is checked as a call is.
    [
      "t := (i: int)<decides> => (3, 7)[i]; g := (x: t) => x; exists i { g[i] }",
      ["declared <decides>, but this call may give several results with this argument"],
    ],
    [
      // `:t = i` is the ascription `i |> t`: its check may get stuck as well.
      "t := (i: int)<decides> => (3, 7)[i]; exists i { :t = i }",
      [
        "declared <decides>, but this call may give several results with this argument",
        "may get stuck: its body gives 0 to 2 results",
      ],
    ],
    // The reason is read before the body binds the unknown argument.
    [
      "f := (i: int)<decides> => (3, 7)[i]; exists i { f[i] }",
      ["declared <decides>, but this call may give several results with this argument"],
    ],
    // A recursive declared function is proved once its definition binds it,
    // so its uses later in the block take it as their summary.
    [
      "nat := ((n: int)<decides> => { n >= 0; n }); dec := (n: nat)<succeeds> => if (n = 0) then { 0 } else { dec(n - 1) }; dec(2)",
      [],
    ],
    [
      "nat := ((n: int)<decides> => { n >= 0; n }); dec := (n: nat)<succeeds> => if (n = 0) then { 0 } else { dec(n - 1) }; f := (x: nat)<succeeds> => dec(x); 0",
      [],
    ],
    // Only before any fork: c is verified where a is known on every path.
    [
      "exists a { c := (n: int)<succeeds> => { a > 5; n }; x := (0 | 1); if (x = 0) then { a = 7; r := all{ c[0] }; r = (0,); 1 } else { a = 1; r := all{ c[0] }; r = (0,); 1 } }",
      ["declared <succeeds>, but this function may fail"],
    ],
  ])("reports %s as %j", (source, expected) => {
    expect(infer(parse(source)).diagnostics.map((diagnostic) => diagnostic.message)).toEqual(
      expected,
    );
  });

  it("verifies a recursive function once per closure, not per call", () => {
    expect(
      diagnosed(
        "range := (lo: any, hi: any)<decides> => (lo <= hi; next := lo + 1; lo | range[next, hi]); range[1, 3]",
      ),
    ).toEqual([
      "(lo: any, hi: any)<decides> => (lo <= hi; next := lo + 1; lo | range[next, hi]): declared <decides>, but this function may give several results @ lo | range[next, hi]",
    ]);
  });

  it("keeps verify's unknown argument out of what calls show", () => {
    const source = "double := (n: int)<succeeds> => n + n; double[5]";
    const parsed = parse(source);
    const inference = infer(parsed);
    const lambda = nodes(parsed, source).find((entry) => entry.node.kind === "lambda");
    if (lambda === undefined) throw new Error("No lambda");
    const signature = inference.signature(lambda.node);
    expect(signature === undefined ? "" : inference.shapeText(signature.domain)).toBe("int");
  });

  it("stays fast on many functions and long call chains, without false diagnostics", () => {
    const functions = Array.from({ length: 100 }, (_, i) => `(y${i}: any)<succeeds> => f[x]`);
    const wide = `f := (x: any)<succeeds> => (${functions.join(", ")}); 0`;
    const chain = ["f0 := (n: int)<succeeds> => n + 1;"];
    for (let i = 1; i <= 12; i++) {
      chain.push(`f${i} := (n: int)<succeeds> => f${i - 1}[n] + f${i - 1}[n];`);
    }
    chain.push("f12[1]");
    for (const source of [wide, chain.join("\n")]) {
      const started = performance.now();
      const inference = infer(parse(source));
      // About 1 s alone since every body is matched against its result (the
      // wide one is MTup on 100 items); the margin is for a loaded test run.
      expect(performance.now() - started).toBeLessThan(3000);
      expect(inference.diagnostics).toEqual([]);
    }
  });

  // Heap effects: the call's own state does not count, outside state does.
  it.each([
    "count := (n: int)<succeeds><computes> => { var t := 0; set t = t + n; t }; count(3)",
    "local := (n: int)<computes> => { r := alloc(n); write(r, n + 1); read(r) }; local(1)",
    // A helper's own state is the caller's own too.
    "loc := (z: int) => { var t := z; set t = t + 1; t }; f := (x: int)<computes> => loc(x); f(1)",
    "g := alloc(0); get := (x: int)<reads> => read(g) + x; get(1)",
    "mk := (x: int)<allocates> => alloc(x); mk(1)",
    "counter := (x: int)<allocates> => { var c := x; () => { set c = c + 1; c } }; counter(1)",
    "ap := (f: type{(:int)<succeeds><computes> => :int})<succeeds><computes> => f(1); ap((x: any) => x)",
    "w := (r: any)<writes> => write(r, 1); w(alloc(0))",
    "f := (x: any)<transacts> => { r := alloc(x); write(r, read(r)) }; f(1)",
    // A value read through a reference from outside holds none of the call's
    // references, though the analysis knows only its shape.
    "f := (r: any)<reads> => { var c := 0; set c = 1; read[r] }; f[alloc[4]]",
    "f := (src: any, dst: any)<decides><reads><writes> => { var n := 0; set n = n + 1; write[dst, read[src]]; n }; f[alloc[1], alloc[0]]",
    "f := (r: any)<decides><reads> => { var t := read[r]; set t = t + 1; t }; f[alloc[1]]",
    // A value bound on both paths, written outside.
    "var g := 0; f := (x: int)<writes> => { var t := 0; set t = 1; exists v { if (x > 0) then { v = 1 } else { v = 2 }; set g = v }; 0 }; f[1]; g",
    // An argument with an unknown, which the call leaves alone.
    "f := (x: any)<computes> => { r := alloc[7]; 0 }; exists u { f[u]; 0 }",
  ])("accepts the heap effects of %s", (source) => {
    expect(diagnosed(source)).toEqual([]);
  });

  it.each([
    [
      "g := alloc(0); bump := (x: int)<reads> => write(g, read(g) + x); bump(1)",
      "(x: int)<reads> => write(g, read(g) + x): declared <reads>, but this function may write state outside it @ write(g, read(g) + x)",
    ],
    [
      "g := alloc(0); get := (x: int)<computes> => read(g) + x; get(1)",
      "(x: int)<computes> => read(g) + x: declared <computes>, but this function may read state from outside it @ read(g)",
    ],
    [
      "var gv := 0; get := (x: int)<computes> => gv + x; get(1)",
      "(x: int)<computes> => gv + x: declared <computes>, but this function may read state from outside it @ gv",
    ],
    // A reference in the result, or a var a returned closure captures, outlives the call.
    [
      "mk := (x: int)<computes> => alloc(x); mk(1)",
      "(x: int)<computes> => alloc(x): declared <computes>, but this function may allocate state that outlives the call @ alloc(x)",
    ],
    [
      "counter := (x: int)<computes> => { var c := x; () => c }; counter(1)",
      "(x: int)<computes> => { var c := x; () => c }: declared <computes>, but this function may allocate state that outlives the call @ { var c := x; () => c }",
    ],
    // A reference from outside is outside state.
    [
      "w := (r: any)<computes> => write(r, 1); w(alloc(0))",
      "(r: any)<computes> => write(r, 1): declared <computes>, but this function may write state outside it @ write(r, 1)",
    ],
    // mk's site holds the call's own reference and q's older one: what is
    // read from outside state is outside.
    [
      "mk := (z: any) => alloc(z); q := alloc(mk(9)); f := (x: int)<reads><allocates> => { a := mk(x); b := read(q); write(b, 1); a }; f(1)",
      "(x: int)<reads><allocates> => { a := mk(x); b := read(q); write(b, 1); a }: declared <reads><allocates>, but this function may write state outside it @ write(b, 1)",
    ],
    // So is one the function captures.
    [
      "mk := (z: any) => alloc(z); old := mk(9); f := (x: int)<allocates> => { a := mk(x); write(old, 1); a }; f(1)",
      "(x: int)<allocates> => { a := mk(x); write(old, 1); a }: declared <allocates>, but this function may write state outside it @ write(old, 1)",
    ],
    // Stored outside, even deeper than the walk follows, a reference outlives the call.
    [
      "p := alloc(0); f := (x: int)<writes> => { r := alloc(x); write(p, (r,)) }; f(1)",
      "(x: int)<writes> => { r := alloc(x); write(p, (r,)) }: declared <writes>, but this function may allocate state that outlives the call @ alloc(x)",
    ],
    [
      "p := alloc(0); f := (x: int)<writes> => { r := alloc(x); write(p, ((((((((r,),),),),),),),)) }; f(1)",
      "(x: int)<writes> => { r := alloc(x); write(p, ((((((((r,),),),),),),),)) }: declared <writes>, but this function may allocate state that outlives the call @ alloc(x)",
    ],
    // A call whose argument holds an unknown may bind it to a reference it
    // makes: verify's argument is ground, so the call is checked itself.
    [
      "f := (x: any)<decides><computes> => { r := alloc[7]; x = r; 0 }; exists u { f[u]; read[u] }",
      "f[u]: declared <computes>, but this call may allocate state that outlives the call with this argument",
    ],
    // A result bound on one path only may hold a new reference.
    [
      "f := (x: any)<computes> => { exists u { if (x = 0) then { u = alloc[1] } else { 0 }; u } }; r := f[0]; read[r]",
      "(x: any)<computes> => { exists u { if (x = 0) then { u = alloc[1] } else { 0 }; u } }: declared <computes>, but this function may allocate state that outlives the call @ alloc[1]",
    ],
    // An unknown written outside and bound later.
    [
      "g := alloc[0]; f := (x: any)<writes> => { exists u { write[g, u]; if (x = 0) then { u = alloc[1] } else { u = alloc[2] }; 0 } }; f[0]; read[read[g]]",
      "(x: any)<writes> => { exists u { write[g, u]; if (x = 0) then { u = alloc[1] } else { u = alloc[2] }; 0 } }: declared <writes>, but this function may allocate state that outlives the call @ alloc[1] @ alloc[2]",
    ],
    // Checked inside another call's check too, whose effects may allow it.
    [
      "g := (x: any)<decides><computes> => { r := alloc[7]; x = r; 0 }; h := (y: any)<decides><allocates> => { g[y]; 0 }; exists u { h[u]; read[u] }",
      "g[y]: declared <computes>, but this call may allocate state that outlives the call with this argument",
    ],
    // Its operations are the outer call's too: here h passes on g's reference.
    [
      "g := (x: any)<decides><allocates> => { r := alloc[7]; x = r; 0 }; h := (y: any)<decides><computes> => { g[y]; 0 }; exists u { h[u]; read[u] }",
      "h[u]: declared <computes>, but this call may allocate state that outlives the call with this argument",
    ],
    // A var's content is followed even after a write through an unknown reference.
    [
      "f := (x: int)<reads> => { var t := 0; r := alloc(1); set t = r; t }; f(1)",
      "(x: int)<reads> => { var t := 0; r := alloc(1); set t = r; t }: declared <reads>, but this function may allocate state that outlives the call @ alloc(1)",
    ],
    // A known function that breaks a contract's heap effect.
    [
      "g := alloc(0); ap := (f: type{(:int)<succeeds><computes> => :int})<succeeds> => f(1); ap((x: any) => { write(g, x); x })",
      "(:int)<succeeds><computes> => :int: declared <computes>, but a function of this type may write state outside it @ write(g, x)",
    ],
  ])("reports the heap effects of %s", (source, expected) => {
    expect(diagnosed(source)).toEqual([expected]);
  });

  // The call's own location holds what the call put there: read back, it
  // names those references even when the analysis knows its content only as any.
  it.each([
    [
      "f := (x: any)<computes> => { r := alloc[1]; var t := x; set t = r; t }; v := f[5]; read[v]",
      "declared <computes>, but this function may allocate state that outlives the call @ alloc[1] @ var t := x; set t = r; t",
    ],
    [
      "p := alloc[0]; f := (x: any)<writes> => { r := alloc[1]; var t := x; set t = r; write[p, t]; 0 }; f[5]; read[read[p]]",
      "declared <writes>, but this function may allocate state that outlives the call @ alloc[1]",
    ],
    [
      "f := (x: any)<computes> => { r := alloc[1]; b := alloc[r]; write[b, x]; write[b, r]; read[b] }; f[5]",
      "declared <computes>, but this function may allocate state that outlives the call @ alloc[1] @ alloc[r]",
    ],
    // Written there while unknown, bound after.
    [
      "f := (x: any)<computes> => { var t := 0; exists u { set t = u; if (x = 0) then { u = alloc[1] } else { u = alloc[2] } }; t }; v := f[0]; read[v]",
      "declared <computes>, but this function may allocate state that outlives the call @ { var t := 0; exists u { set t = u; if (x = 0) then { u = alloc[1] } else { u = alloc[2] } }; t } @ alloc[1] @ alloc[2]",
    ],
    // Its initial value too.
    [
      "f := (x: any, k: int)<computes> => { r := alloc[1]; b := alloc[r]; if (k = 0) then { write[b, x] } else { 0 }; read[b] }; f[5, 1]",
      "declared <computes>, but this function may allocate state that outlives the call @ alloc[1] @ alloc[r]",
    ],
    [
      "g := alloc[0]; f := (q: any, x: int)<reads> => { r := alloc[1]; var t := r; if (x = 0) then { set t = read[q] } else { 0 }; t }; f[g, 5]",
      "declared <reads>, but this function may allocate state that outlives the call @ alloc[1]",
    ],
  ])(
    "reports the heap effects of a reference held by the call's own location in %s",
    (source, expected) => {
      expect(
        diagnosed(source).map((found) => found.slice(found.indexOf(": declared") + 2)),
      ).toEqual([expected]);
    },
  );

  // Declared ranges: a call that returns satisfies its callee's range, so
  // the caller may assume it, a range that mentions the parameter included.
  it.each([
    "nat := ((n: int)<decides> => { n >= 0; n }); half := (n: nat)<decides>: nat => { n > 3; n - 4 }; f := (x: int)<decides> => { y := half[x]; y >= 0; y }; f[5]",
  ])("accepts what a declared range gives in %s", (source) => {
    expect(diagnosed(source)).toEqual([]);
  });

  // Known precision loss: the analysis learns a range's facts only from a
  // range function with no count, which every function term now has
  // (<succeeds> where none is written; a type is <decides>). A call to a
  // declared range function is taken by its count, without what its body
  // checks, so these callers are flagged. Verdicts come from verify, not
  // from this analysis.
  it.fails.each([
    "nat := ((n: int)<decides> => { n >= 0; n }); down := (n: nat)<succeeds>: nat => if (n = 0) then { 0 } else { down(n - 1) }; f := (x: nat)<succeeds> => { y := down(x); y >= 0; y }; f(2)",
    "g := (n: int)<succeeds>: ((r: int)<decides> => { r > n; r }) => n + 1; f := (x: int)<succeeds> => { g(x) > x; 0 }; f(1)",
  ])("loses what a declared range function gives in %s", (source) => {
    expect(diagnosed(source)).toEqual([]);
  });

  it("reports a body result its declared range may reject: the range's check may get stuck", () => {
    // Essential Verse's `e |> t` in a range is check<succeeds>{t[q]}: a
    // result outside the range breaks it rather than failing the call.
    expect(
      diagnosed(
        "nat := ((k: int)<decides> => { k >= 0; k }); bad := (n: int)<succeeds>: nat => n - 5; bad(9)",
      ),
    ).toEqual([": nat: may get stuck: its body gives 0 to 1 results"]);
  });

  it.each([
    // A range that changes the value: its checks hold of what it checked,
    // not of what it gives.
    [
      "t := ((k: int)<decides> => { k > 0; k - 10 }); f := (n: int)<succeeds>: t => 5; g := (x: int)<succeeds> => { y := f(x); y > 0; y }; g(1)",
      "declared <succeeds>, but this function may fail @ y > 0",
    ],
    // A range that changes the shape or drops what it checked tells the
    // caller nothing: the result is its output, not what it checked.
    [
      "g := (n: int): ((r: any) => (r, r)) => n; f := (x: int)<fails> => { y := g[x]; y = (x, x); 0 }; 0",
      "declared <fails>, but this function may succeed",
    ],
    [
      "T := ((r: tuple)<decides> => { r[1] = 0; r[0] }); g := (x: any, y: any): T => ((x, y), 0); f := (z: int)<fails> => exists v { g[1, v]; v = 7; 5 }; 0",
      // The range's check gives one result or errors, so g's call never fails.
      "declared <fails>, but this function succeeds",
    ],
    // Without a range, nothing about the result crosses the call.
    [
      "f := (n: int)<succeeds> => { y := ((m: int) => m - 5)(n); y >= 0; y }; f(9)",
      "declared <succeeds>, but this function may fail @ y >= 0",
    ],
  ])("reports what a declared range does not give in %s", (source, expected) => {
    const found = diagnosed(source).map((text) => text.slice(text.indexOf(": declared") + 2));
    expect(found.filter((text) => text.startsWith("declared"))).toEqual([expected]);
  });

  it.each([
    "var c := 0; g := (a: int, b: int): ((r: tuple)<decides> => { r[1] >= 0; r }) => (a, b); k := (n: int)<succeeds> => { set c = n; c + 1 }; h := (x: int)<computes> => { t := g[x, 1]; 0 }; h(1) + k(2)",
    "var c := 0; g := (a: int, b: int): ((r: tuple)<decides> => { one{ r[0] | 1 }; r }) => (a, b); k := (n: int)<succeeds> => { set c = n; c + 1 }; h := (x: int)<computes> => { t := g[x, 1]; 0 }; h(1) + k(2)",
    // After a call the analysis lost, a declared function the range makes is not verified on the try.
    "var slot := 0; set slot = (((((((n: any) => n),),),),),); t := slot; t[0][0][0][0][0][5]; g := (a: int): ((r: any)<decides> => { k := (m: int)<succeeds> => { int[r]; m }; k[0]; r }) => a; g[3]",
  ])("tries a declared range without heap effects or other traces in %s", (source) => {
    // Whether a range gives back what it checked is tried on an unknown
    // input, which it may index or call: that try leaves nothing behind.
    // (g[x, 1] itself may fail: an index into a pair decides only.)
    const found = diagnosed(source);
    expect(found.filter((text) => text.includes("state") || text.startsWith("(n: int)"))).toEqual(
      [],
    );
  });

  it("takes a function type without a heap effect to touch any state, as Verse does", () => {
    const source = "ap := (f: type{(:int)<succeeds> => :int})<succeeds><computes> => f(1); 0";
    expect(diagnosed(source).map((found) => found.slice(found.indexOf(": declared") + 2))).toEqual([
      "declared <computes>, but this function may read state from outside it @ (:int)<succeeds> => :int",
      "declared <computes>, but this function may write state outside it @ (:int)<succeeds> => :int",
      "declared <computes>, but this function may allocate state that outlives the call @ (:int)<succeeds> => :int",
    ]);
  });

  it("checks every catalog example without errors", () => {
    for (const example of catalog) {
      expect(() => infer(parse(example.source)).diagnostics).not.toThrow();
    }
  });
});
