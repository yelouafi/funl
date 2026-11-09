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
    ["f := x => x; f", "function · succeeds · f: function"],
    ["var r := (1, 2); r", "(int, int) · succeeds · r: (int, int)"],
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
    expect(program("id := x => x; (id[3], id[(1, 2)])")).toBe(
      "(int, (int, int)) · succeeds · id: function",
    );
  });

  it("follows aliases between unknowns", () => {
    expect(program("exists x, y { x = y; y = 7; x }")).toBe("int · succeeds · x: int");
  });

  it("shows a function no call reaches with an unknown argument", () => {
    const source = "f := x => (x, x + 1); 0";
    expect(at(source, "lambda", "x => (x, x + 1)")).toBe("function · succeeds");
    expect(at(source, "tuple", "(x, x + 1)")).toBe("(int, int) · succeeds");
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
    ["positive := n => { n > 0; n }; positive[5]", "(int)<decides> => int"],
    [
      "fact := n => if (n = 0) then { 1 } else { n * fact(n - 1) }; fact(5)",
      "(int)<succeeds> => int",
    ],
    ["nat := n => n | nat[n + 1]; nat[0]", "(int)<1..∞> => int"],
    // A tuple domain is the parameter list; a function in it is a signature too.
    [
      "twice := (f: type{(:int) => :int}, x: int) => f[f[x]]; twice[(n => n + 1), 3]",
      "(((int)<succeeds> => int), int)<succeeds> => int",
    ],
    // A function no call reaches takes any argument; its parameter still binds surely.
    ["pair := x => (x, x); 0", "(any)<succeeds> => (any, any)"],
    ["f := (x => x) | (x => (x,)); f[1]", "((int)<succeeds> => int) | ((int)<succeeds> => (int,))"],
    // A built-in function is a signature too, never confused with an integer.
    ["wrap := f => f[3]; wrap[int]; wrap", "((any)<decides> => int)<succeeds> => int"],
    ["x := 1 | int; x", "int | ((any)<decides> => int)"],
    // A function inside a tuple or array is grouped.
    ["xs := all{f := x => x; 1 > 0; f}; xs", "[]((any)<succeeds> => any)"],
  ])("%s gives %s", (source, expected) => {
    expect(bound(source)).toBe(expected);
  });

  it("writes a shared signature out a bounded number of times", () => {
    const many = Array.from({ length: 100 }, () => "id").join(", ");
    const text = bound(`id := x => x; id[(${many})]`);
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
    ["one{x := 1 | 2; x > 5}", "decides"],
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
    const factorial = "fact := n => if (n = 0) then { 1 } else { n * fact(n - 1) }; fact(5)";
    expect(program(factorial)).toBe("int · succeeds · fact: function");
    // Earlier rounds, which saw the recursive call give no result yet, do not show.
    expect(at(factorial, "check", "fact(n - 1)")).toBe("int · succeeds");
    expect(program("nat := n => n | nat[n + 1]; nat[0]")).toBe("int · 1..∞ · nat: function");
    expect(program("loop := x => loop[x]; loop[1]")).toBe("none · no result · loop: function");
  });

  it("notes a check whose body's count may be wrong", () => {
    expect(at("f := x => x > 0; f(1)", "check", "f(1)")).toBe(
      "int · succeeds · may error: its body gives 0 to 1 results",
    );
    expect(program("check<succeeds>{1 | 2}")).toBe(
      "none · fails · errors: its body gives 2 results",
    );
    expect(program("check<decides>{1 | fail}")).toBe("int · succeeds");
  });

  it("notes an equation whose sides cannot meet", () => {
    expect(at("x := 1; x = (1, 2)", "equal", "x = (1, 2)")).toBe(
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
  // aliases survive tuples, results and parameters, the occurs check fails,
  // references join every write, and callees and paths stay isolated.
  it.each([
    "mk := x => y => x; f := mk[1] | mk[(2, 3)]; f[0]",
    "wrap := f => x => f[x]; id := x => x; g := wrap[id]; h := wrap[g]; h[1]",
    "r := alloc[0]; s := r; write[s, (1, 2)]; read[r]",
    "var r := 0; all{set r = (1, 2); 0}; r",
    "var r := 0; (set r = (r,); r) | (set r = (r,); r)",
    "var r := 0; for (x := 1 | 2) { set r = (r,); 0 }; r",
    "var r := 0; f := n => { set r = (r,); if (n = 0) then { 0 } else { f[n - 1] } }; f[2]; r",
    "f := int | tuple; exists x { f[x]; x = 0; x }",
    "exists i { (i = 0 | 1); (3, 7)[i] }",
    "id := x => x; exists i { j := id[i]; (3, 7)[j] }",
    "exists i, j { (j,) = (i,); (3, 7)[j] }",
    "f := (i,) => (3, 7)[i]; exists i { f[(i,)] }",
    "if (exists i { 1 }) then { (3, 7)[i] } else { 0 }",
    "exists x { x = (x,); 0 }",
    "for (1 > 2) { loop := x => loop[x]; loop[0] } | 1",
    // Values that may hide unknowns: joins, nested results, indexed items, reference contents.
    "exists x { y := all{int[x]}; x = (); y }",
    "exists i { for (1 | 2) { (3,7)[i] } }",
    "exists x,y { (x=y | x=y); x=(y,); 0 }",
    "exists i { j := i | i; (3,7)[j] }",
    "exists x { x = one{(x,)}; 0 }",
    "f := one{exists i { x => (3,7)[i] }}; f[0]",
    "exists i { j := (i,)[0]; (3,7)[j] }",
    "exists i { r := alloc[i]; j := read[r]; (3,7)[j] }",
    // Shared terms, later for iterations, and indices that may hide unknowns.
    "f := x => f[(x,x)]; 0",
    "for (exists i { 1 | 2 }) { (3,7)[i] }",
    "exists i { for (x := 1 | (2 > 1)) { i = x } }",
    "exists i { var j := i; (3,7)[j] }",
    "f := all{exists i { x => (3,7)[i] }}[0]; f[0]",
    // Effects of approximated and unknown calls, containment by alternative, unused closures.
    "exists i { f := n => if (n=0) then { (3,7)[i] } else { f[n-1]; i=0 }; f[1] }",
    "all{1 > 0; (all{1 > 0} | ((1,), (2,)))} | (((1,), 2),)",
    "r := alloc[0]; f := x => write[r,x]; f[0]; g := one{f | int | tuple | alloc | read | write | (x => x)}; g[(1,2)]; read[r]",
    "f := x => y => f[x]; 0",
    // Waiting arithmetic, transitive closure state, opacity in fixpoints, bounded work.
    "exists i { i = i + 0; (3,7)[i] }",
    "exists i { g := x => (3,7)[i]; bind := x => i=0; f := n => if (n=0) then { g[0] } else { bind[0]; f[n-1] }; f[1] }",
    "f := n => if (n=0) then { 0=0; 0 } else { i := f[n-1]; (3,7)[i]; :int }; j := f[2]; (3,7)[j]",
    "f := x => (f[(y => x[y])], f[(y => x[y])]); 0",
    // No result times a pending recursion is none; shapes built from shared parts stay small.
    "f := x => {fail; f[x]}; for (1 > 0) {f[0]}",
    "all{f := x => {fail; f[x]}; for (1 > 0) {f[0]}}",
    "u := z => { id := y => y; x0 := 0; x1 := all{x0 | x0}; x2 := all{x1 | x1}; x3 := all{x2 | x2}; x4 := all{x3 | x3}; x5 := all{x4 | x4}; x6 := all{x5 | x5}; x7 := all{x6 | x6}; x8 := all{x7 | x7}; x9 := all{x8 | x8}; x10 := all{x9 | x9}; x11 := all{x10 | x10}; x12 := all{x11 | x11}; x13 := all{x12 | x12}; x14 := all{x13 | x13}; x15 := all{x14 | x14}; x16 := all{x15 | x15}; x17 := all{x16 | x16}; x18 := all{x17 | x17}; x19 := all{x18 | x18}; x20 := all{x19 | x19}; x21 := all{x20 | x20}; x22 := all{x21 | x21}; x23 := all{x22 | x22}; x24 := all{x23 | x23}; id[x24] }; 0",
    // Closures nested in tuples bring their state to call keys; wide shared shapes stay small.
    "exists i { g := x => (3,7)[i]; bind := x => i=0; f := (n, ((g,b),)) => if (n=0) then { g[0] } else { b[0]; f[n-1, all{(g,b)}] }; f[1, all{(g,bind)}] }",
    // Waiting sums as pending cells, in bindings and in call keys; partial keys.
    "f := (n,i) => if(n=0) then {(3,7)[i]} else {j:=i+0; f[n-1,j]; i=5}; i:int; f[1,i]",
    "exists i { box := all{(x => (3,7)[i], x => i=0)}; w := x => box; f := (n,(((w,),),)) => exists g,b { ((g,b),)=w[0]; if(n=0) then {g[0]} else {b[0]; f[n-1,all{((w,),)}]} }; f[1,all{((w,),)}] }",
    "exists i { i = i + 0; (3,7)[i] }",
    "exists x, y { x = y + 3; x = 7; y = 5; x }",
    "exists x, y { x = y + 3; y = 5; x }",
    // A recursion hit releases what captured helpers can bind.
    "exists i { b := x => i=x; f := n => if (n=0) then {b[0]} else {f[n-1]; b[1]}; f[1] }",
    // Arithmetic on a value that may not be an integer; items rebuilt from unsure cells.
    "x := 1 | (); x+1; int[x]",
    "all{x := 1 | (); x+1; int[x]}",
    "exists i { t := (i,) | (0,); j := t[0]; (3,7)[j] }",
    // Wide shared terms, hidden aliases, call keys with captured state, callee containment.
    "f := x => f[(x,x,x,x,x,x,x,x)]; 0",
    "exists i,j { (i = (j,) | 0); j = i; 0 }",
    "exists i { f := n => if (n = 0) then { (3,7)[i] } else { i = 0; f[n-1] }; f[1] }",
    "f := x => (x,); g := x => x; xs := (f,) | all{1 > 0; g}; xs[0][3]",
  ])("%s", (source) => {
    const parsed = parse(source);
    const run = new Machine(parsed).run(5000);
    expect(run.status).toBe("complete");
    const info = infer(parsed).info(parsed);
    const answers = run.answers.length;
    if (info?.count == null) expect(answers).toBe(0);
    else {
      expect(info.count.min).toBeLessThanOrEqual(answers);
      expect(info.count.max).toBeGreaterThanOrEqual(answers);
    }
  });

  it("bounds its walks through terms that share their parts", () => {
    // Its call keys are cut short, so the recursion is left unknown rather than reused.
    expect(program("f := x => f[(x, x, x)]; f[0]")).toBe("any · 0..∞ · f: function");
    expect(program("f := x => f[(x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x)]; 0")).toBe(
      "int · succeeds · f: function",
    );
  });

  it("bounds how deep analysis nests, so the host stack holds", () => {
    const deep = `f := x => { ${"0; ".repeat(300)}f[(y => x[y])] }; 0`;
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
    const source = `u := z => { x0 := 0; y0 := 0; ${rows.join("; ")}; x5 }; 0`;
    expect(program(source)).toBe("int · succeeds · u: function");
  });

  it("gives a condition's declaration the count of its own body", () => {
    const source = "if (1 | 2; x := 3) then { x } else { 0 }";
    expect(at(source, "exists", "x := 3")).toBe("int · succeeds · x: int");
  });

  it("keeps identity where the shapes alone would lose it", () => {
    expect(program("id := x => x; exists i { j := id[i]; (3, 7)[j] }")).toBe(
      "int · 2..2 · id: function",
    );
    expect(program("exists x { x = (x,); 0 }")).toBe("int · fails · x: any");
    expect(program("mk := x => y => x; f := mk[1] | mk[(2, 3)]; f[0]")).toBe(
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
    const last = view.text.lastIndexOf("'u2");
    expect(last).toBeGreaterThan(view.text.indexOf("'u2"));
    expect(corePrinted(view, { start: last, end: last })?.core.start).toBe(last);
  });
});
