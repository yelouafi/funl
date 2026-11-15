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

function messages(source: string): readonly string[] {
  return run(source).events.map((event) => event.message);
}

describe("references", () => {
  it.each([
    ["r := alloc(1); x := read(r); y := x + 1; write(r, y); read(r)", ["2"]],
    // write returns (); a reference prints by its number.
    ["r := alloc(0); write(r, 5)", ["()"]],
    ["r := alloc(0); s := alloc(0); (r, s)", ["(ref1, ref2)"]],
    // A stored value may contain unknowns, read back through the store.
    ["r := alloc(0); exists v { write(r, v); v = 3; read(r) }", ["3"]],
    // Equal references unify; a reference matches nothing else.
    ["r := alloc(0); q := r; q = r; read(q)", ["0"]],
    ["r := alloc(0); s := alloc(0); r = s", []],
    ["r := alloc(0); r = 0", []],
    ["r := alloc(0); int[r] | tuple[r]", []],
    // VC Appendix F's example: the failing condition's write is undone.
    ["r := alloc(0); if (write(r, 1); fail) then { 1 } else { 2 }; read(r)", ["0"]],
    // A condition that holds keeps its writes, and then sees them.
    ["r := alloc(0); if (write(r, 1)) then { read(r) } else { 2 }", ["1"]],
    ["r := alloc(2); if (x := read(r); x > 1) then { x } else { 0 }", ["2"]],
    // one commits to its winner's heap; failed and pruned alternatives' writes vanish.
    ["r := alloc(0); one { (write(r, 1); fail) | write(r, 2) }; read(r)", ["2"]],
    ["r := alloc(0); one { write(r, 1); 1 | write(r, 2); 2 }; read(r)", ["1"]],
    ["r := alloc(0); one { one { write(r, 4) }; read(r) }; read(r)", ["4"]],
    // A reference created inside a search survives the commit.
    ["q := one { alloc(7) }; read(q)", ["7"]],
    ["r := alloc(0); one { q := alloc(5); write(r, q) }; s := read(r); read(s)", ["5"]],
    // A committed write may hold an outer unknown that arrives later.
    ["r := alloc(0); exists v { one { write(r, v) }; v = 3; read(r) }", ["3"]],
    // Alternatives take turns: each runs on the heap of the last success before it.
    ["r := alloc(0); x := (1 | 2); write(r, x); read(r)", ["1", "2"]],
    ["r := alloc(0); x := (1 | 2 | 3); n := read(r); m := n + 1; write(r, m); m", ["1", "2", "3"]],
    // A failed alternative's writes are dropped, however the choices nest.
    ["r := alloc(0); (write(r, 1); 10) | (write(r, 2); fail) | read(r)", ["10", "1"]],
    ["r := alloc(0); ((write(r, 1); 10) | (write(r, 2); fail)) | read(r)", ["10", "1"]],
    // A handed-on value keeps what it meant in the alternative that wrote it.
    ["r := alloc(()); x := (1 | 2); old := read(r); write(r, (x,)); old", ["()", "(1,)"]],
    // for bodies run in this branch, in order.
    [
      "r := alloc(0); for (x := (1 | 2 | 3)) { y := read(r); z := y + x; write(r, z) }; read(r)",
      ["6"],
    ],
    // all and for conditions may read.
    ["r := alloc(5); all { read(r) | 2 }", ["(5, 2)"]],
    // all threads its alternatives, then keeps the last success's heap.
    [
      "r := alloc(0); c := all { x := (1 | 2 | 3); n := read(r); m := n + x; write(r, m); m }; t := read(r); (c, t)",
      ["((1, 3, 6), 6)"],
    ],
    ["r := alloc(0); c := all { (write(r, 5); fail) | 1 }; t := read(r); (c, t)", ["((1,), 0)"]],
    ["c := all { q := alloc(1); q }; q := c[0]; read(q)", ["1"]],
    ["r := alloc(0); all { one { write(r, 1) } }; read(r)", ["1"]],
    ["r := alloc(2); for (x := (1 | 2 | 3); y := read(r); x > y) { x }", ["(3,)"]],
  ] satisfies [string, string[]][])("runs %s", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("explains each operation", () => {
    const trace = messages("r := alloc(1); write(r, 2); read(r)");
    expect(trace).toContain("Allocate ref1 holding 1.");
    expect(trace).toContain("Write 2 to ref1, replacing 1.");
    expect(trace).toContain("Read ref1: it holds 2.");
  });

  it("says when a search keeps or undoes writes", () => {
    expect(messages("r := alloc(0); if (write(r, 1); fail) then { 1 } else { 2 }")).toContain(
      "Condition fails; its writes are undone, so if runs else: 2.",
    );
    expect(messages("r := alloc(0); if (write(r, 1)) then { 1 } else { 2 }")).toContain(
      "Condition holds, keeping its writes, so if runs then: 1.",
    );
    expect(messages("r := alloc(0); one { write(r, 1) | 2 }")).toContain(
      "one commits to (), keeping its writes; prunes 2.",
    );
  });

  it("shows each branch's heap", () => {
    const result = run("r := alloc(0); x := (1 | 2); write(r, x); x = 2");
    // The first alternative fails, so the second starts again from 0.
    expect(result.snapshot.branches.map((branch) => branch.references)).toEqual([
      [{ name: "ref1", value: "1" }],
      [{ name: "ref1", value: "2" }],
    ]);
  });

  describe("alternatives in turn", () => {
    it("runs an alternative only once the earlier ones finish", () => {
      // The first alternative waits for y, which never comes. Head-first, as
      // Essential Verse's iter ALL, the second never starts, write included.
      const source = "exists y { r := alloc(0); all { (y = 1; 1) | write(r, 2) } }";
      expect(run(source).status).toBe("stuck");
      expect(messages(source).some((message) => message.startsWith("all · root.1"))).toBe(false);
    });

    it("runs a later alternative on the heap the earlier one left", () => {
      // The first alternative waits for y from outside the all; once it has
      // written, the second runs and reads what it wrote.
      const source =
        "exists y { r := alloc(0); c := all { (y = 1; write(r, 7); 1) | (z := 2 + 3; n := read(r); (z, n)) }; y = 1; t := read(r); (c, t) }";
      expect(answers(source)).toEqual(["((1, (5, 7)), 7)"]);
    });

    it("gets stuck, as VC does, when an earlier alternative never finishes", () => {
      const result = run("exists y { r := alloc(0); all { (y = 1; 1) | read(r) } }");
      expect(result.status).toBe("stuck");
    });

    it.each([
      // A search started before the fork waits for the alternative's turn
      // too. (An all: a one or an if waiting there would hold the fork back,
      // as Essential Verse's iter IF is not choice-free.)
      [
        "exists g { r := alloc(0); c := all { exists f { a := all { n := f(); write(r, n); n }; f = (g | (() => 2)); a } }; g = (() => 1); t := read(r); (c, t) }",
        ["(((1,), (2,)), 2)"],
      ],
      // ...and starts from the heap handed on, not the one it captured.
      [
        "exists f { r := alloc(0); a := all { f(); n := read(r); m := n + 1; write(r, m); m }; f = ((() => 1) | (() => 2)); t := read(r); (a, t) }",
        ["((1,), 1)", "((2,), 2)"],
      ],
      // An unknown from outside the search stays connected to it.
      [
        "exists y { exists z { r := alloc(0); c := all { (t := y[0]; write(r, t); 1) | (v := read(r); v + 1) }; y = (z,); z = 7; c } }",
        ["(1, 8)"],
      ],
      // A handed-on closure keeps the captures of the branch that wrote it.
      [
        "exists x { y := x; f := () => y; r := alloc(()); x = (1 | 2); old := read(r); write(r, f); if (tuple[old]) then { 0 } else { old() } }",
        ["0", "1"],
      ],
      // A search that wrote before the fork commits only in its turn, keeping
      // the heap it entered with.
      [
        "exists g { r := alloc(0); c := all { exists f { all { write(r, 0); f > 0 }; f = (g | 1); n := read(r); m := n + 1; write(r, m); n } }; g = 1; c }",
        ["(0, 0)"],
      ],
      // A rebased search keeps the earlier alternative's allocations.
      [
        "r := alloc(0); c := all { exists f { all { write(r, 0); f > 0 }; f = (1 | 2); if (f = 1) then { alloc(7) } else { 0 } } }; q := c[0]; read(q)",
        ["7"],
      ],
      // Each branch allocates a fresh reference.
      ["c := all { alloc(0) | alloc(0) }; exists r, s { (r, s) = c; r = s }", []],
    ] satisfies [string, string[]][])("hands the heap on through %s", (source, expected) => {
      expect(answers(source)).toEqual(expected);
    });

    it("holds back only heap operations, not work that merely might use references", () => {
      // As without references: the search runs the loop until the budget ends.
      const source =
        "loop := () => loop(); exists y { c := all { (y = 1; 1) | (one { loop() }; fail) }; y = 1; c }";
      expect(run(source, 300).status).toBe("limited");
    });

    it("never starts a later alternative behind one that waits for good", () => {
      // The for's condition writes before the fork. The first branch waits
      // for g, which never comes; the second, where the condition fails and
      // the loop would run, never starts.
      const source =
        "loop := () => loop(); exists g { r := alloc(0); all { exists f { a := for (write(r, 0); f = 0) { 0 }; f = (g | 1); if (a = ()) then { one { loop() } } else { 0 } } } }";
      expect(run(source, 400).status).toBe("stuck");
    });

    it("compares shared closure captures in linear time", () => {
      const chain = Array.from({ length: 40 }, (_, k) => `f${k + 1} := () => f${k}();`).join(" ");
      expect(answers(`f0 := () => 0; ${chain} r := alloc(f40); (1 | 2); 0`)).toEqual(["0", "0"]);
    });

    it("says when all keeps the writes", () => {
      expect(messages("r := alloc(0); all { write(r, 1) | 2 }")).toContain(
        "Collect 2 results into one tuple, keeping their writes.",
      );
    });
  });

  describe("program order", () => {
    it("forks a later choice before a call that waits for its function, then hands the heap on", () => {
      // The waiting call f[0] is choice-free, as in Essential Verse, so the
      // choice forks first; in each branch the call runs once f is known,
      // and the second branch starts from the heap the first left.
      const source =
        "r := alloc(0); exists f { a := f[0]; b := (1 | 2); f = ((z: any) => { n := read(r); m := n + 1; write(r, m); n }); (a, b) }";
      expect(answers(source)).toEqual(["(0, 1)", "(1, 2)"]);
    });

    it("runs a later write after an earlier call that might write", () => {
      const source =
        "exists f { r := alloc(0); f(r); write(r, 1); f = ((q: any) => write(q, 5)); read(r) }";
      expect(answers(source)).toEqual(["1"]);
      expect(messages(source)).toContain(
        "write waits its turn: earlier work may still use references.",
      );
    });

    it("lets a later write past a call to a type check", () => {
      expect(answers("r := alloc(0); exists x { int(x); write(r, 1); x = 2; read(r) }")).toEqual([
        "1",
      ]);
    });

    it("runs a waiting search's writes before later ones", () => {
      const source =
        "r := alloc(0); exists n { a := one { n > 0; write(r, 5) }; write(r, 9); n = 2; read(r) }";
      expect(answers(source)).toEqual(["9"]);
    });

    it("lets later writes past a waiting search that uses no references", () => {
      const source =
        "r := alloc(0); exists n { a := one { n > 0; 5 }; write(r, 9); n = 2; b := read(r); (a, b) }";
      expect(answers(source)).toEqual(["(5, 9)"]);
    });

    it("waits for an unknown reference, and holds later operations behind it", () => {
      const result = run("exists r { x := read(r); r = alloc(4); x }");
      expect(result.status).toBe("stuck");
      expect(result.events.map((event) => event.message)).toContain(
        "read waits until its reference is known.",
      );
    });

    it("never runs a reference operation in a fork's check ahead", () => {
      // The check ahead skips the write, so the fork happens and both branches write.
      expect(answers("r := alloc(0); x := (1 | 2); write(r, x); read(r)")).toEqual(["1", "2"]);
    });
  });

  describe("for between successes", () => {
    it.each([
      // Each round's condition reads what the earlier bodies wrote.
      [
        "r := alloc(0); for (x := (1 | 2 | 3); n := read(r)) { m := n + x; write(r, m); n }",
        ["(0, 1, 3)"],
      ],
      // The condition may write; its body sees the write.
      [
        "r := alloc(0); xs := for (x := (1 | 2); write(r, x)) { x }; t := read(r); (xs, t)",
        ["((1, 2), 2)"],
      ],
      ["for (q := alloc(1)) { read(q) }", ["(1,)"]],
      [
        "r := alloc(0); xs := for (one { write(r, 1) }) { 1 }; t := read(r); (xs, t)",
        ["((1,), 1)"],
      ],
      // Condition and body writes alternate.
      [
        "r := alloc(0); xs := for (x := (1 | 2); n := read(r); m := n + x; write(r, m)) { k := read(r); j := k * 10; write(r, j); k }; t := read(r); (xs, t)",
        ["((1, 12), 120)"],
      ],
      // A failed condition alternative's write is dropped.
      [
        "r := alloc(0); xs := for (x := (1 | 2 | 3); n := read(r); m := n + x; write(r, m); x < 3) { k := read(r); k * 10 }; t := read(r); (xs, t)",
        ["((10, 30), 3)"],
      ],
      // A body with two results forks the branch; each fork continues the
      // condition on its own heap.
      [
        "r := alloc(0); xs := for (x := (1 | 2); n := read(r)) { d := (10 | 20); m := n + d; write(r, m); m }; t := read(r); (xs, t)",
        ["((10, 20), 20)", "((10, 30), 30)", "((20, 30), 30)", "((20, 40), 40)"],
      ],
      // Outer alternatives take turns with the heap, and each runs a whole for.
      [
        "r := alloc(0); y := (1 | 2); for (x := (1 | 2)) { n := read(r); m := n + x; write(r, m); m }",
        ["(1, 3)", "(4, 6)"],
      ],
      [
        "r := alloc(0); for (x := (1 | 2)) { for (y := (1 | 2)) { n := read(r); m := n + 1; write(r, m); m } }",
        ["((1, 2), (3, 4))"],
      ],
      // Inside a search, the for's writes reach the search's result.
      [
        "r := alloc(0); s := all { xs := for (x := (1 | 2)) { n := read(r); m := n + x; write(r, m); m }; t := read(r); (xs, t) }; s",
        ["(((1, 3), 3),)"],
      ],
      [
        "r := alloc(0); xs := one { for (x := (1 | 2)) { n := read(r); m := n + x; write(r, m); m } }; t := read(r); (xs, t)",
        ["((1, 3), 3)"],
      ],
      // Writes before the condition's choice belong to the first success,
      // so the body's later write is not undone for the second.
      ["for (q := alloc(0); x := (1 | 2)) { n := read(q); write(q, x); n }", ["(0, 1)"]],
      [
        "r := alloc(0); for (write(r, 5); x := (1 | 2)) { n := read(r); m := n + x; write(r, m); n }",
        ["(5, 6)"],
      ],
      // A prefix write followed by a failing alternative still reaches the success.
      ["for (q := alloc(7); x := (1 | 2); x > 1) { read(q) }", ["(7,)"]],
      // A failing body fails the for, and the if undoes every round's writes.
      [
        "r := alloc(0); xs := if (for (x := (1 | 2)) { n := read(r); m := n + x; write(r, m); x < 2; m }) then { 1 } else { 0 }; t := read(r); (xs, t)",
        ["(0, 0)"],
      ],
    ] satisfies [string, string[]][])("runs %s", (source, answers) => {
      const result = run(source, 3000);
      expect(result.status).toBe("complete");
      expect(result.answers.map((answer) => answer.text)).toEqual(answers);
    });

    it("looks for the next success only after the body has written", () => {
      const result = run(
        "r := alloc(0); for (x := (1 | 2); n := read(r)) { m := n + x; write(r, m); n }",
      );
      const messages = result.events.map((event) =>
        event.searchEvent ? `search: ${event.searchEvent.message}` : event.message,
      );
      const firstWrite = messages.indexOf("Write 1 to ref1, replacing 0.");
      const secondRead = messages.indexOf("search: Read ref1: it holds 1.");
      expect(firstWrite).toBeGreaterThan(-1);
      expect(secondRead).toBeGreaterThan(firstWrite);
    });

    it("waits for a body that may still write before looking further", () => {
      // f(x) waits for f, and f might write, so the condition's next read waits too.
      const result = run(
        "exists f { r := alloc(0); xs := for (x := (1 | 2); n := read(r)) { f(n) }; f = ((k: any) => (write(r, 7); k)); xs }",
      );
      expect(result.status).toBe("complete");
      expect(result.answers.map((answer) => answer.text)).toEqual(["(0, 7)"]);
    });
  });

  it.each([
    ["read(3)", "read needs a reference, not 3."],
    ["r := alloc(0); write(r)", "write takes a reference and a value: write(r, v)."],
    ["r := alloc(0); r[1]", "A reference cannot be applied as a function; read it first."],
  ])("refuses %s", (source, message) => {
    const result = run(source);
    expect(result.status).toBe("stuck");
    expect(result.events.map((event) => event.message)).toContain(message);
  });

  it("reserves the names", () => {
    expect(() => parse("read := 1; read")).toThrow();
  });

  it("supports manual ASTs", () => {
    const r = ast.variable("r");
    const program = ast.letIn(
      "r",
      ast.apply(ast.builtin("alloc"), ast.integer(1)),
      ast.sequence(
        ast.apply(ast.builtin("write"), ast.tuple(r, ast.integer(2))),
        ast.apply(ast.builtin("read"), r),
      ),
    );
    expect(new Machine(program).run().answers.map((answer) => answer.text)).toEqual(["2"]);
  });
});
