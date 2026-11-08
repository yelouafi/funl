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
    ["r := alloc(0); int(r) | tuple(r)", []],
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
    // Each branch of a fork has its own heap.
    ["r := alloc(0); x := (1 | 2); write(r, x); read(r)", ["1", "2"]],
    // for bodies run in this branch, in order.
    [
      "r := alloc(0); for (x := (1 | 2 | 3)) { y := read(r); z := y + x; write(r, z) }; read(r)",
      ["6"],
    ],
    // all and for conditions may read.
    ["r := alloc(5); all { read(r) | 2 }", ["(5, 2)"]],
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
    const result = run("r := alloc(0); x := (1 | 2); write(r, x)");
    expect(result.snapshot.branches.map((branch) => branch.references)).toEqual([
      [{ name: "ref1", value: "1" }],
      [{ name: "ref1", value: "2" }],
    ]);
  });

  describe("program order", () => {
    it("runs a later write after an earlier call that might write", () => {
      const source =
        "exists f { r := alloc(0); f(r); write(r, 1); f = (q => write(q, 5)); read(r) }";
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

  describe("read-only searches", () => {
    it.each([
      ["r := alloc(0); all { write(r, 1) | 2 }"],
      ["all { alloc(1) }"],
      ["r := alloc(0); for (x := (1 | 2); write(r, x)) { x }"],
      // The restriction reaches into a one inside all.
      ["r := alloc(0); all { one { write(r, 1) } }"],
    ])("refuses %s", (source) => {
      const result = run(source);
      expect(result.status).toBe("stuck");
      const searchMessages = result.events.flatMap((event) =>
        event.searchEvent ? [event.searchEvent.message] : [],
      );
      expect(searchMessages.some((message) => message.includes("not supported inside all"))).toBe(
        true,
      );
    });
  });

  it.each([
    ["read(3)", "read needs a reference, not 3."],
    ["r := alloc(0); write(r)", "write takes a reference and a value: write(r, v)."],
    ["r := alloc(0); r(1)", "A reference cannot be applied as a function; read it first."],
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
