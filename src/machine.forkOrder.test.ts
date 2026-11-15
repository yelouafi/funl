import { describe, expect, it } from "vite-plus/test";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { findExample } from "./ui/catalog.ts";

function run(source: string, budget = 2000) {
  return new Machine(parse(source)).run(budget);
}

const append =
  "append := (xs: any, ys: any) => (xs = (); ys) | (exists h, t { xs = (h, t); r := append(t, ys); (h, r) });";

describe("checking ahead of a fork", () => {
  it("runs a function backwards to completion", () => {
    const result = run(findExample("appendBackwards").source);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual([
      "((), (1, (2, ())))",
      "((1, ()), (2, ()))",
      "((1, (2, ())), ())",
    ]);
    expect(result.events.at(-1)?.message).toMatch(/^Fork skipped: /);
  });

  it("still runs the same function forwards", () => {
    const result = run(`${append} a := (2, ()); b := (1, a); c := (3, ()); append(b, c)`);
    expect(result.answers.map((answer) => answer.text)).toEqual(["(1, (2, (3, ())))"]);
  });

  it("skips a fork when later work fails every alternative", () => {
    const result = run("x := (1 | 2); 0 = 1; x");
    expect(result.status).toBe("complete");
    expect(result.answers).toEqual([]);
    expect(result.events.some((event) => event.kind === "fork")).toBe(false);
    expect(result.events.at(-1)?.message).toBe(
      "Fork skipped: a later check fails in every alternative. 0 does not match 1.",
    );
  });

  it("forks as before when the later work only waits or succeeds", () => {
    const result = run("x := (1 | 2 | 3); x > 1; x");
    expect(result.events.filter((event) => event.kind === "fork")).toHaveLength(2);
    expect(result.answers.map((answer) => answer.text)).toEqual(["2", "3"]);
  });

  // The check works on a copy: nothing it binds wakes earlier work, here a
  // search waiting for f, before the alternatives bind x. (A one waiting
  // there would hold the fork back instead, as Essential Verse's iter IF is
  // not choice-free: that program runs out of steps, as Verse's does.)
  it.each([
    [
      "all",
      "a := all { f(x) }; x = (0 | 2); f = ((n: any) => (n = 1; f(n)) | 7)",
      ["(7,)", "(7,)"],
    ],
    [
      "for",
      "a := for (y := f(x)) { y }; x = (0 | 2); f = ((n: any) => (n = 1; f(n)) | 7)",
      ["(7,)", "(7,)"],
    ],
  ])("leaves earlier work waiting for the alternatives (%s)", (_, body, answers) => {
    const result = run(`exists f, x { ${body}; a }`);
    expect(result.status).toBe("complete");
    expect(result.answers.map((answer) => answer.text)).toEqual(answers);
  });

  it("does not feed a waiting search a value it checks ahead", () => {
    // As measured on Essential Verse, which fails it too.
    const result = run(
      "f := (n: any) => if (n = 1) then { f(n) } else { 7 }; exists x { a := all { f(x) }; x = (0 | 2); x = 1; a }",
    );
    expect(result.status).toBe("complete");
    expect(result.answers).toEqual([]);
  });
});

describe("functions in unification", () => {
  it.each([
    // A function never equals data, whichever unification runs first. VC's
    // u-fail is stuck here instead, so its outcome depends on order (§4.1.1).
    "exists x, y { x = ((n: any) => n); y = x; y = (y,) }",
    "f := (n: any) => n; exists y { f = ((1 | 2); y = all { y }) }",
    "exists x, y { ((x = ((n: any) => n); y = (y,)) | fail); y = x }",
    "exists y { y = (((n: any) => n) | 1); y = (y,) }",
    "f := (n: any) => n; f = 1",
  ])("fails %s", (source) => {
    const result = run(source);
    expect(result.status).toBe("complete");
    expect(result.answers).toEqual([]);
  });

  it("lets if fall back when a function meets data", () => {
    const result = run(
      "f := (n: any) => n; if (exists y { f = ((1 | 2); y = all { y }) }) then { 7 } else { 9 }",
    );
    expect(result.answers.map((answer) => answer.text)).toEqual(["9"]);
  });

  it("still waits when comparing two functions", () => {
    const result = run("f := (n: any) => n; g := (n: any) => n; f = g");
    expect(result.status).toBe("stuck");
  });

  it("says which kind of data a function failed to match", () => {
    const result = run("f := (n: any) => n; f = (1, 2)");
    expect(result.events.at(-1)?.message).toMatch(/: a function is not a tuple\.$/);
  });
});
