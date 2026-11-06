import { describe, expect, it } from "vite-plus/test";
import { isBookkeeping } from "./bookkeeping.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { bindVariable, createStore, freshVariable } from "./store.ts";
import { findExample } from "./ui/catalog.ts";

describe("unused-result bookkeeping", () => {
  it("only classifies fresh unused-result bindings, never constraints or result production", () => {
    const store = createStore();
    const discard = freshVariable(store, "$discard");
    const result = freshVariable(store, "$result");
    const x = freshVariable(store, "x");
    const y = freshVariable(store, "y");
    expect(isBookkeeping(store, { kind: "unify", left: discard, right: x })).toBe(true);
    expect(isBookkeeping(store, { kind: "unify", left: x, right: discard })).toBe(true);
    expect(isBookkeeping(store, { kind: "unify", left: x, right: y })).toBe(false);
    expect(isBookkeeping(store, { kind: "unify", left: result, right: x })).toBe(false);
    expect(isBookkeeping(store, { kind: "unify", left: discard, right: discard })).toBe(false);
    expect(
      isBookkeeping(store, {
        kind: "unify",
        left: discard,
        right: { kind: "tuple", items: [discard] },
      }),
    ).toBe(false);
    bindVariable(store, discard, { kind: "integer", value: 1n });
    expect(
      isBookkeeping(store, { kind: "unify", left: discard, right: { kind: "integer", value: 2n } }),
    ).toBe(false);
  });

  it("retains both raw and visible last steps when bookkeeping executes", () => {
    const machine = new Machine(parse(findExample("constrainedSum").source));
    const visible = machine.run(7).events.at(-1);
    const before = machine.snapshot();
    expect(before.branches[0]?.work.map((task) => task.internal)).toEqual([false, true, false]);
    const bookkeeping = machine.step();
    expect(bookkeeping?.internal).toBe(true);
    const branch = machine.snapshot().branches[0];
    expect(branch?.lastStep).toEqual(bookkeeping);
    expect(branch?.lastVisibleStep).toEqual(visible);
  });

  it.each([
    ["x := fail; 42", "complete", []],
    ["(1 | 2); 42", "complete", ["42", "42"]],
    ["exists x { x + 1; 42 }", "stuck", []],
    ["1 = 2; 42", "complete", []],
  ] satisfies [string, string, string[]][])(
    "keeps discarded computations observable: %s",
    (source, status, answers) => {
      const result = new Machine(parse(source)).run();
      expect(result.status).toBe(status);
      expect(result.answers.map((answer) => answer.text)).toEqual(answers);
      expect(
        result.events
          .filter((event) => event.internal)
          .every((event) => event.kind === "progress" && event.operation === "unify"),
      ).toBe(true);
      const significant = result.events.filter((event) =>
        ["failed", "suspend", "fork", "stuck", "succeeded"].includes(event.kind),
      );
      expect(significant.length).toBeGreaterThan(0);
      expect(significant.every((event) => !event.internal)).toBe(true);
    },
  );
});
