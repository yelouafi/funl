import { describe, expect, it } from "vite-plus/test";
import { DebuggerSession } from "./session.ts";
import { Machine } from "../../machine.ts";
import type { StepEvent } from "../../machine.ts";
import { parse } from "../../parser.ts";
import { catalog } from "../catalog.ts";
import { isKeyEvent } from "../eventSignificance.ts";

describe("debugger session", () => {
  it("skips bookkeeping by default and preserves it for detailed inspection", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "constrainedSum" });
    for (let index = 0; index < 7; index++) session.execute({ kind: "step" });
    const visible = session.execute({ kind: "step" });
    expect(visible.events.map((event) => [event.step, event.internal])).toEqual([
      [8, true],
      [9, false],
    ]);
    expect(visible.status).toBe("paused");
    session.execute({ kind: "reset", exampleId: "constrainedSum" });
    for (let index = 0; index < 7; index++)
      session.execute({ kind: "step", showInternalSteps: true });
    const detailed = session.execute({ kind: "step", showInternalSteps: true });
    expect(detailed.events.map((event) => [event.step, event.internal])).toEqual([[8, true]]);
    expect(detailed.snapshot.branches[0]?.lastVisibleStep?.step).toBe(7);
    // Switching views does not reset execution or lose trace entries.
    expect(session.execute({ kind: "step" }).events.map((event) => event.step)).toEqual([9]);
  });

  it.each(catalog)(
    "preserves every transition and ordered result when stepping $id in either mode",
    (example) => {
      const expected = new Machine(parse(example.source)).run();
      for (const showInternalSteps of [false, true]) {
        const session = new DebuggerSession();
        let state = session.execute({ kind: "reset", exampleId: example.id });
        const events: StepEvent[] = [];
        for (
          let count = 0;
          count < 200 && state.status !== "complete" && state.status !== "stuck";
          count++
        ) {
          state = session.execute({ kind: "step", showInternalSteps });
          events.push(...state.events);
          if (!showInternalSteps) expect(state.events.at(-1)?.internal).toBe(false);
          else expect(state.events).toHaveLength(1);
        }
        expect(state.status).toBe(expected.status);
        expect(events).toEqual(expected.events);
        expect(state.snapshot).toEqual(expected.snapshot);
        expect(state.answers.map((answer) => answer.text)).toEqual(
          expected.answers.map((answer) => answer.text),
        );
      }
    },
  );

  it.each(catalog)("stops only at key events when stepping $id by key event", (example) => {
    const expected = new Machine(parse(example.source)).run();
    const session = new DebuggerSession();
    let state = session.execute({ kind: "reset", exampleId: example.id });
    const events: StepEvent[] = [];
    for (
      let count = 0;
      count < 200 && state.status !== "complete" && state.status !== "stuck";
      count++
    ) {
      state = session.execute({ kind: "step", granularity: "key" });
      events.push(...state.events);
      const last = state.events.at(-1);
      // Every Step lands on a key event, and no key event is skipped over.
      expect(last && isKeyEvent(last)).toBe(true);
      expect(state.events.slice(0, -1).some(isKeyEvent)).toBe(false);
    }
    expect(events).toEqual(expected.events);
    expect(state.status).toBe(expected.status);
  });

  it("groups wiring around the bindings, waits, and forks of a constrained sum", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "constrainedSum" });
    const landed = Array.from({ length: 5 }, () => {
      const event = session.execute({ kind: "step", granularity: "key" }).events.at(-1);
      return [event?.step, event?.kind, event?.bound.map((variable) => variable.name)];
    });
    expect(landed).toEqual([
      [7, "suspend", []],
      [12, "progress", ["total"]],
      [17, "fork", []],
      [20, "progress", ["x"]],
      [21, "progress", ["y"]],
    ]);
  });

  it("starts at step zero and emits only new events for each command", () => {
    const session = new DebuggerSession();
    const initial = session.execute({ kind: "reset", exampleId: "constrainedSum" });
    expect(initial.status).toBe("ready");
    expect(initial.snapshot.steps).toBe(0);
    const first = session.execute({ kind: "step" });
    const second = session.execute({ kind: "step" });
    expect(first.events.map((event) => event.step)).toEqual([1]);
    expect(second.events.map((event) => event.step)).toEqual([2]);
    expect(second.status).toBe("paused");
  });

  it("resumes a limited run and preserves the ordered results", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "constrainedSum" });
    expect(session.execute({ kind: "run", budget: 25 }).status).toBe("limited");
    const result = session.execute({ kind: "run", budget: 100 });
    expect(result.status).toBe("complete");
    expect(result.events[0]?.step).toBe(26);
    expect(result.answers.map((answer) => answer.text)).toEqual(["(2, 10, 12)"]);
    expect(result.snapshot.branches.map((branch) => branch.status)).toEqual([
      "failed",
      "succeeded",
      "failed",
    ]);
  });

  it("clears the machine and answers when switching examples", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "constrainedSum" });
    session.execute({ kind: "run", budget: 100 });
    const initial = session.execute({ kind: "reset", exampleId: "sharedChoice" });
    expect(initial.snapshot.steps).toBe(0);
    expect(initial.answers).toEqual([]);
    expect(initial.events).toEqual([]);
    expect(
      session.execute({ kind: "run", budget: 100 }).answers.map((answer) => answer.text),
    ).toEqual(["(1, 1)", "(2, 2)"]);
  });

  it("sends cloneable, JSON-compatible view data without exposing runtime closures", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "delayedFunctionChoice" });
    const result = session.execute({ kind: "run", budget: 1000 });
    expect(structuredClone(result)).toEqual(result);
    expect(() => JSON.stringify(result)).not.toThrow();
    expect(result.answers.map((answer) => answer.text)).toEqual([
      "(1, 10)",
      "(1, 20)",
      "(2, 10)",
      "(2, 20)",
    ]);
  });

  it("replays any past step without changing the live machine", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "constrainedSum" });
    const states = [session.execute({ kind: "step" })];
    for (let index = 0; index < 24; index++) states.push(session.execute({ kind: "step" }));
    for (const state of states) {
      const past = session.inspect(state.snapshot.steps);
      expect(past.snapshot).toEqual(state.snapshot);
      expect(past.answers).toEqual(state.answers);
    }
    expect(session.inspect(0).status).toBe("ready");
    // Inspection is read-only: execution continues from the live step.
    const live = states.at(-1)?.snapshot.steps ?? 0;
    expect(session.execute({ kind: "step" }).events[0]?.step).toBe(live + 1);
    expect(() => session.inspect(live + 99)).toThrow("History step must be between 0 and");
    expect(() => new DebuggerSession().inspect(0)).toThrow("Select an example");
  });

  it("rejects execution without initialization and invalid budgets", () => {
    const session = new DebuggerSession();
    expect(() => session.execute({ kind: "step" })).toThrow("Select an example");
    session.execute({ kind: "reset", exampleId: "sharedChoice" });
    for (const budget of [0, -1, 0.5, Infinity, 10_001]) {
      expect(() => session.execute({ kind: "run", budget })).toThrow("Run budget");
    }
  });
});
