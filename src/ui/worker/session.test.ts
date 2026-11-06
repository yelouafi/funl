import { describe, expect, it } from "vite-plus/test";
import { DebuggerSession } from "./session.ts";

describe("debugger session", () => {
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

  it("rejects execution without initialization and invalid budgets", () => {
    const session = new DebuggerSession();
    expect(() => session.execute({ kind: "step" })).toThrow("Select an example");
    session.execute({ kind: "reset", exampleId: "sharedChoice" });
    for (const budget of [0, -1, 0.5, Infinity, 10_001]) {
      expect(() => session.execute({ kind: "run", budget })).toThrow("Run budget");
    }
  });
});
