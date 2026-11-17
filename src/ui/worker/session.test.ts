import { describe, expect, it } from "vite-plus/test";
import { DebuggerSession } from "./session.ts";
import type { Command } from "./protocol.ts";
import { Machine } from "../../machine.ts";
import type { StepEvent } from "../../machine.ts";
import { parse } from "../../parser.ts";
import { catalog, findExample } from "../catalog.ts";
import { innermostEvent, isKeyEvent } from "../eventSignificance.ts";

describe("debugger session", () => {
  it("hides bookkeeping by default and preserves it for detailed inspection", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "constrainedSum" });
    for (let index = 0; index < 6; index++) session.execute({ kind: "step" });
    // The shown transition 7 runs, then hidden transition 8, stopping before 9.
    const visible = session.execute({ kind: "step" });
    expect(visible.events.map((event) => [event.step, event.internal])).toEqual([
      [7, false],
      [8, true],
    ]);
    expect(visible.next?.step).toBe(9);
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

  /** Step runs one transition, then continues while the next is not a stop. */
  function expectStopsBefore(
    exampleId: (typeof catalog)[number]["id"],
    command: Extract<Command, { kind: "step" }>,
    isStop: (event: StepEvent) => boolean,
  ): void {
    const expected = new Machine(parse(findExample(exampleId).source)).run();
    const session = new DebuggerSession();
    let state = session.execute({ kind: "reset", exampleId });
    expect(state.next).toEqual(expected.events[0] ?? null);
    const events: StepEvent[] = [];
    for (
      let count = 0;
      // The longest finishing example, appendBackwards, runs 453 steps.
      count < 500 &&
      state.status !== "complete" &&
      state.status !== "stuck" &&
      state.status !== "error";
      count++
    ) {
      const pending = state.next;
      state = session.execute(command);
      // The transition shown as next is exactly the one the Step executes first,
      // and the Step stops just before the next stop.
      expect(state.events[0]).toEqual(pending);
      expect(state.events.slice(1).some(isStop)).toBe(false);
      expect(state.next === null || isStop(state.next)).toBe(true);
      events.push(...state.events);
    }
    expect(events).toEqual(expected.events);
    expect(state.status).toBe(expected.status);
    expect(state.snapshot).toEqual(expected.snapshot);
    expect(state.next).toBeNull();
    expect(state.answers.map((answer) => answer.text)).toEqual(
      expected.answers.map((answer) => answer.text),
    );
  }

  // Stepping is compared with a complete run, which a never-ending example lacks.
  const finishing = catalog.filter((example) => example.expectedStatus !== "limited");

  it.each(finishing)("stops before each key event when stepping $id", (example) => {
    expectStopsBefore(example.id, { kind: "step", granularity: "key" }, isKeyEvent);
  });

  it.each(finishing)("stops before each shown transition when small-stepping $id", (example) => {
    expectStopsBefore(example.id, { kind: "step", granularity: "single" }, (e) => !e.internal);
    expectStopsBefore(
      example.id,
      { kind: "step", granularity: "single", showInternalSteps: true },
      () => true,
    );
  });

  it("pauses before the choice of a filtered search, then forks", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "filteredChoice" });
    const first = session.execute({ kind: "step", granularity: "key" });
    expect(first.events.map((event) => event.step)).toEqual([1, 2, 3, 4]);
    expect(first.next?.kind).toBe("fork");
    const pending = first.snapshot.branches[0]?.work.find((task) => task.id === first.next?.taskId);
    expect(pending?.description).toBe("Fork: 1 | (2 | 3)");
    const second = session.execute({ kind: "step", granularity: "key" });
    expect(second.events[0]?.kind).toBe("fork");
    // The first alternative opens with its own first task pending.
    expect(second.next?.branchStart).toBe(true);
    expect(second.next?.branchId).toBe("root.0");
    const third = session.execute({ kind: "step", granularity: "key" });
    expect(third.next?.bound).toEqual([{ id: 1, name: "x" }]);
  });

  it("stops when the next alternative starts, as the program does at step zero", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "orderedChoice" });
    const steps = [1, 2, 3, 4].map(() => session.execute({ kind: "step", granularity: "key" }));
    expect(steps[3]?.events.map((event) => event.message)).toEqual(["Branch succeeds with 1."]);
    expect(steps[3]?.next?.branchId).toBe("root.1");
    expect(steps[3]?.next?.branchStart).toBe(true);
  });

  it("stops after an if decides, with the selected body pending", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "conditionFinds" });
    let state = session.execute({ kind: "step", granularity: "key" });
    while (!state.events.some((event) => event.kind === "commit")) {
      state = session.execute({ kind: "step", granularity: "key" });
    }
    expect(state.events.at(-1)?.kind).toBe("commit");
    expect(state.next?.bodyStart).toBe(true);
    const root = state.snapshot.branches[0];
    const pending = root?.work.find((task) => task.id === state.next?.taskId);
    expect(pending?.description).toBe("(i, y) → program result");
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
    const result = session.execute({ kind: "run", budget: 200 });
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
      "(2, 10)",
      "(1, 20)",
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

  it("replays pruning without rewinding the committed live search", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "firstMatching" });
    const result = session.execute({ kind: "run", budget: 100 });
    const commit = result.events.find((event) => event.kind === "commit");
    if (!commit) throw new Error("Expected a commitment event");
    const before = session.inspect(commit.step - 1);
    const after = session.inspect(commit.step);
    const states = (state: typeof before) =>
      state.snapshot.branches[0]?.searches?.[0]?.snapshot.branches.map((b) => b.status);
    expect(states(before)).toEqual(["failed", "succeeded", "running"]);
    expect(states(after)).toEqual(["failed", "succeeded", "pruned"]);
    expect(session.inspect(result.snapshot.steps).snapshot).toEqual(result.snapshot);
  });

  it("reports the program's verdicts with every state", () => {
    const session = new DebuggerSession();
    const initial = session.execute({ kind: "reset", exampleId: "effectDeclared" });
    expect(initial.verifying).toBeNull();
    expect(initial.verdicts.functions.map((found) => [found.name, found.verdict])).toEqual([
      ["positive", "proved"],
      ["double", "proved"],
      ["safe", "violated"],
    ]);
    const stepped = session.execute({ kind: "step" });
    expect(stepped.verdicts).toEqual(initial.verdicts);
    expect(structuredClone(stepped)).toEqual(stepped);
  });

  it("steps one function's verification beside the program, and replays it", () => {
    const session = new DebuggerSession();
    const plain = new Machine(parse(findExample("verifyDischarged").source)).run();
    const initial = session.execute({ kind: "reset", exampleId: "verifyDischarged", verifying: 2 });
    expect(initial.verifying).toBe(2);
    const states = [initial];
    for (let count = 0; count < 200 && states.at(-1)?.status !== "complete"; count++) {
      states.push(session.execute({ kind: "step", granularity: "key" }));
    }
    const last = states.at(-1);
    // The program's own answers are those of a plain run.
    expect(last?.status).toBe("complete");
    expect(last?.answers.map((answer) => answer.text)).toEqual(
      plain.answers.map((answer) => answer.text),
    );
    // Only the chosen function is verified: one verify search, whose branches are worlds.
    const searches = last?.snapshot.branches[0]?.searches ?? [];
    const verifications = searches.filter((search) => search.kind === "verify");
    expect(verifications).toHaveLength(1);
    expect(
      verifications[0]?.snapshot.branches.map((world) => [
        world.status,
        world.dropped,
        world.assumptions,
      ]),
    ).toEqual([
      ["succeeded", undefined, ["x is an integer", "0 < x"]],
      ["pruned", "discharged", ["x is an integer", "x <= 0"]],
      ["failed", undefined, ["x is not an integer"]],
    ]);
    // A split is a stop: the step before it shows the question pending.
    const pending = states.flatMap((state) => (state.next ? [innermostEvent(state.next)] : []));
    expect(pending.some((event) => event.kind === "assume")).toBe(true);
    // Time travel replays the same verifying machine.
    for (const state of states) {
      const past = session.inspect(state.snapshot.steps);
      expect(past.snapshot).toEqual(state.snapshot);
      expect(past.verifying).toBe(2);
    }
    expect(structuredClone(last)).toEqual(last);
    expect(() =>
      session.execute({ kind: "reset", exampleId: "verifyDischarged", verifying: 7 }),
    ).toThrow("No such declared function");
  });

  it("rejects execution without initialization and invalid budgets", () => {
    const session = new DebuggerSession();
    expect(() => session.execute({ kind: "step" })).toThrow("Select an example");
    session.execute({ kind: "reset", exampleId: "sharedChoice" });
    for (const budget of [0, -1, 0.5, Infinity, 10_001]) {
      expect(() => session.execute({ kind: "run", budget })).toThrow("Run budget");
    }
  });

  it("runs the source it is given over the example's", () => {
    const session = new DebuggerSession();
    session.execute({ kind: "reset", exampleId: "value", source: "1 | 2" });
    const done = session.execute({ kind: "run", budget: 1000 });
    expect(done.source).toBe("1 | 2");
    expect(done.answers.map((answer) => answer.text)).toEqual(["1", "2"]);
    expect(() => session.execute({ kind: "reset", exampleId: "value", source: "1 +" })).toThrow();
  });
});
