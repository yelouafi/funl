import { describe, expect, it } from "vite-plus/test";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { catalog, findExample } from "./ui/catalog.ts";

function sumMachine(): Machine {
  return new Machine(parse(findExample("constrainedSum").source));
}

describe("scheduler inspection", () => {
  it("identifies the first attempt without confusing replacement work with the last task", () => {
    const machine = sumMachine();
    const before = machine.snapshot();
    const initial = before.branches[0]?.work[0];
    expect(before.nextStep).toEqual({ kind: "attempt", branchId: "root", taskId: initial?.id });
    const event = machine.step();
    const after = machine.snapshot();
    expect(event?.taskId).toBe(initial?.id);
    expect(after.branches[0]?.work[0]?.id).not.toBe(event?.taskId);
    // Nested exists binders share a source range, but they are distinct tasks.
    expect(after.branches[0]?.work[0]?.source).toEqual(event?.source);
    expect(after.branches[0]?.lastStep).toEqual(event);
  });

  it("skips an unchanged suspension, then retries it after progress without moving it", () => {
    const machine = sumMachine();
    const suspended = machine.run(7);
    const tasks = suspended.snapshot.branches[0]?.work;
    const addition = tasks?.[0];
    const record = tasks?.[1];
    expect(suspended.events.at(-1)?.taskId).toBe(addition?.id);
    expect(suspended.snapshot.nextStep).toEqual({
      kind: "attempt",
      branchId: "root",
      taskId: record?.id,
    });
    expect(machine.snapshot()).toEqual(suspended.snapshot);
    expect(machine.snapshot()).toEqual(suspended.snapshot);
    expect(machine.step()?.taskId).toBe(record?.id);
    const afterProgress = machine.snapshot();
    expect(afterProgress.branches[0]?.work[0]?.id).toBe(addition?.id);
    expect(afterProgress.nextStep).toEqual({
      kind: "attempt",
      branchId: "root",
      taskId: addition?.id,
    });
    // The retry can remain blocked silently; the next observable event may be later work.
    expect(machine.step()?.taskId).not.toBe(addition?.id);
  });

  it("keeps copied task identities branch-qualified and schedules only the first child", () => {
    const machine = sumMachine();
    const before = machine.run(7);
    const additionId = before.snapshot.branches[0]?.work[0]?.id;
    const forked = machine.run(18);
    const fork = forked.events.at(-1);
    expect(fork?.kind).toBe("fork");
    expect(forked.snapshot.nextStep).toEqual({
      kind: "attempt",
      branchId: "root.0",
      taskId: additionId,
    });
    for (const branch of forked.snapshot.branches) {
      expect(branch.work[0]?.id).toBe(additionId);
      expect(branch.work.some((task) => task.id === fork?.taskId)).toBe(false);
      expect(new Set(branch.work.map((task) => task.id)).size).toBe(branch.work.length);
    }
    const failed = machine.run(29);
    expect(failed.events.at(-1)?.kind).toBe("failed");
    expect(failed.snapshot.nextStep?.branchId).toBe("root.1");
    const firstBranch = failed.snapshot.branches[0];
    expect(firstBranch?.work.some((task) => task.id === firstBranch.lastStep?.taskId)).toBe(true);
  });

  it("exposes branch completion as a transition without a pending task", () => {
    const machine = new Machine(parse("1"));
    machine.run(2);
    const beforeCompletion = machine.snapshot();
    expect(beforeCompletion.branches[0]?.work).toEqual([]);
    expect(beforeCompletion.nextStep).toEqual({ kind: "complete", branchId: "root" });
    expect(machine.step()?.taskId).toBeNull();
    expect(machine.snapshot().nextStep).toBeNull();
  });

  it("does not nominate blocked or terminal work when no task can be attempted", () => {
    const machine = new Machine(parse("exists x { x + 1 }"));
    machine.run(3);
    const blocked = machine.snapshot();
    expect(blocked.branches[0]?.work[0]?.waiting).not.toBeNull();
    expect(blocked.nextStep).toEqual({ kind: "stuck", branchId: "root" });
    expect(machine.step()?.taskId).toBeNull();
    expect(machine.snapshot().nextStep).toBeNull();
    expect(new Machine(parse("fail")).run().snapshot.nextStep).toBeNull();
  });

  it("reports the variables each transition binds, including aliases and inner searches", () => {
    const bindings = (source: string) =>
      new Machine(parse(source))
        .run()
        .events.map((event) => event.searchEvent ?? event)
        .flatMap((event) => event.bound.map((variable) => variable.name))
        .filter((name) => !name.startsWith("$"));
    expect(bindings("exists x, y { x = y; y = 3; x }")).toEqual(["x", "y"]);
    // z aliases rigid outer x and the search completes first. Synchronizing x into
    // the search later is not an inner binding, so x is reported once, by the outer step.
    expect(bindings("exists x, a { a = all { exists z { z = x; z } }; x = 1; a }")).toEqual([
      "z",
      "a",
      "x",
    ]);
    // A failed equation reports no binding, even if unification started.
    const failed = new Machine(parse("exists x { (x, 1) = (2, 3); x }")).run();
    expect(failed.events.at(-1)?.kind).toBe("failed");
    expect(failed.events.at(-1)?.bound).toEqual([]);
  });

  it.each(catalog)("peeks exactly the next transition of $id without changing state", (example) => {
    const machine = new Machine(parse(example.source));
    for (let count = 0; count < 200; count++) {
      const before = machine.snapshot();
      const peeked = machine.peek();
      expect(machine.snapshot()).toEqual(before);
      const event = machine.step();
      expect(event).toEqual(peeked);
      if (event === null) break;
    }
  });
});
