import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { branchName } from "./branchLabels.tsx";
import { findExample } from "./catalog.ts";
import {
  eventAt,
  eventLocation,
  findBranch,
  enclosingBranch,
  isInside,
  locationKey,
  locationName,
  outerValue,
} from "./branchLocation.ts";

describe("branch names", () => {
  it.each([
    ["root", "Root"],
    ["root.1.0", "1.0"],
    ["root.1.1.0", "1.1.0"],
    ["root.1.1.1.1.0", "1⁴.0"],
    ["root.0.1.1.1", "0.1³"],
    ["root.1.1.1.1.1.1.1.1.1.1.1.1", "1¹²"],
  ])("names %s as %s, counting runs of one choice", (id, name) => {
    expect(branchName(id)).toBe(name);
  });
});

describe("branch locations", () => {
  it("finds a search that ran before its branch forked through the forked branch", () => {
    const result = new Machine(
      parse("a := one { 10 | 20 }; b := (a | a + 1); c := (0 | 1); (b, c)"),
    ).run();
    // The one ran in root; root then forked twice, so only root's leaves remain.
    const event = result.events.find((item) => item.searchEvent?.kind === "succeeded");
    if (!event) throw new Error("Expected an alternative to succeed");
    const location = eventLocation(event);
    expect(location.searchPath[0]?.branchId).toBe("root");
    expect(locationName(location)).toBe("Root › one › 0");
    expect(findBranch(result.snapshot, location)?.status).toBe("succeeded");
    expect(enclosingBranch(result.snapshot, location.searchPath)?.id).toBe("root.0.0");
  });

  it("finds the condition branches a for reaches after its first body", () => {
    const result = new Machine(parse("for (x := (1 | 2)) { x }")).run();
    // The second success comes from the for's continuation, after the first body.
    const events = result.events.filter((item) => item.searchEvent?.kind === "succeeded");
    expect(events).toHaveLength(2);
    for (const event of events) {
      expect(findBranch(result.snapshot, eventLocation(event))?.status).toBe("succeeded");
    }
  });

  it("does not resolve a search still running when its branch forked", () => {
    const machine = new Machine(parse(findExample("collectOuterChoices").source));
    // Find an event inside the all while root has not forked yet.
    let event = machine.step();
    while (event && eventLocation(event).searchPath.length === 0) event = machine.step();
    if (!event) throw new Error("Expected an event inside the search");
    const location = eventLocation(event);
    expect(location.searchPath[0]?.branchId).toBe("root");
    expect(findBranch(machine.snapshot(), location)).toBeDefined();
    // After the fork each alternative runs its own copy; "root" names neither.
    const result = machine.run(1000);
    expect(result.snapshot.branches.length).toBeGreaterThan(1);
    expect(findBranch(result.snapshot, location)).toBeUndefined();
    expect(enclosingBranch(result.snapshot, location.searchPath)).toBeUndefined();
  });

  it("names mixed one/all paths from execution events", () => {
    const machine = new Machine(parse("one { all { 1 | 2 } | 3 }"));
    const event = machine.run().events.find((item) => eventLocation(item).searchPath.length === 2);
    if (!event) throw new Error("Expected a mixed nested event");
    expect(locationName(eventLocation(event))).toBe("Root › one › 0 › all");
  });

  it("addresses a branch inside nested searches through their tasks", () => {
    const machine = new Machine(parse(findExample("collectNested").source));
    // Run until an event happens two searches deep.
    let event = machine.step();
    while (event && eventLocation(event).searchPath.length < 2) event = machine.step();
    if (!event) throw new Error("Expected a doubly nested event");
    const location = eventLocation(event);
    const snapshot = machine.snapshot();
    expect(findBranch(snapshot, location)?.id).toBe(location.branchId);
    expect(eventAt(event, location.searchPath)?.branchId).toBe(location.branchId);
    expect(eventAt(event, [{ branchId: "elsewhere", taskId: 0, kind: "all" }])).toBeUndefined();
    expect(locationName(location)).toMatch(/^Root › all › .*all/);
    const outer = { searchPath: [], branchId: location.searchPath[0]?.branchId ?? "" };
    expect(isInside(location, outer)).toBe(true);
    expect(isInside(outer, location)).toBe(false);
  });

  it("names a search's root branch after the all itself", () => {
    const inner = {
      searchPath: [{ branchId: "root", taskId: 3, kind: "all" as const }],
      branchId: "root",
    };
    expect(locationName(inner)).toBe("Root › all");
    expect(locationName({ ...inner, branchId: "root.1.0" })).toBe("Root › all › 1.0");
    expect(locationName({ searchPath: [], branchId: "root" })).toBe("Root");
    expect(locationKey(inner)).toBe("root@3>root");
  });

  it("does not treat a branch with a longer id as inside a shorter one", () => {
    const short = { searchPath: [], branchId: "root.1" };
    const long = {
      searchPath: [{ branchId: "root.10", taskId: 2, kind: "all" as const }],
      branchId: "root",
    };
    expect(isInside(long, short)).toBe(false);
  });

  it("finds an outer value that the search has not copied in yet", () => {
    const machine = new Machine(parse(findExample("collectWaitForOuter").source));
    // Stop right after the outer branch binds x, before the search resumes.
    let event = machine.step();
    while (event && !(event.searchEvent === undefined && event.bound.some((v) => v.name === "x"))) {
      event = machine.step();
    }
    const snapshot = machine.snapshot();
    const outer = snapshot.branches[0];
    const search = outer?.searches?.[0];
    const inner = search?.snapshot.branches[0];
    const copy = inner?.bindings.find((binding) => binding.name === "x");
    if (!outer || !search || !copy || copy.outerId === undefined) {
      throw new Error("Expected an outer copy of x inside the search");
    }
    const searchPath = [{ branchId: outer.id, taskId: search.taskId, kind: search.kind }];
    expect(copy.binding).toBeNull();
    expect(outerValue(snapshot, searchPath, copy.outerId)).toBe("10");
    expect(enclosingBranch(snapshot, searchPath)?.status).toBe("running");
    expect(outerValue(snapshot, [], copy.outerId)).toBeNull();
  });
});
