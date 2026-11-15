import { describe, expect, it } from "vite-plus/test";
import { Machine } from "./machine.ts";
import { examples } from "./examples.ts";
import { parse } from "./parser.ts";
import type { SourceRange } from "./source.ts";
import { findExample } from "./ui/catalog.ts";

function text(source: string, range: SourceRange | null | undefined): string | null {
  return range ? source.slice(range.start, range.end) : null;
}

describe("execution source origins", () => {
  it("retains the addition's origin through suspension, branch copying, resumption and failure", () => {
    const source = findExample("constrainedSum").source;
    const machine = new Machine(parse(source));
    const suspended = machine.run(7);
    expect(text(source, suspended.events.at(-1)?.source)).toBe("x + y");
    expect(text(source, suspended.snapshot.branches[0]?.work[0]?.source)).toBe("x + y");
    const forked = machine.run(18);
    expect(forked.events.at(-1)?.kind).toBe("fork");
    for (const branch of forked.snapshot.branches) {
      expect(text(source, branch.work[0]?.source)).toBe("x + y");
      expect(branch.work[0]?.waiting).not.toBeNull();
      expect(branch.lastStep).toEqual(forked.events.at(-1));
    }
    const rest = machine.run();
    const resumed = rest.events.filter(
      (event) => event.resumed && event.operation === "arithmetic",
    );
    expect(resumed).toHaveLength(3);
    expect(resumed.map((event) => text(source, event.source))).toEqual(["x + y", "x + y", "x + y"]);
    expect(
      rest.events
        .filter((event) => event.kind === "failed")
        .map((event) => text(source, event.source)),
    ).toEqual(["x + y", "x + y"]);
    expect(text(source, rest.snapshot.branches[0]?.lastStep?.source)).toBe("x + y");
    // Later work in other branches must not overwrite this earlier branch's last step.
    expect(rest.snapshot.branches[0]?.lastStep?.step).toBe(54);
    expect(rest.snapshot.branches[2]?.lastStep?.step).toBe(130);
  });

  it("switches to each chosen alternative's own source while retaining inherited work", () => {
    const source = "x := (1 | 2); x";
    const machine = new Machine(parse(source));
    for (let step = 0; step < 20; step++) {
      const event = machine.step();
      if (event?.kind !== "fork") continue;
      expect(text(source, event.source)).toBe("(1 | 2)");
      const branches = machine.snapshot().branches;
      expect(branches.map((branch) => text(source, branch.work[0]?.source))).toEqual(["1", "2"]);
      expect(branches.map((branch) => text(source, branch.work[1]?.source))).toEqual([
        "x := (1 | 2)",
        "x := (1 | 2)",
      ]);
      expect(branches.map((branch) => branch.lastStep)).toEqual([event, event]);
      return;
    }
    throw new Error("Expected a fork");
  });

  it("maps generated tuple-index alternatives to the indexing expression", () => {
    const source = findExample("reverseIndex").source;
    const events = new Machine(parse(source)).run().events;
    const fork = events.find((event) => event.kind === "fork");
    expect(text(source, fork?.source)).toBe("(10, 20, 10)[i]");
    expect(
      events.filter((event) => event.kind === "failed").map((event) => text(source, event.source)),
    ).toEqual(["(10, 20, 10)[i]"]);
  });

  it("distinguishes the call site from the entered function body", () => {
    const source = "f := ((x: any) => x + 1); f[2]";
    const events = new Machine(parse(source)).run().events;
    const enter = events.find((event) => event.operation === "apply");
    expect(text(source, enter?.source)).toBe("f[2]");
    if (!enter) throw new Error("Expected application");
    // Bind the parameter at the call site, then evaluate at the definition site.
    expect(text(source, events.find((event) => event.step === enter.step + 1)?.source)).toBe(
      "f[2]",
    );
    // The body starts with the parameter's match, x = any[x'], at `x: any`.
    expect(text(source, events.find((event) => event.step === enter.step + 2)?.source)).toBe(
      "x: any) => x + 1",
    );
    const arithmetic = events.find((event) => event.operation === "arithmetic");
    expect(text(source, arithmetic?.source)).toBe("x + 1");
  });

  it("does not invent locations for branch-wide events or manual ASTs", () => {
    const complete = new Machine(parse("1")).run();
    const stuck = new Machine(parse("exists x { x + 1 }")).run();
    for (const result of [complete, stuck]) {
      expect(result.events.at(-1)?.source).toBeNull();
      expect(result.snapshot.branches[0]?.lastStep).toEqual(result.events.at(-1));
    }
    const manual = new Machine(examples.constrainedSum).run();
    expect(manual.events.every((event) => event.source === null)).toBe(true);
    expect(
      manual.snapshot.branches
        .flatMap((branch) => branch.work)
        .every((task) => task.source === null),
    ).toBe(true);
  });
});
