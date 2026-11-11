import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { VERDICT_LIMITS, verdicts } from "../verdicts.ts";
import { declaredFunctions, verifyingMachine } from "../verify.ts";
import { infer } from "../infer.ts";
import { catalog } from "./catalog.ts";

describe("teaching examples", () => {
  it.each(catalog)("$id matches its teaching notes within a small execution budget", (example) => {
    // Small enough to step through; recursive examples need the most.
    const result = new Machine(parse(example.source)).run(150);
    expect(result.status).toBe(example.expectedStatus);
    expect(result.answers.map((answer) => answer.text)).toEqual(example.expectedAnswers);
    expect(result.snapshot.branches.length).toBeLessThanOrEqual(4);
  });

  // What each verification example is there to show: the row it opens on.
  const verified: Record<string, readonly string[]> = {
    verifySplit: ["sign: proved via machine"],
    verifyCover: ["h: proved via machine"],
    verifyDischarged: [
      "g: violated via machine",
      "f: proved via machine, relative to g, which may fail",
    ],
    verifyDeclared: ["g: proved via machine", "f: proved via machine"],
    verifyRecursion: ["f: proved via machine"],
    verifyStuck: ["f: stuck via machine"],
  };
  const verifying = catalog.filter((example) => example.verifies !== undefined);

  it("has the verification examples it lists", () => {
    expect(verifying.map((example) => example.id)).toEqual(Object.keys(verified));
  });

  it.each(verifying)(
    "$id shows its verdicts and a verification small enough to step",
    (example) => {
      const program = parse(example.source);
      const found = verdicts(program, { source: example.source });
      expect(
        found.functions.map(
          (verdict) =>
            `${verdict.name}: ${verdict.verdict} via ${verdict.via}${verdict.relative === null ? "" : `, ${verdict.relative}`}`,
        ),
      ).toEqual(verified[example.id]);
      const only = declaredFunctions(program)[example.verifies ?? -1];
      if (only === undefined) throw new Error("The example names no declared function.");
      const machine = verifyingMachine(program, infer(program), { ...VERDICT_LIMITS, only });
      const result = machine.run(200);
      // The program gives what it gives without the verification beside it.
      expect(result.status).toBe(example.expectedStatus);
      expect(result.answers.map((answer) => answer.text)).toEqual(example.expectedAnswers);
      const [verification, ...others] = machine.verifications();
      expect(others).toEqual([]);
      expect(verification?.lambda).toBe(only);
      expect(verification?.worlds.length).toBeLessThanOrEqual(5);
      // No budget cut it: what the reader steps is what the verdict was read from.
      expect(verification?.worlds.some((world) => world.dropped === "abandoned")).toBe(false);
    },
  );
});
