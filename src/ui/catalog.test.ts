import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { VERDICT_LIMITS, verdicts } from "../verdicts.ts";
import { declaredFunctions, verifyingMachine } from "../verify.ts";
import { catalog } from "./catalog.ts";

describe("teaching examples", () => {
  it.each(catalog)("$id matches its teaching notes within a small execution budget", (example) => {
    // Small enough to step through; recursive examples need the most, and
    // each parameter's MTup match and value (MFun's p), and the body's match
    // against the result (MFun's q), add steps to every call.
    const result = new Machine(parse(example.source)).run(500);
    expect(result.status).toBe(example.expectedStatus);
    expect(result.answers.map((answer) => answer.text)).toEqual(example.expectedAnswers);
    expect(result.snapshot.branches.length).toBeLessThanOrEqual(4);
  });

  // What each verification example is there to show: the row it opens on.
  const verified: Record<string, readonly string[]> = {
    verifySplit: ["sign: proved"],
    verifyCover: ["h: proved"],
    // A range written as a function term is a function too, and verified.
    verifyDischarged: [
      "g: stuck",
      "function at line 1: proved",
      "f: proved, relative to g, which may get stuck",
    ],
    verifyDeclared: ["g: proved", "function at line 1: proved", "f: proved"],
    verifyRecursion: ["f: proved"],
    verifyStuck: ["f: stuck"],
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
            `${verdict.name}: ${verdict.verdict}${verdict.relative === null ? "" : `, ${verdict.relative}`}`,
        ),
      ).toEqual(verified[example.id]);
      const only = declaredFunctions(program)[example.verifies ?? -1];
      if (only === undefined) throw new Error("The example names no declared function.");
      const machine = verifyingMachine(program, { ...VERDICT_LIMITS, only });
      const result = machine.run(300);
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
