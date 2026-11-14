import { describe, expect, test } from "vite-plus/test";
import { runProgram } from "./runProgram.ts";
import { snippets } from "./snippets.ts";
import { filmPrograms } from "./MachineFilm.programs.ts";
import { worldsPrograms } from "./Worlds.programs.ts";
import { parse } from "../parser.ts";
import { verdicts } from "../verdicts.ts";
import { catalog } from "../ui/catalog.ts";

describe("guide snippets", () => {
  // The prose states each program's answers, so the machine must agree.
  for (const [id, snippet] of Object.entries(snippets)) {
    test(`${id} gives what the guide says`, () => {
      const outcome = runProgram(snippet.source, snippet);
      expect(outcome.rejection).toBeNull();
      expect(outcome.status).toBe(snippet.status);
      expect(outcome.answers).toEqual(snippet.answers);
      expect(outcome.diagnostics).toHaveLength(snippet.diagnostics);
      expect(outcome.inconclusive.map((function_) => function_.name)).toEqual(snippet.inconclusive);
    });
  }

  test("a function running can't decide is listed apart from the findings", () => {
    // The mode does not model the reference: not a diagnostic, and not
    // proved (f[()] waits for good).
    const outcome = runProgram("f := (x: any)<decides> => { var c := 0; x > 0; 1 }; f[1]");
    expect(outcome.diagnostics).toEqual([]);
    expect(outcome.inconclusive).toEqual([
      { name: "f", reasons: ["Verify does not model references yet."] },
    ]);
    expect(outcome.verified).toBe(true);
    // A function made only inside another one is not verified on its own.
    const nested = runProgram(
      "g := (u: int)<succeeds> => { h := (v: int)<succeeds> => v; h[u] }; 0",
    );
    expect(nested.inconclusive).toEqual([
      {
        name: "h",
        reasons: [
          "defined inside another function, and the run created no closure of it; not verified on its own",
        ],
      },
    ]);
  });

  test("a stuck example says whether it waits on an unknown or has no rule for a value", () => {
    // Part I's stuck program waits on an unknown nothing binds.
    expect(runProgram(snippets.stuck.source).stuckOn).toBeNull();
    // A tuple given to >= is not waiting for anything.
    expect(runProgram(snippets.verifyTypeStuck.source).stuckOn).toBe(">= only accepts integers.");
  });

  test("each line fits the example box without scrolling", () => {
    for (const snippet of Object.values(snippets)) {
      for (const line of snippet.source.split("\n")) expect(line.length).toBeLessThanOrEqual(66);
    }
  });

  test("each debugger link names a catalog example", () => {
    const ids = new Set<string>(catalog.map((example) => example.id));
    for (const snippet of Object.values(snippets)) {
      if (snippet.debug !== undefined) expect(ids.has(snippet.debug)).toBe(true);
    }
  });

  test("a rejected source reports where", () => {
    const outcome = runProgram("x := ;");
    expect(outcome.status).toBe("rejected");
    expect(outcome.rejection?.range).not.toBeNull();
  });

  test("the figures' programs parse", () => {
    for (const program of [...filmPrograms, ...worldsPrograms]) {
      expect(() => parse(program.source)).not.toThrow();
    }
  });

  // The worlds figure states a verdict per function, in source order.
  for (const program of worldsPrograms) {
    test(`the worlds figure's "${program.title}" has the verdicts it says`, () => {
      const found = verdicts(parse(program.source), { source: program.source });
      expect(found.functions.map((verdict) => verdict.verdict)).toEqual(program.verdicts);
      for (const line of program.source.split("\n")) expect(line.length).toBeLessThanOrEqual(66);
    });
  }
});
