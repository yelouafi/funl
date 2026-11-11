import { describe, expect, test } from "vite-plus/test";
import { runProgram } from "./runProgram.ts";
import { snippets } from "./snippets.ts";
import { filmPrograms } from "./MachineFilm.programs.ts";
import { xrayPrograms } from "./XRay.programs.ts";
import { parse } from "../parser.ts";
import { catalog } from "../ui/catalog.ts";

describe("guide snippets", () => {
  // The prose states each program's answers, so the machine must agree.
  for (const [id, snippet] of Object.entries(snippets)) {
    test(`${id} gives what the guide says`, () => {
      const outcome = runProgram(snippet.source);
      expect(outcome.rejection).toBeNull();
      expect(outcome.status).toBe(snippet.status);
      expect(outcome.answers).toEqual(snippet.answers);
      expect(outcome.diagnostics).toHaveLength(snippet.diagnostics);
    });
  }

  test("a function with no finding and no proof is listed apart from the findings", () => {
    // The mode does not model the reference, and the analysis finds nothing:
    // not a diagnostic, and not proved (f[()] waits for good).
    const outcome = runProgram("f := (x)<decides> => { var c := 0; x > 0; 1 }; f[1]");
    expect(outcome.diagnostics).toEqual([]);
    expect(outcome.unchecked).toEqual([
      { name: "f", reasons: ["Verify does not model references yet."], analysed: true },
    ]);
    expect(outcome.verified).toBe(true);
    // Neither verifier looked: still listed, as having no verdict.
    const nested = runProgram(
      "g := (u: int)<succeeds> => { h := (v: int)<succeeds> => v; h[u] }; 0",
    );
    expect(nested.unchecked).toMatchObject([{ name: "h", analysed: false }]);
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
    for (const program of [...filmPrograms, ...xrayPrograms]) {
      expect(() => parse(program.source)).not.toThrow();
    }
  });
});
