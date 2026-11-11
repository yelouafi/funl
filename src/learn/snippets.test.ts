import { describe, expect, test } from "vite-plus/test";
import { runProgram } from "./runProgram.ts";
import { snippets } from "./snippets.ts";
import { filmPrograms } from "./MachineFilm.programs.ts";
import { worldsPrograms } from "./Worlds.programs.ts";
import { xrayPrograms } from "./XRay.programs.ts";
import { parse } from "../parser.ts";
import { verdicts } from "../verdicts.ts";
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
    for (const program of [...filmPrograms, ...xrayPrograms, ...worldsPrograms]) {
      expect(() => parse(program.source)).not.toThrow();
    }
  });

  // The worlds figure states a verdict per declared function, in source order.
  for (const program of worldsPrograms) {
    test(`the worlds figure's "${program.title}" has the verdicts it says`, () => {
      const found = verdicts(parse(program.source), { source: program.source });
      expect(found.functions.map((verdict) => verdict.verdict)).toEqual(program.verdicts);
      for (const line of program.source.split("\n")) expect(line.length).toBeLessThanOrEqual(66);
    });
  }
});
