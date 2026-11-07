import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { catalog } from "./catalog.ts";

describe("teaching examples", () => {
  it.each(catalog)("$id matches its teaching notes within a small execution budget", (example) => {
    // Small enough to step through; recursive examples need the most.
    const result = new Machine(parse(example.source)).run(150);
    expect(result.status).toBe(example.expectedStatus);
    expect(result.answers.map((answer) => answer.text)).toEqual(example.expectedAnswers);
    expect(result.snapshot.branches.length).toBeLessThanOrEqual(4);
  });
});
