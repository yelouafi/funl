import { describe, expect, it } from "vite-plus/test";
import { catalog } from "./catalog.ts";
import { matchingExamples } from "./ExamplePicker.tsx";

describe("example filter", () => {
  it("lists every example for an empty query", () => {
    expect(matchingExamples("  ")).toEqual(catalog);
  });

  it("matches every word across title, concept, description and group", () => {
    const ids = (query: string) => matchingExamples(query).map((example) => example.id);
    expect(ids("infinite")).toEqual(["infiniteFirst", "infiniteAll"]);
    expect(ids("RECURSIVE generator")).toEqual(["recursiveRange"]);
    expect(ids("conditionals wait")).toEqual(["conditionWaits"]);
    expect(ids("no such example")).toEqual([]);
  });
});
