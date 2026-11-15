import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { findExample } from "./catalog.ts";
import { levelDetails } from "./SearchTree.tsx";

function innerSearch(exampleId: string) {
  const snapshot = new Machine(parse(findExample(exampleId).source)).run().snapshot;
  const search = snapshot.branches[0]?.searches?.[0];
  if (!search) throw new Error("Expected a nested search");
  return search;
}

describe("search tree levels", () => {
  it("tags the alternative one commits to instead of numbering results", () => {
    const search = innerSearch("firstMatching");
    const details = levelDetails(search.snapshot.branches, search.kind);
    expect([...details.resultTags.entries()]).toEqual([
      ["root.1.0", { text: "chosen", title: "one returns this result" }],
    ]);
    expect(details.rootNote).toBe("picks 2");
  });

  it("marks later alternatives of one as blocked behind an unresolved one", () => {
    const search = innerSearch("firstStuck");
    const details = levelDetails(search.snapshot.branches, search.kind);
    expect([...details.behindEarlier]).toEqual(["root.1"]);
    expect(details.rootNote).toBeNull();
  });

  it("marks later alternatives of all as behind a stuck one", () => {
    const search = innerSearch("collectStuck");
    const details = levelDetails(search.snapshot.branches, search.kind);
    expect(search.snapshot.branches.map((branch) => branch.status)).toEqual(["succeeded", "stuck"]);
    expect(details.behindEarlier.size).toBe(0);
    // The program's own alternatives behind a stuck one never run either.
    const program = new Machine(parse("1 | (exists x { x + 1 }) | 42")).run().snapshot;
    expect([...levelDetails(program.branches, null).behindEarlier]).toEqual(["root.1.1"]);
  });

  it("keeps numbering all results in order", () => {
    const search = innerSearch("collectResults");
    const details = levelDetails(search.snapshot.branches, search.kind);
    expect([...details.resultTags.values()].map((tag) => tag.text)).toEqual(["#1", "#2"]);
    expect(details.rootNote).toBe("2 results");
    expect(details.behindEarlier.size).toBe(0);
  });

  it("shows which body an if runs once it has decided", () => {
    const found = innerSearch("conditionFinds");
    const decided = levelDetails(found.snapshot.branches, found.kind, true);
    expect(decided.resultTags.size).toBe(0);
    expect(decided.rootNote).toBe("→ then");
    // The condition already holds, but the if task has not been replaced yet.
    expect(levelDetails(found.snapshot.branches, found.kind, false).rootNote).toBeNull();
    const failed = innerSearch("conditionChoice");
    expect(levelDetails(failed.snapshot.branches, failed.kind).rootNote).toBe("→ else");
  });

  it("shows how many bodies a for runs once it has decided", () => {
    const search = innerSearch("forFilter");
    const details = levelDetails(search.snapshot.branches, search.kind);
    expect(details.resultTags.size).toBe(0);
    expect(details.rootNote).toBe("→ body ×2");
    expect(levelDetails(search.snapshot.branches, search.kind, false).rootNote).toBeNull();
  });
});
