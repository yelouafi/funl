import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { describe, expect, it } from "vite-plus/test";
import { infer } from "../infer.ts";
import type { BranchSnapshot, MachineSnapshot } from "../machine.ts";
import { parse } from "../parser.ts";
import { VERDICT_LIMITS } from "../verdicts.ts";
import { declaredFunctions, verifyingMachine } from "../verify.ts";
import { enclosingWorld } from "./branchLocation.ts";
import { buildSearchTree } from "./buildSearchTree.ts";
import { findExample } from "./catalog.ts";
import { RuntimeText } from "./RuntimeText.tsx";
import { SearchTree, levelDetails } from "./SearchTree.tsx";
import { droppedReason, pathCondition, splitLabel, worldBadge, worldsNote } from "./worlds.ts";

/** The finished verification of a catalog example's chosen function, as the debugger runs it. */
function verification(exampleId: string): {
  readonly snapshot: MachineSnapshot;
  readonly taskId: number;
  readonly worlds: readonly BranchSnapshot[];
} {
  const example = findExample(exampleId);
  const program = parse(example.source);
  const only = declaredFunctions(program)[example.verifies ?? -1];
  if (only === undefined) throw new Error("The example verifies no function.");
  const machine = verifyingMachine(program, infer(program), { ...VERDICT_LIMITS, only });
  const { snapshot } = machine.run(1_000);
  const search = snapshot.branches[0]?.searches?.find((item) => item.kind === "verify");
  if (search === undefined) throw new Error("Expected a verify search.");
  return { snapshot, taskId: search.taskId, worlds: search.snapshot.branches };
}

const standings = (worlds: readonly BranchSnapshot[]) =>
  worlds.map((world) => [world.id, worldBadge(world).label, pathCondition(world)]);

describe("a verification's worlds in the debugger", () => {
  it("labels each world with its path condition and how it stands", () => {
    expect(standings(verification("verifySplit").worlds)).toEqual([
      ["root.0.0", "Returns", "when x is an integer and 0 < x"],
      ["root.0.1", "Returns", "when x is an integer and x ≤ 0"],
      ["root.1", "Fails", "when x is not an integer"],
    ]);
  });

  it("tells a discharged world from one cut short, and gives its reason", () => {
    const { worlds } = verification("verifyDischarged");
    expect(standings(worlds)).toEqual([
      ["root.0.0", "Returns", "when x is an integer and 0 < x"],
      ["root.0.1", "Discharged", "when x is an integer and x ≤ 0"],
      ["root.1", "Fails", "when x is not an integer"],
    ]);
    const discharged = worlds[1];
    expect(discharged?.status).toBe("pruned");
    expect(discharged?.dropped).toBe("discharged");
    expect(droppedReason(discharged ?? { diagnostic: null })).toBe(
      "the range (r => n > 0; r) rejects this result.",
    );
    expect(worldsNote(worlds)).toBe("3 worlds · 1 discharged");
    expect(levelDetails(worlds, "verify").rootNote).toBe("3 worlds · 1 discharged");
    expect(levelDetails(worlds, "verify").resultTags.size).toBe(0);
  });

  it("tells an abandoned world, a stuck one and a violation apart", () => {
    expect(worldBadge({ status: "pruned", dropped: "abandoned" }).standing).toBe("abandoned");
    expect(worldBadge({ status: "pruned" }).label).toBe("Pruned");
    expect(worldBadge({ status: "error" }).label).toBe("Violates");
    expect(worldBadge({ status: "running" }).label).toBe("Open");
    const { worlds } = verification("verifyStuck");
    expect(standings(worlds)).toEqual([
      ["root.0", "Returns", "when x is an integer"],
      ["root.1", "Stuck", "when x is not an integer"],
    ]);
    expect(worldsNote(worlds)).toBe("2 worlds · 1 stuck");
    expect(
      worldsNote([
        { status: "error" },
        { status: "pruned", dropped: "abandoned" },
        { status: "succeeded" },
      ]),
    ).toBe("3 worlds · 1 violates · 1 abandoned");
    expect(worldsNote([{ status: "running" }])).toBe("1 world");
  });

  it("builds the tree of splits, each edge the assumption its copy makes", () => {
    const tree = buildSearchTree(verification("verifySplit").worlds);
    if (tree?.kind !== "fork") throw new Error("Expected the first split.");
    expect(
      tree.children.map((child) => [child.choice.assumption, splitLabel(child.choice)]),
    ).toEqual([
      [true, "x is an integer"],
      [true, "x is not an integer"],
    ]);
    const [integer, other] = tree.children;
    expect(other?.node.kind).toBe("leaf");
    if (integer?.node.kind !== "fork") throw new Error("Expected the second split.");
    expect(integer.node.children.map((child) => splitLabel(child.choice))).toEqual([
      "0 < x",
      "x ≤ 0",
    ]);
  });

  it("finds the world a branch runs in, through the searches between them", () => {
    const { snapshot, taskId, worlds } = verification("verifySplit");
    const verify = { branchId: "root", taskId, kind: "verify" as const };
    const world = worlds[1];
    const check = world?.searches?.[0];
    if (world === undefined || check === undefined) throw new Error("Expected the world's check.");
    const inner = { branchId: world.id, taskId: check.taskId, kind: check.kind };
    expect(
      enclosingWorld(snapshot, { searchPath: [verify, inner], branchId: "root" })?.assumptions,
    ).toEqual(["x is an integer", "x <= 0"]);
    expect(enclosingWorld(snapshot, { searchPath: [verify], branchId: world.id })?.id).toBe(
      world.id,
    );
    // The program's own branch is in no world.
    expect(enclosingWorld(snapshot, { searchPath: [], branchId: "root" })).toBeUndefined();
  });

  it("draws worlds, splits and the verified function's name in the tree", () => {
    const { snapshot } = verification("verifyDischarged");
    const markup = renderToStaticMarkup(
      createElement(SearchTree, {
        branches: snapshot.branches,
        selected: undefined,
        next: undefined,
        verifying: "f",
        onSelect: () => {},
        onHoverSource: () => {},
        onFocusSource: () => {},
      }),
    );
    expect(markup).toContain("verify f");
    expect(markup.replace(/<[^>]+>/g, "")).toContain("3 worlds · 1 discharged");
    expect(markup).toMatch(/split @\d+ · 2 worlds/);
    expect(markup).toContain('aria-label="Inspect world 0.1"');
    expect(markup).toContain('data-dropped="discharged"');
    expect(markup).toContain('data-world="discharged"');
    expect(markup).toContain('data-assumption="true"');
    // The range run on the unknown result is named as what it is.
    expect(markup).toContain(">range<");
  });

  it("draws a skolem as its own chip, apart from an unknown variable", () => {
    const markup = renderToStaticMarkup(
      createElement(RuntimeText, { text: "⟨g[x]⟩ + 1 must match ?y#3" }),
    );
    expect(markup).toContain('data-skolem="g[x]"');
    expect(markup).toContain('data-variable-name="y"');
    expect(markup).not.toContain("⟨");
  });
});
