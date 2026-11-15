import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { buildSearchTree } from "./buildSearchTree.ts";
import type { TreeNode } from "./buildSearchTree.ts";

/** A compact outline: `label: status` for leaves, `label @step [children]` for forks. */
function outline(node: TreeNode | null, label = "root"): unknown {
  if (node === null) return null;
  if (node.kind === "leaf") return `${label}: ${node.branch.status}`;
  return {
    [`${label} @${node.step}`]: node.children.map((child) =>
      outline(child.node, child.choice.label),
    ),
  };
}

function treeOf(source: string): unknown {
  return outline(buildSearchTree(new Machine(parse(source)).run().snapshot.branches));
}

describe("search tree", () => {
  it("is a single root leaf without choices", () => {
    expect(treeOf("1 + 2")).toBe("root: succeeded");
  });

  it("shows a three-way choice as the machine's nested binary forks", () => {
    expect(
      treeOf(`exists x, y, total {
        total = x + y; total = 12;
        (x, y) = ((1, 10) | (2, 10) | (2, 20));
        (x, y, total) }`),
    ).toEqual({
      "root @25": [
        "(1, 10): failed",
        { "((2, 10) | (2, 20)) @56": ["(2, 10): succeeded", "(2, 20): failed"] },
      ],
    });
  });

  it("keeps sibling subtrees that fork at different steps distinct", () => {
    expect(treeOf("x := (1 | 2); y := (10 | 20); (x, y)")).toEqual({
      "root @5": [
        { "1 @13": ["10: succeeded", "20: succeeded"] },
        { "2 @33": ["10: succeeded", "20: succeeded"] },
      ],
    });
  });

  it("labels tuple lookup alternatives by their index constraint", () => {
    expect(treeOf("exists i { 10 = (10, 20, 10)[i]; i }")).toEqual({
      "root @6": ["?i#1 = 0: succeeded", "?i#1 = 1: failed", "?i#1 = 2: succeeded"],
    });
  });

  it("follows a partially explored search", () => {
    const machine = new Machine(parse("x := (1 | 2); y := (10 | 20); (x, y)"));
    machine.run(14);
    expect(outline(buildSearchTree(machine.snapshot().branches))).toEqual({
      "root @5": [{ "1 @13": ["10: running", "20: running"] }, "2: running"],
    });
  });
});
