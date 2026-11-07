import type { BranchSnapshot, ChoiceStep } from "../machine.ts";

/**
 * The machine keeps only leaf branches. Each leaf records the forks on its path,
 * so the tree is rebuilt from those paths. Leaves arrive in result order, which is
 * a depth-first, left-to-right walk of this tree. Forks are shown as the machine
 * performed them: `a | b | c` is `a | (b | c)`, a binary fork whose second child
 * forks again, possibly after other work.
 */
export type TreeNode =
  | { readonly kind: "leaf"; readonly branch: BranchSnapshot }
  | {
      readonly kind: "fork";
      readonly id: string;
      readonly step: number;
      readonly forkSource: ChoiceStep["forkSource"];
      readonly count: number;
      /** The fork whose alternative's work forked here; see ChoiceStep. */
      readonly within: number | null;
      readonly children: readonly { readonly choice: ChoiceStep; readonly node: TreeNode }[];
    };

function buildTree(leaves: readonly BranchSnapshot[], depth: number, id: string): TreeNode | null {
  const [first] = leaves;
  if (first === undefined) return null;
  const fork = first.choices[depth];
  if (fork === undefined) return { kind: "leaf", branch: first };
  const groups: { choice: ChoiceStep; leaves: BranchSnapshot[] }[] = [];
  for (const leaf of leaves) {
    const choice = leaf.choices[depth];
    if (choice === undefined) continue;
    const last = groups.at(-1);
    if (last?.choice.alternative === choice.alternative) last.leaves.push(leaf);
    else groups.push({ choice, leaves: [leaf] });
  }
  return {
    kind: "fork",
    id,
    step: fork.step,
    forkSource: fork.forkSource,
    count: fork.count,
    within: fork.within,
    children: groups.flatMap(({ choice, leaves: group }) => {
      const node = buildTree(group, depth + 1, `${id}.${choice.alternative}`);
      return node ? [{ choice, node }] : [];
    }),
  };
}

export function buildSearchTree(leaves: readonly BranchSnapshot[]): TreeNode | null {
  return buildTree(leaves, 0, "root");
}
