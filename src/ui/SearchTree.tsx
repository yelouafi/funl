import { useId } from "react";
import type { BranchSnapshot, ChoiceStep } from "../machine.ts";
import { buildSearchTree } from "./buildSearchTree.ts";
import type { TreeNode } from "./buildSearchTree.ts";
import { BranchBadge, branchName } from "./branchLabels.tsx";
import { RuntimeText } from "./RuntimeText.tsx";
import type { SourceInteractions, SourceTarget } from "./sourceHighlight.ts";
import styles from "./App.module.css";

function leafSummary(
  branch: BranchSnapshot,
  nextBranchId: string | undefined,
): { readonly text: string; readonly runtime: boolean } {
  switch (branch.status) {
    case "succeeded":
      return { text: branch.output, runtime: true };
    case "failed":
    case "stuck":
      return { text: branch.diagnostic ?? "", runtime: true };
    case "running":
      return {
        text: branch.id === nextBranchId ? "Runs next" : "Waits its turn",
        runtime: false,
      };
  }
}

interface TreeProps extends SourceInteractions {
  readonly selectedId: string | undefined;
  readonly nextBranchId: string | undefined;
  readonly resultNumbers: ReadonlyMap<string, number>;
  readonly onSelect: (id: string) => void;
}

function sourceHandlers(target: SourceTarget | null, props: SourceInteractions) {
  return {
    onMouseEnter: () => props.onHoverSource(target),
    onMouseLeave: () => props.onHoverSource(null),
    onFocus: () => props.onFocusSource(target),
    onBlur: () => props.onFocusSource(null),
  };
}

function EdgeLabel({ choice }: { readonly choice: ChoiceStep | null }) {
  if (choice === null) return <span className={styles.treeEdge}>Root</span>;
  return (
    <code className={styles.treeEdge} title={choice.label}>
      <RuntimeText text={choice.label} />
    </code>
  );
}

function TreeItem({
  node,
  choice,
  props,
}: {
  readonly node: TreeNode;
  /** The alternative leading here; null for the search root. */
  readonly choice: ChoiceStep | null;
  readonly props: TreeProps;
}) {
  const alternative =
    choice === null ? "" : `Alternative ${choice.alternative + 1} of ${choice.count}`;
  if (node.kind === "leaf") {
    const branch = node.branch;
    const summary = leafSummary(branch, props.nextBranchId);
    const result = props.resultNumbers.get(branch.id);
    return (
      <li>
        <button
          type="button"
          className={styles.treeRow}
          data-status={branch.status}
          aria-pressed={branch.id === props.selectedId}
          aria-label={`Inspect branch ${branchName(branch.id)}`}
          onClick={() => props.onSelect(branch.id)}
          {...sourceHandlers(
            choice?.source
              ? {
                  kind: "range",
                  source: choice.source,
                  label: `${alternative} · ${branchName(branch.id)}`,
                  description: choice.label,
                }
              : null,
            props,
          )}
        >
          <EdgeLabel choice={choice} />
          <BranchBadge status={branch.status} />
          <span className={styles.treeSummary} title={summary.text}>
            {summary.runtime ? <RuntimeText text={summary.text} /> : summary.text}
          </span>
          {result !== undefined && (
            <span className={styles.treeResult} title={`Result ${result} in order`}>
              #{result}
            </span>
          )}
        </button>
      </li>
    );
  }
  return (
    <li>
      <div
        className={styles.treeRow}
        data-fork="true"
        tabIndex={0}
        {...sourceHandlers(
          {
            kind: "range",
            source: node.forkSource,
            label: `Fork · step ${node.step}`,
            description: `Fork into ${node.count} ordered alternatives.`,
          },
          props,
        )}
      >
        <EdgeLabel choice={choice} />
        <span className={styles.treeFork}>
          fork @{node.step} · {node.count} alternatives
        </span>
      </div>
      <ul className={styles.treeChildren}>
        {node.children.map((child) => (
          <TreeItem
            key={`${node.id}.${child.choice.alternative}`}
            node={child.node}
            choice={child.choice}
            props={props}
          />
        ))}
      </ul>
    </li>
  );
}

export function SearchTree({
  branches,
  ...props
}: Omit<TreeProps, "resultNumbers"> & { readonly branches: readonly BranchSnapshot[] }) {
  const headingId = useId();
  const root = buildSearchTree(branches);
  // Number successes in result order. Results only publish the completed prefix,
  // but a later success already has its position.
  const resultNumbers = new Map(
    branches
      .filter((branch) => branch.status === "succeeded")
      .map((branch, index) => [branch.id, index + 1]),
  );
  return (
    <section className={styles.branches} aria-labelledby={headingId}>
      <div className={styles.panelHeading}>
        <h2 id={headingId}>
          Search tree <span className={styles.count}>{branches.length}</span>
        </h2>
        <span className={styles.smallLabel}>Results in order ↓</span>
      </div>
      <div className={styles.treeScroll}>
        {root ? (
          <ul className={styles.tree}>
            <TreeItem node={root} choice={null} props={{ ...props, resultNumbers }} />
          </ul>
        ) : (
          <p className={styles.empty}>Loading…</p>
        )}
      </div>
    </section>
  );
}
