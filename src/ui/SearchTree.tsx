import { useEffect, useId, useRef } from "react";
import type { BranchSnapshot, ChoiceStep } from "../machine.ts";
import { buildSearchTree } from "./buildSearchTree.ts";
import type { TreeNode } from "./buildSearchTree.ts";
import { BranchBadge, branchName } from "./branchLabels.tsx";
import { RuntimeText } from "./RuntimeText.tsx";
import type { SourceInteractions, SourceTarget } from "./sourceHighlight.ts";
import { isInside, locationKey } from "./branchLocation.ts";
import type { BranchLocation, SearchSegment } from "./branchLocation.ts";
import styles from "./App.module.css";

function leafSummary(
  branch: BranchSnapshot,
  location: BranchLocation,
  next: BranchLocation | undefined,
): { readonly text: string; readonly runtime: boolean } {
  switch (branch.status) {
    case "succeeded":
      return { text: branch.output, runtime: true };
    case "failed":
    case "stuck":
      return { text: branch.diagnostic ?? "", runtime: true };
    case "running":
      if (next && locationKey(next) === locationKey(location)) {
        return { text: "Runs next", runtime: false };
      }
      // The branch's own next task is an `all` whose search runs next.
      if (next && isInside(next, location)) return { text: "Searching", runtime: false };
      return { text: "Waits its turn", runtime: false };
  }
}

/** An open branch's result once any of it is known, e.g. `11` or `(1, y)`. */
function partialResult(branch: BranchSnapshot): string | null {
  // A bare unknown (the internal result cell, or a variable it is linked to) says nothing yet.
  if (branch.status !== "running" || branch.output.startsWith("?")) return null;
  return branch.output;
}

interface TreeProps extends SourceInteractions {
  readonly selected: BranchLocation | undefined;
  readonly next: BranchLocation | undefined;
  readonly onSelect: (location: BranchLocation) => void;
}

/** What differs between the top-level search and an `all` nested in a branch. */
interface Level {
  readonly searchPath: readonly SearchSegment[];
  readonly resultNumbers: ReadonlyMap<string, number>;
  /** How the search root is named: the program, or the `all` itself. */
  readonly rootLabel: string;
  readonly rootNote: string | null;
  /** Inside a search whose enclosing branch can still run and supply new input. */
  readonly enclosingRunning: boolean;
}

function resultNumbers(branches: readonly BranchSnapshot[]): ReadonlyMap<string, number> {
  // Number successes in result order. Results only publish the completed prefix,
  // but a later success already has its position.
  return new Map(
    branches
      .filter((branch) => branch.status === "succeeded")
      .map((branch, index) => [branch.id, index + 1]),
  );
}

function searchNote(branches: readonly BranchSnapshot[], enclosingRunning: boolean): string {
  const status = branches.some((branch) => branch.status === "running")
    ? "searching"
    : branches.some((branch) => branch.status === "stuck")
      ? enclosingRunning
        ? "waiting for outer input"
        : "stuck"
      : "complete";
  const count = branches.filter((branch) => branch.status === "succeeded").length;
  return `${status} · ${count} ${count === 1 ? "result" : "results"}`;
}

function sourceHandlers(target: SourceTarget | null, props: SourceInteractions) {
  return {
    onMouseEnter: () => props.onHoverSource(target),
    onMouseLeave: () => props.onHoverSource(null),
    onFocus: () => props.onFocusSource(target),
    onBlur: () => props.onFocusSource(null),
  };
}

function EdgeLabel({
  choice,
  level,
}: {
  readonly choice: ChoiceStep | null;
  readonly level: Level;
}) {
  if (choice === null) {
    return (
      <>
        <span className={styles.treeEdge}>{level.rootLabel}</span>
        {level.rootNote && <span className={styles.treeNote}>{level.rootNote}</span>}
      </>
    );
  }
  return (
    <code className={styles.treeEdge} title={choice.label}>
      <RuntimeText text={choice.label} />
    </code>
  );
}

/** A search's tree, rooted under the branch that runs it (or at the top level). */
function SearchLevel({
  branches,
  level,
  props,
}: {
  readonly branches: readonly BranchSnapshot[];
  readonly level: Level;
  readonly props: TreeProps;
}) {
  const root = buildSearchTree(branches);
  return root ? <TreeItem node={root} choice={null} level={level} props={props} /> : null;
}

function TreeItem({
  node,
  choice,
  level,
  props,
}: {
  readonly node: TreeNode;
  /** The alternative leading here; null for the search root. */
  readonly choice: ChoiceStep | null;
  readonly level: Level;
  readonly props: TreeProps;
}) {
  const alternative =
    choice === null ? "" : `Alternative ${choice.alternative + 1} of ${choice.count}`;
  if (node.kind === "leaf") {
    const branch = node.branch;
    const location = { searchPath: level.searchPath, branchId: branch.id };
    const summary = leafSummary(branch, location, props.next);
    const result = level.resultNumbers.get(branch.id);
    const partial = partialResult(branch);
    return (
      <li>
        <button
          type="button"
          className={styles.treeRow}
          data-status={branch.status}
          aria-pressed={
            props.selected !== undefined && locationKey(props.selected) === locationKey(location)
          }
          aria-label={`Inspect branch ${branchName(branch.id)}`}
          onClick={() => props.onSelect(location)}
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
          <EdgeLabel choice={choice} level={level} />
          <BranchBadge status={branch.status} waitingForOuter={level.enclosingRunning} />
          <span className={styles.treeSummary} title={summary.text}>
            {summary.runtime ? <RuntimeText text={summary.text} /> : summary.text}
            {partial !== null && (
              <span
                className={styles.treePartial}
                title="The branch's result so far; it succeeds once no work remains"
              >
                {" "}
                <RuntimeText text={`→ ${partial}`} />
              </span>
            )}
          </span>
          {result !== undefined && (
            <span className={styles.treeResult} title={`Result ${result} in order`}>
              #{result}
            </span>
          )}
        </button>
        {branch.searches && branch.searches.length > 0 && (
          <ul className={styles.treeChildren} data-search="true">
            {branch.searches.map((search) => (
              <SearchLevel
                key={search.taskId}
                branches={search.snapshot.branches}
                level={{
                  searchPath: [...level.searchPath, { branchId: branch.id, taskId: search.taskId }],
                  resultNumbers: resultNumbers(search.snapshot.branches),
                  rootLabel: "all",
                  rootNote: searchNote(search.snapshot.branches, branch.status === "running"),
                  enclosingRunning: branch.status === "running",
                }}
                props={props}
              />
            ))}
          </ul>
        )}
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
        <EdgeLabel choice={choice} level={level} />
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
            level={level}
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
}: TreeProps & { readonly branches: readonly BranchSnapshot[] }) {
  const headingId = useId();
  const scrollRef = useRef<HTMLDivElement>(null);
  const selectedKey = props.selected ? locationKey(props.selected) : null;
  // Keep the inspected branch in view as Step follows execution into searches.
  useEffect(() => {
    if (selectedKey === null) return;
    scrollRef.current?.querySelector('[aria-pressed="true"]')?.scrollIntoView({ block: "nearest" });
  }, [selectedKey]);
  return (
    <section className={styles.branches} aria-labelledby={headingId}>
      <div className={styles.panelHeading}>
        <h2 id={headingId}>
          Search tree <span className={styles.count}>{branches.length}</span>
        </h2>
        <span className={styles.smallLabel}>Results in order ↓</span>
      </div>
      <div className={styles.treeScroll} ref={scrollRef}>
        {branches.length > 0 ? (
          <ul className={styles.tree}>
            <SearchLevel
              branches={branches}
              level={{
                searchPath: [],
                resultNumbers: resultNumbers(branches),
                rootLabel: "Root",
                rootNote: null,
                enclosingRunning: false,
              }}
              props={props}
            />
          </ul>
        ) : (
          <p className={styles.empty}>Loading…</p>
        )}
      </div>
    </section>
  );
}
