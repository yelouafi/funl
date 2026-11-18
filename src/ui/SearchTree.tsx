import { useEffect, useId, useRef } from "react";
import type { ReactNode } from "react";
import type { BranchSnapshot, ChoiceStep } from "../machine.ts";
import { searchesCondition } from "../runtime.ts";
import type { SearchKind } from "../runtime.ts";
import { buildSearchTree } from "./buildSearchTree.ts";
import type { TreeNode } from "./buildSearchTree.ts";
import { BranchBadge, CallFrame, branchName } from "./branchLabels.tsx";
import { RuntimeText } from "./RuntimeText.tsx";
import type { SourceInteractions, SourceTarget } from "./sourceHighlight.ts";
import { isInside, locationKey } from "./branchLocation.ts";
import type { BranchLocation, SearchSegment } from "./branchLocation.ts";
import {
  NO_ASSUMPTIONS,
  OPEN_WORLD_WAITS,
  droppedReason,
  pathCondition,
  splitLabel,
  worldsNote,
} from "./worlds.ts";
import styles from "./App.module.css";

function leafSummary(
  branch: BranchSnapshot,
  location: BranchLocation,
  level: Level,
  next: BranchLocation | undefined,
): { readonly text: string; readonly runtime: boolean } {
  switch (branch.status) {
    case "succeeded":
      // A condition's value (4 for `x > 1`) is not a result; its badge says it holds.
      return { text: level.condition ? "" : branch.output, runtime: true };
    case "pruned":
      // A dropped world says why: its range rejected it, or a budget ran out.
      if (branch.dropped !== undefined) return { text: droppedReason(branch), runtime: true };
      // Fork children inherit the fork event, so a branch that ran has its own last step.
      return {
        text: branch.lastStep?.branchId === branch.id ? "cut short" : "never ran",
        runtime: false,
      };
    case "failed":
    case "error":
      return { text: branch.diagnostic ?? "", runtime: true };
    case "stuck":
      return { text: blockedOn(branch), runtime: false };
    case "running":
      if (next && locationKey(next) === locationKey(location)) {
        return { text: "Runs next", runtime: false };
      }
      // The branch's own next task is an `all` whose search runs next.
      if (next && isInside(next, location)) return { text: "Searching", runtime: false };
      // No search runs a later alternative while an earlier one is unresolved.
      if (level.behindEarlier.has(branch.id)) {
        return { text: "behind an earlier alternative", runtime: false };
      }
      // Worlds are not alternatives taking turns: each is run to its end, in order.
      return { text: level.worlds ? OPEN_WORLD_WAITS : "Waits its turn", runtime: false };
  }
}

/**
 * What a stuck branch waits for, by variable name, like `waits on x`: shorter
 * and more specific than the machine's generic diagnostic, which the inspector
 * still shows.
 */
function blockedOn(branch: BranchSnapshot): string {
  const names = new Map(branch.bindings.map((binding) => [binding.id, binding.name]));
  const waitedOn = new Set(
    branch.work.flatMap((task) => task.waiting?.variables ?? []).map((id) => names.get(id)),
  );
  const shown = [...waitedOn].filter(
    (name): name is string => name !== undefined && !name.startsWith("$"),
  );
  if (shown.length > 0) return `waits on ${shown.join(", ")}`;
  if (waitedOn.size > 0) return "waits on an intermediate value";
  // A task waiting on its own nested search names no variables.
  const search = branch.searches?.find((item) =>
    branch.work.some((task) => task.id === item.taskId && task.waiting !== null),
  );
  return search ? `waits on its ${search.kind} search` : "blocked";
}

/** An open branch's result once any of it is known, e.g. `11` or `(1, y)`. */
function partialResult(branch: BranchSnapshot, level: Level): string | null {
  // A bare unknown (the internal result cell, or a variable it is linked to) says nothing yet.
  if (level.condition || branch.status !== "running" || branch.output.startsWith("?")) return null;
  return branch.output;
}

interface TreeProps extends SourceInteractions {
  /** The function whose verification the machine runs, to name its verify searches. */
  readonly verifying?: string | null;
  readonly selected: BranchLocation | undefined;
  readonly next: BranchLocation | undefined;
  readonly onSelect: (location: BranchLocation) => void;
}

/** What differs between the top-level search and a search nested in a branch. */
interface Level {
  readonly searchPath: readonly SearchSegment[];
  /** `#1`, `#2`… in result order, or `chosen` for the alternative one commits to. */
  readonly resultTags: ReadonlyMap<string, { readonly text: string; readonly title: string }>;
  /** Open alternatives that cannot run before an earlier, waiting one resolves. */
  readonly behindEarlier: ReadonlySet<string>;
  /** How the search root is named: the program, or the `all` itself. */
  readonly rootLabel: string;
  /** The function call that started a nested search, like `fact(2)`. */
  readonly rootFrame: string | null;
  /** Shown beside the root label, such as the result count of a forked search. */
  readonly rootNote: string | null;
  /** Inside a search whose enclosing branch can still run and supply new input. */
  readonly enclosingRunning: boolean;
  /** The search is an if's condition: its branches hold or fail. */
  readonly condition: boolean;
  /** The search is a verification: its branches are worlds. */
  readonly worlds: boolean;
  /** The search runs a for's body once per item kind, inside a verification: its branches are those rounds. */
  readonly kindRounds: boolean;
}

/**
 * Per-search details. all numbers its successes in result order (results only
 * publish the completed prefix, but a later success already has its position).
 * one returns the first alternative that has not failed or been pruned, once it
 * succeeds; it never runs the alternatives after that one first. An if searches
 * its condition the same way: the first success selects then, and a condition
 * with no success selects else. Which body runs is shown only once the if has
 * `decided`, i.e. its task has been replaced by that body. A for runs its body
 * for every holding alternative, in tree order.
 */
export function levelDetails(
  branches: readonly BranchSnapshot[],
  kind: SearchKind | null,
  decided = true,
): Pick<Level, "resultTags" | "behindEarlier" | "rootNote"> {
  if (kind === "one" || kind === "if") {
    const first = branches.find(
      (branch) => branch.status !== "failed" && branch.status !== "pruned",
    );
    const chosen = first?.status === "succeeded" ? first : undefined;
    // A condition branch's own badge says it holds; one tags the value it returns.
    const tag = kind === "one" ? { text: "chosen", title: "one returns this result" } : null;
    const decision = kind === "if" && decided ? (chosen ? "→ then" : "→ else") : null;
    return {
      resultTags: new Map(chosen && tag ? [[chosen.id, tag]] : []),
      behindEarlier: new Set(
        branches
          .filter((branch) => branch !== first && branch.status === "running")
          .map((branch) => branch.id),
      ),
      rootNote: kind === "if" ? decision : chosen ? `picks ${chosen.output}` : null,
    };
  }
  if (kind === "verify") {
    // Worlds are not results: each is the function on some of its arguments.
    return { resultTags: new Map(), behindEarlier: new Set(), rootNote: worldsNote(branches) };
  }
  const successes = branches.filter((branch) => branch.status === "succeeded");
  if (kind === "assume") {
    // A declared range run on an unknown result: it accepts it, or the world is discharged.
    return {
      resultTags: new Map(),
      behindEarlier: new Set(),
      rootNote: decided ? (successes.length > 0 ? "accepts" : "rejects") : null,
    };
  }
  if (kind === "each") {
    // One round per kind of item, each on its own: no order, no results of
    // the program. A round may fork, or split in cases: it holds where any
    // of its branches does.
    const round = (branch: BranchSnapshot) => branch.choices[0]?.alternative;
    const kinds = new Set(branches.map(round)).size;
    const holding = new Set(successes.map(round)).size;
    return {
      resultTags: new Map(),
      behindEarlier: new Set(),
      rootNote: decided ? `holds for ${holding} of ${kinds} kinds` : null,
    };
  }
  if (kind === "for") {
    // Holds badges suffice: numbering them would read like the program's results.
    return {
      resultTags: new Map(),
      behindEarlier: new Set(),
      rootNote: decided ? (successes.length === 0 ? "→ ()" : `→ body ×${successes.length}`) : null,
    };
  }
  // all, check and the program run head-first: past a stuck or broken
  // alternative, the later ones do not run.
  const first = branches.find(
    (branch) =>
      branch.status !== "succeeded" && branch.status !== "failed" && branch.status !== "pruned",
  );
  const held = first !== undefined && first.status !== "running";
  return {
    resultTags: new Map(
      successes.map((branch, index) => [
        branch.id,
        { text: `#${index + 1}`, title: `Result ${index + 1} in order` },
      ]),
    ),
    behindEarlier: new Set(
      held
        ? branches.filter((branch) => branch.status === "running").map((branch) => branch.id)
        : [],
    ),
    // A single branch's badge already says it all.
    rootNote:
      kind === "all" && branches.length > 1
        ? `${successes.length} ${successes.length === 1 ? "result" : "results"}`
        : null,
  };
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
        {level.rootFrame !== null && <CallFrame frame={level.rootFrame} />}
        {level.rootNote && (
          <span className={styles.treeNote}>
            <RuntimeText text={level.rootNote} />
          </span>
        )}
      </>
    );
  }
  if (choice.roundCase === true) {
    // A case of a round: how a call went there, in the one shared world.
    return (
      <span
        className={styles.treeEdge}
        data-round-case="true"
        title={`This case of the round: ${splitLabel(choice)}`}
      >
        {splitLabel(choice)}
      </span>
    );
  }
  if (choice.assumption === true) {
    // A world's split: the edge is what this copy assumes, not code it runs.
    return (
      <span
        className={styles.treeEdge}
        data-assumption="true"
        title={`This world assumes ${splitLabel(choice)}`}
      >
        {splitLabel(choice)}
      </span>
    );
  }
  return (
    <code className={styles.treeEdge} title={choice.label}>
      <RuntimeText text={choice.label} />
    </code>
  );
}

/**
 * The branch's name, as the inspector header and trace show it. Rows are
 * labelled by their alternative's code, which does not say which branch it is.
 * A search's own root is labelled by the search itself.
 */
function BranchNumber({ id }: { readonly id: string }) {
  if (id === "root") return null;
  return <span className={styles.treeBranchId}>{branchName(id)}</span>;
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
  return root ? (
    <TreeItem node={root} choice={null} level={level} props={props} drawn={new Set()} />
  ) : null;
}

type Search = NonNullable<BranchSnapshot["searches"]>[number];

/** The leaf a fork's first alternative leads to: the copy a hoisted search is shown from. */
function firstLeaf(node: TreeNode): BranchSnapshot | null {
  if (node.kind === "leaf") return node.branch;
  const [first] = node.children;
  return first ? firstLeaf(first.node) : null;
}

/**
 * Searches decided before a fork are inherited unchanged by every alternative,
 * so they are drawn once, under the fork, rather than under each alternative.
 */
function decidedBefore(node: ForkNode, drawn: ReadonlySet<number>) {
  const leaf = firstLeaf(node);
  const searches = (leaf?.searches ?? []).filter(
    (search) =>
      !drawn.has(search.taskId) && search.decidedAt !== null && search.decidedAt < node.step,
  );
  return { leaf, searches };
}

function withDrawn(drawn: ReadonlySet<number>, searches: readonly Search[]): ReadonlySet<number> {
  return searches.length === 0
    ? drawn
    : new Set([...drawn, ...searches.map((search) => search.taskId)]);
}

/**
 * The nested searches a branch runs, each as its own level under the branch's
 * row. `ownerId` names the branch that ran them: a fork's id for searches
 * decided before it, which `branch`, a leaf under that fork, inherited.
 */
function BranchSearches({
  branch,
  ownerId,
  searches,
  level,
  props,
}: {
  readonly branch: BranchSnapshot;
  readonly ownerId: string;
  readonly searches: readonly Search[];
  readonly level: Level;
  readonly props: TreeProps;
}) {
  if (searches.length === 0) return null;
  return (
    <ul className={styles.treeChildren} data-search="true">
      {searches.map((search) => (
        <SearchLevel
          key={search.taskId}
          branches={search.snapshot.branches}
          level={{
            searchPath: [
              ...level.searchPath,
              { branchId: ownerId, taskId: search.taskId, kind: search.kind },
            ],
            ...levelDetails(search.snapshot.branches, search.kind, search.decidedAt !== null),
            rootLabel: searchLabel(search.kind, props.verifying ?? null),
            rootFrame: search.frame,
            enclosingRunning: branch.status === "running",
            condition: searchesCondition(search.kind),
            worlds: search.kind === "verify",
            kindRounds: search.kind === "each",
          }}
          props={props}
        />
      ))}
    </ul>
  );
}

/** How a nested search's root is named: its kind, and for a verification its function. */
function searchLabel(kind: SearchKind, verifying: string | null): string {
  if (kind === "verify") return verifying === null ? "verify" : `verify ${verifying}`;
  // The search that runs a for's body once per item kind, inside a verification.
  if (kind === "each") return "for · per kind";
  // The search that runs a declared range on the unknown result of a call.
  return kind === "assume" ? "range" : kind;
}

function TreeItem({
  node,
  choice,
  level,
  props,
  drawn,
}: {
  readonly node: TreeNode;
  /** The alternative leading here; null for the search root. */
  readonly choice: ChoiceStep | null;
  readonly level: Level;
  readonly props: TreeProps;
  /** Searches already drawn under an enclosing fork. */
  readonly drawn: ReadonlySet<number>;
}) {
  const alternative =
    choice === null
      ? ""
      : choice.assumption === true
        ? "World"
        : choice.roundCase === true
          ? "Case"
          : `Alternative ${choice.alternative + 1} of ${choice.count}`;
  if (node.kind === "leaf") {
    const branch = node.branch;
    const location = { searchPath: level.searchPath, branchId: branch.id };
    const summary = leafSummary(branch, location, level, props.next);
    const result = level.resultTags.get(branch.id);
    const partial = partialResult(branch, level);
    return (
      <li>
        <button
          type="button"
          className={styles.treeRow}
          data-status={branch.status}
          data-dropped={branch.dropped}
          title={level.worlds ? pathCondition(branch) || NO_ASSUMPTIONS : undefined}
          aria-pressed={
            props.selected !== undefined && locationKey(props.selected) === locationKey(location)
          }
          aria-label={`Inspect ${level.worlds ? "world" : "branch"} ${branchName(branch.id)}`}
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
          <BranchNumber id={branch.id} />
          <EdgeLabel choice={choice} level={level} />
          {/* A world decided before any split stands for every argument: say so. */}
          {level.worlds && (branch.assumptions ?? []).length === 0 && (
            <span className={styles.treeNote}>{NO_ASSUMPTIONS}</span>
          )}
          <BranchBadge
            status={branch.status}
            waitingForOuter={level.enclosingRunning}
            condition={level.condition}
            world={level.worlds}
            dropped={branch.dropped}
            dischargedBy={branch.dischargedBy}
          />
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
            <span className={styles.treeResult} title={result.title}>
              {result.text}
            </span>
          )}
        </button>
        <BranchSearches
          branch={branch}
          ownerId={branch.id}
          searches={(branch.searches ?? []).filter((search) => !drawn.has(search.taskId))}
          level={level}
          props={props}
        />
      </li>
    );
  }
  const hoisted = decidedBefore(node, drawn);
  return (
    <li>
      <ForkRow node={node} choice={choice} level={level} props={props} />
      {hoisted.leaf && (
        <BranchSearches
          branch={hoisted.leaf}
          ownerId={node.id}
          searches={hoisted.searches}
          level={level}
          props={props}
        />
      )}
      <ul className={styles.treeChildren}>
        {forkChildren(node, level, props, withDrawn(drawn, hoisted.searches))}
      </ul>
    </li>
  );
}

type ForkNode = Extract<TreeNode, { kind: "fork" }>;

function ForkRow({
  node,
  choice,
  level,
  props,
}: {
  readonly node: ForkNode;
  readonly choice: ChoiceStep | null;
  readonly level: Level;
  readonly props: TreeProps;
}) {
  // A world splits on a question its assumptions leave open; nothing was chosen.
  const split = node.children[0]?.choice.assumption === true;
  // A round's case split: whether a call taken by declaration returned.
  const roundCase = node.children[0]?.choice.roundCase === true;
  // The rounds of a for checked per item kind are no choice either: one per kind.
  const rounds = level.kindRounds && node.step === 0;
  return (
    <div
      className={styles.treeRow}
      data-fork="true"
      tabIndex={0}
      {...sourceHandlers(
        {
          kind: "range",
          source: node.forkSource,
          label: rounds
            ? "Rounds per kind"
            : `${split ? "Split" : roundCase ? "Cases" : "Fork"} · step ${node.step}`,
          description: rounds
            ? `The for's body runs once on an item of each of ${node.count} kinds, each round on its own.`
            : roundCase
              ? "A call taken by its declaration may return or fail: the round has a case for each, in the same world."
              : split
                ? "No assumption settles this step: the world splits in two, one per answer."
                : `Fork into ${node.count} ordered alternatives.`,
        },
        props,
      )}
    >
      <BranchNumber id={node.id} />
      <EdgeLabel choice={choice} level={level} />
      <span className={styles.treeFork} data-split={split || undefined}>
        {rounds
          ? `${node.count} rounds, one per item kind`
          : roundCase
            ? `cases @${node.step} · the call returns / fails`
            : split
              ? `split @${node.step} · ${node.count} worlds`
              : `fork @${node.step} · ${node.count} alternatives`}
      </span>
    </div>
  );
}

/**
 * A fork's alternatives. A last alternative whose own work forks again, the
 * rest of `a | (b | c)`, stays at this depth with its own alternatives: a
 * recursive generator forks once per call, which would otherwise indent once
 * per call. A later fork of other pending work is nested as usual.
 */
function forkChildren(
  node: ForkNode,
  level: Level,
  props: TreeProps,
  drawn: ReadonlySet<number>,
): ReactNode[] {
  return node.children.flatMap((child, index) => {
    const last = index === node.children.length - 1;
    if (last && child.node.kind === "fork" && child.node.within === node.step) {
      const hoisted = decidedBefore(child.node, drawn);
      return [
        <li key={`${child.node.id}:fork`}>
          <ForkRow node={child.node} choice={child.choice} level={level} props={props} />
          {hoisted.leaf && (
            <BranchSearches
              branch={hoisted.leaf}
              ownerId={child.node.id}
              searches={hoisted.searches}
              level={level}
              props={props}
            />
          )}
        </li>,
        ...forkChildren(child.node, level, props, withDrawn(drawn, hoisted.searches)),
      ];
    }
    return [
      <TreeItem
        key={`${node.id}.${child.choice.alternative}`}
        node={child.node}
        choice={child.choice}
        level={level}
        props={props}
        drawn={drawn}
      />,
    ];
  });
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
                ...levelDetails(branches, null),
                rootLabel: "Root",
                rootFrame: null,
                enclosingRunning: false,
                condition: false,
                worlds: false,
                kindRounds: false,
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
