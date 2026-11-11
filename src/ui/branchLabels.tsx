import type { BranchSnapshot } from "../machine.ts";
import { RuntimeText } from "./RuntimeText.tsx";
import { worldBadge } from "./worlds.ts";
import styles from "./App.module.css";

const superscripts = "⁰¹²³⁴⁵⁶⁷⁸⁹";

/**
 * `1.0` for the first alternative of the second. Runs of the same choice, which
 * deep recursion produces, are counted: `1.1.1.1.0` is `1⁴.0`.
 */
export function branchName(id: string): string {
  if (id === "root") return "Root";
  const runs: { segment: string; count: number }[] = [];
  for (const segment of id.replace("root.", "").split(".")) {
    const last = runs.at(-1);
    if (last?.segment === segment) last.count++;
    else runs.push({ segment, count: 1 });
  }
  return runs
    .flatMap(({ segment, count }) =>
      count < 3
        ? Array.from({ length: count }, () => segment)
        : [
            `${segment}${String(count).replace(/\d/g, (digit) => superscripts[Number(digit)] ?? digit)}`,
          ],
    )
    .join(".");
}

const branchLabels = {
  running: "Open",
  succeeded: "Succeeded",
  failed: "Failed",
  stuck: "Stuck",
  error: "Error",
  pruned: "Pruned",
};

/** An if's condition holds or fails; its value is not a result of the program. */
const conditionLabels = { ...branchLabels, succeeded: "Holds", failed: "Fails" };

/**
 * A stuck branch inside a search is only stuck for now while the enclosing
 * branch can still run: new outer input makes it retry the search.
 */
export function BranchBadge({
  status,
  waitingForOuter = false,
  condition = false,
  world = false,
  dropped,
  dischargedBy,
}: {
  readonly status: BranchSnapshot["status"];
  readonly waitingForOuter?: boolean;
  /** A branch of an if's condition search. */
  readonly condition?: boolean;
  /** A branch of a verify search: a world, read against the function's effect. */
  readonly world?: boolean;
  /** Why a pruned world was dropped. */
  readonly dropped?: BranchSnapshot["dropped"];
  /** For a world a callee's declaration discharged: what of it did. */
  readonly dischargedBy?: BranchSnapshot["dischargedBy"];
}) {
  const waiting = status === "stuck" && waitingForOuter;
  if (world && !waiting) {
    const badge = worldBadge({
      status,
      ...(dropped === undefined ? {} : { dropped }),
      ...(dischargedBy === undefined ? {} : { dischargedBy }),
    });
    return (
      <span className={styles.badge} data-world={badge.standing} title={badge.title}>
        {badge.label}
      </span>
    );
  }
  return (
    <span
      className={styles.badge}
      data-status={waiting ? "waiting" : status}
      title={waiting ? "Stuck until the enclosing branch supplies more input" : undefined}
    >
      {waiting ? "Waiting" : (condition ? conditionLabels : branchLabels)[status]}
    </span>
  );
}

/** The function call some work belongs to: recursion repeats the same code with new variables. */
export function CallFrame({ frame }: { readonly frame: string }) {
  return (
    <span
      className={styles.callFrame}
      title="The function call, or round of a for, this belongs to"
    >
      <RuntimeText text={frame} />
    </span>
  );
}
