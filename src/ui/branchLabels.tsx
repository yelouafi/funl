import type { BranchSnapshot } from "../machine.ts";
import styles from "./App.module.css";

export function branchName(id: string): string {
  return id === "root" ? "Root" : id.replace("root.", "");
}

const branchLabels = {
  running: "Open",
  succeeded: "Succeeded",
  failed: "Failed",
  stuck: "Stuck",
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
}: {
  readonly status: BranchSnapshot["status"];
  readonly waitingForOuter?: boolean;
  /** A branch of an if's condition search. */
  readonly condition?: boolean;
}) {
  const waiting = status === "stuck" && waitingForOuter;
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
