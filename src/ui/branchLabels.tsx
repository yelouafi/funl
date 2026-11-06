import type { BranchSnapshot } from "../machine.ts";
import styles from "./App.module.css";

export function branchName(id: string): string {
  return id === "root" ? "Root" : id.replace("root.", "");
}

const branchLabels = { running: "Open", succeeded: "Succeeded", failed: "Failed", stuck: "Stuck" };

export function BranchBadge({ status }: { readonly status: BranchSnapshot["status"] }) {
  return (
    <span className={styles.badge} data-status={status}>
      {branchLabels[status]}
    </span>
  );
}
