import type { BranchSnapshot, ChoiceStep } from "../machine.ts";
import { conditionText, whenText } from "../verdicts.ts";

/*
 * How the debugger words a verification (docs/verify-machine.md). A verify
 * search's branches are worlds: copies of the run of a function on an
 * unknown argument, each under its own assumptions. A world is not an
 * alternative the program chose, and how it ends is read against the
 * function's effect, so it gets words of its own.
 */

/** How a world stands, as its badge says it. */
export type WorldStanding =
  | "open"
  | "returns"
  | "fails"
  | "violates"
  | "stuck"
  | "discharged"
  | "abandoned"
  | "cut";

export interface WorldBadge {
  readonly standing: WorldStanding;
  readonly label: string;
  readonly title: string;
}

const badges: Record<WorldStanding, Omit<WorldBadge, "standing">> = {
  open: { label: "Open", title: "This world is still running." },
  returns: {
    label: "Returns",
    title: "On these arguments the call gives the count its effect allows.",
  },
  fails: {
    label: "Fails",
    title:
      "On these arguments the call fails, which is no violation: the parameter rejects them, or the effect allows failure.",
  },
  violates: { label: "Violates", title: "On these arguments the call breaks its declared effect." },
  stuck: { label: "Stuck", title: "On these arguments the call cannot finish." },
  discharged: {
    label: "Discharged",
    title: "No argument takes this world: what it assumes cannot hold together.",
  },
  abandoned: {
    label: "Abandoned",
    title: "Verify gave up on this world, so the function's verdict is unknown.",
  },
  cut: { label: "Pruned", title: "This world was cut with the search around it." },
};

type Standing = Pick<BranchSnapshot, "status" | "dropped" | "dischargedBy">;

export function worldStanding(world: Standing): WorldStanding {
  switch (world.status) {
    case "running":
      return "open";
    case "succeeded":
      return "returns";
    case "failed":
      return "fails";
    case "error":
      return "violates";
    case "stuck":
      return "stuck";
    case "pruned":
      return world.dropped ?? "cut";
  }
}

export function worldBadge(world: Standing): WorldBadge {
  const standing = worldStanding(world);
  if (standing === "discharged" && world.dischargedBy !== undefined) {
    // Relative to a declaration: a run comes here if the callee breaks it.
    return {
      standing,
      label: badges.discharged.label,
      title: `No run takes this world as long as the callee keeps what it declares: it is ruled out by ${world.dischargedBy}.`,
    };
  }
  return { standing, ...badges[standing] };
}

/** A world's path condition as one line: "when x is an integer and x ≤ 0"; "" before any split. */
export function pathCondition(world: Pick<BranchSnapshot, "assumptions">): string {
  return whenText(world.assumptions ?? []);
}

/** The assumption a split added, as a tree edge shows it: `x ≤ 0`. */
export function splitLabel(choice: Pick<ChoiceStep, "label">): string {
  return conditionText(choice.label);
}

/** Beside a verify search's root: "3 worlds · 1 discharged · 1 abandoned". */
export function worldsNote(worlds: readonly Standing[]): string {
  const count = (standing: WorldStanding): number =>
    worlds.filter((world) => worldStanding(world) === standing).length;
  const parts = [`${worlds.length} ${worlds.length === 1 ? "world" : "worlds"}`];
  for (const standing of ["violates", "stuck", "discharged", "abandoned"] as const) {
    const found = count(standing);
    if (found > 0) parts.push(`${found} ${badges[standing].label.toLowerCase()}`);
  }
  return parts.join(" · ");
}

/**
 * Why a dropped world was dropped, without the word its badge already says.
 * A world a callee's declaration rules out says so first, since it stands
 * for no run only as far as that declaration holds: "ruled out by g's
 * declared range: (r => n > 0; r) rejects this result."
 */
export function droppedReason(world: Pick<BranchSnapshot, "diagnostic" | "dischargedBy">): string {
  const reason = (world.diagnostic ?? "").replace(/^Discharged: /, "");
  if (world.dischargedBy === undefined) return reason;
  return `ruled out by ${world.dischargedBy}: ${reason.replace(/^the range /, "")}`;
}

/** What the inspector says of a discharged world, above its halted tasks. */
export function dischargedNote(world: Pick<BranchSnapshot, "dischargedBy">): string {
  return world.dischargedBy === undefined
    ? "World discharged: no argument takes it."
    : `World discharged: ruled out by ${world.dischargedBy}.`;
}

/** What a world shows for its path condition before any split: it stands for every argument. */
export const NO_ASSUMPTIONS = "no assumptions";

/** What a world's row says while it is open and another world runs first. */
export const OPEN_WORLD_WAITS = "runs after the worlds before it";
