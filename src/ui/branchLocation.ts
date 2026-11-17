import type { BranchSnapshot, MachineSnapshot, StepEvent } from "../machine.ts";
import type { SearchKind } from "../runtime.ts";
import { branchName } from "./branchLabels.tsx";

/** One nested search on the way down: the enclosing branch and its search task. */
export interface SearchSegment {
  readonly branchId: string;
  readonly taskId: number;
  readonly kind: SearchKind;
}

/**
 * A branch anywhere in the computation. Branch ids are only unique within one
 * search, so a nested branch is addressed through the searches that contain it.
 */
export interface BranchLocation {
  readonly searchPath: readonly SearchSegment[];
  readonly branchId: string;
}

export function locationKey({ searchPath, branchId }: BranchLocation): string {
  return [...searchPath.map((segment) => `${segment.branchId}@${segment.taskId}`), branchId].join(
    ">",
  );
}

/** Whether `inner` lies inside one of `outer`'s searches. */
export function isInside(inner: BranchLocation, outer: BranchLocation): boolean {
  return locationKey(inner).startsWith(`${locationKey(outer)}@`);
}

/** `Root › all › 1.0`: a search's own root branch is the search itself. */
export function locationName({ searchPath, branchId }: BranchLocation): string {
  // The search that runs a declared range is named for what it runs, as in the tree.
  const parts = searchPath.flatMap((segment) => [
    branchName(segment.branchId),
    segment.kind === "assume" ? "range" : segment.kind === "each" ? "for · per kind" : segment.kind,
  ]);
  if (branchId !== "root" || parts.length === 0) parts.push(branchName(branchId));
  return parts.join(" › ");
}

/** Where an event happened: search events wrap the transition of an inner branch. */
export function eventLocation(event: StepEvent): BranchLocation {
  const searchPath: SearchSegment[] = [];
  let current = event;
  while (current.searchEvent && current.taskId !== null) {
    searchPath.push({
      branchId: current.branchId,
      taskId: current.taskId,
      kind: current.searchKind ?? "all",
    });
    current = current.searchEvent;
  }
  return { searchPath, branchId: current.branchId };
}

/** The part of an event that happened at the search level `searchPath` names. */
export function eventAt(
  event: StepEvent | undefined,
  searchPath: readonly SearchSegment[],
): StepEvent | undefined {
  let current = event;
  for (const segment of searchPath) {
    if (current?.branchId !== segment.branchId || current.taskId !== segment.taskId) {
      return undefined;
    }
    current = current.searchEvent;
  }
  return current;
}

/**
 * The branch that runs a segment's search. The machine keeps only leaves, so a
 * search decided before its branch forked, which every alternative inherits
 * unchanged, is named by the forked branch's id and read from its first leaf.
 * A search still running at the fork continues separately in each alternative;
 * the forked id no longer names any one of those copies.
 */
function searchOwner(
  branches: readonly BranchSnapshot[],
  segment: Pick<SearchSegment, "branchId" | "taskId">,
): BranchSnapshot | undefined {
  const exact = branches.find((branch) => branch.id === segment.branchId);
  if (exact) return exact;
  const leaf = branches.find((branch) => branch.id.startsWith(`${segment.branchId}.`));
  // Ids are paths of choices from root, so the fork has the forked id's depth.
  const fork = leaf?.choices[segment.branchId.split(".").length - 1];
  const decidedAt = leaf?.searches?.find((search) => search.taskId === segment.taskId)?.decidedAt;
  return fork && decidedAt !== undefined && decidedAt !== null && decidedAt < fork.step
    ? leaf
    : undefined;
}

/** The branches of the search that `searchPath` names; the top level for an empty path. */
export function branchesAt(
  snapshot: MachineSnapshot | undefined,
  searchPath: readonly SearchSegment[],
): readonly BranchSnapshot[] {
  let branches = snapshot?.branches ?? [];
  for (const segment of searchPath) {
    const branch = searchOwner(branches, segment);
    const search = branch?.searches?.find((item) => item.taskId === segment.taskId);
    if (search === undefined) return [];
    branches = search.snapshot.branches;
  }
  return branches;
}

export function findBranch(
  snapshot: MachineSnapshot | undefined,
  location: BranchLocation,
): BranchSnapshot | undefined {
  return branchesAt(snapshot, location.searchPath).find(
    (branch) => branch.id === location.branchId,
  );
}

/**
 * The value an outer variable already has in the enclosing branch. A search
 * copies outer values in only when its task runs again, so between those moments
 * the local copy can lag behind. Follows links, and further outer levels.
 */
export function outerValue(
  snapshot: MachineSnapshot | undefined,
  searchPath: readonly SearchSegment[],
  outerId: number,
): string | null {
  const segment = searchPath.at(-1);
  if (segment === undefined) return null;
  const parentPath = searchPath.slice(0, -1);
  const parent = searchOwner(branchesAt(snapshot, parentPath), segment);
  const bindings = new Map(parent?.bindings.map((binding) => [binding.id, binding]));
  const seen = new Set<number>();
  let binding = bindings.get(outerId);
  while (binding && binding.aliasOf !== null && !seen.has(binding.id)) {
    seen.add(binding.id);
    binding = bindings.get(binding.aliasOf);
  }
  if (binding === undefined) return null;
  if (binding.binding !== null) return binding.binding;
  return binding.outerId === undefined ? null : outerValue(snapshot, parentPath, binding.outerId);
}

/**
 * The world a branch runs in: the branch of the innermost verify search on
 * its path, or the branch itself when it is one. Undefined outside a
 * verification. What a world assumes holds in every search under it.
 */
export function enclosingWorld(
  snapshot: MachineSnapshot | undefined,
  location: BranchLocation,
): BranchSnapshot | undefined {
  const { searchPath } = location;
  for (let depth = searchPath.length; depth > 0; depth--) {
    if (searchPath[depth - 1]?.kind !== "verify") continue;
    // The world is named by the next segment down, or is the branch itself.
    const branchId = searchPath[depth]?.branchId ?? location.branchId;
    const worlds = branchesAt(snapshot, searchPath.slice(0, depth));
    // A search decided before its world split is named by the world that
    // split, which is no longer there: it ran under fewer assumptions than
    // any of the copies, so none of them is shown for it.
    return worlds.find((world) => world.id === branchId);
  }
  return undefined;
}

/** The branch running the innermost search of `searchPath`, if any. */
export function enclosingBranch(
  snapshot: MachineSnapshot | undefined,
  searchPath: readonly SearchSegment[],
): BranchSnapshot | undefined {
  const segment = searchPath.at(-1);
  return segment ? searchOwner(branchesAt(snapshot, searchPath.slice(0, -1)), segment) : undefined;
}
