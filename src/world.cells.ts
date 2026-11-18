/*
 * Value cells of a for checked per item kind, as a world keeps them
 * (docs/verify.md, "A for over a tuple of unknown length"; src/cells.ts,
 * src/each.ts): the values a tuple's items may still be (Skolem.allowed),
 * kept by every item read from the tuple, and the items of a for's rounds,
 * which lie in their cells and are forgotten once the round is done.
 */
import { forget as forgetFacts, difference } from "./solver.ts";
import type { Term } from "./solver.ts";
import type { SkolemId } from "./runtime.ts";
import { cellFacts, everywhere, hull, meets } from "./cells.ts";
import type { Cell } from "./cells.ts";
import { skolemAt, ZERO, constant, withFact, freshSkolem, withSkolem } from "./world.state.ts";
import type { Kind, World } from "./world.state.ts";

/** Why a world whose item lies in a hole of its tuple's values is given up. */
export const HOLE = "An item of a tuple lies where none of its items may be.";

/** Whether a kind's values lie on the line of the facts: integers, and characters as code points. */
function onLine(kind: Kind): boolean {
  return kind === "int" || kind === "char";
}

/**
 * The item, of the tuple whose item it is, keeping to the values the
 * tuple's items may be (Skolem.allowed): a kind none of them may be is not
 * the item's, and where its kind is known the item lies within the hull of
 * its values. "unsat" where it can be none of them.
 */
export function inheritAllowed(world: World, tuple: SkolemId, item: SkolemId): World | "unsat" {
  const { allowed } = skolemAt(world, tuple);
  if (allowed === null) return world;
  const own = skolemAt(world, item);
  const kinds = new Set(
    [...own.kinds].filter((kind) => !onLine(kind) || (allowed.get(kind) ?? everywhere).length > 0),
  );
  if (kinds.size === 0) return "unsat";
  return respectAllowed(withSkolem(world, item, { ...own, kinds, allowed }));
}

/**
 * Each item whose kind is known keeps to the values its tuple's items may
 * be: within their hull as facts, and the world discharged ("unsat") where
 * the facts leave it only values in a hole between them.
 */
export function respectAllowed(world: World): World | "unsat" {
  let next = world;
  for (const [id, skolem] of world.skolems) {
    const [kind] = skolem.kinds;
    if (skolem.allowed === null || skolem.kinds.size !== 1 || kind === undefined || !onLine(kind)) {
      continue;
    }
    const set = skolem.allowed.get(kind);
    if (set === undefined) continue;
    const range = hull(set);
    if (range === null) return "unsat";
    const term: Term = { variable: id, offset: 0n };
    const bounds = [
      ...(range.low === null
        ? []
        : [{ left: constant(range.low), relation: "<=" as const, right: term }]),
      ...(range.high === null
        ? []
        : [{ left: term, relation: "<=" as const, right: constant(range.high) }]),
    ];
    for (const bound of bounds) {
      const bounded = withFact(next, bound);
      if (bounded === "unsat") return bounded;
      next = bounded;
    }
    const { min, max } = difference(next.facts, term, ZERO);
    if (!meets(set, min, max)) return "unsat";
  }
  return next;
}

/**
 * A new skolem for a round's item of a kind on the line, lying in a cell:
 * the cell's comparisons are facts from the start. "unsat" where the facts
 * cannot hold them, as for an empty cell.
 */
export function cellItem(
  world: World,
  name: string,
  kind: Kind,
  cell: Cell,
): [World, SkolemId] | "unsat" {
  const [made, id] = freshSkolem(world, name, new Set<Kind>([kind]));
  let next: World | "unsat" = made;
  for (const fact of cellFacts(cell, id)) if (next !== "unsat") next = withFact(next, fact);
  return next === "unsat" ? next : [next, id];
}

/**
 * The world without the facts about a round's item that is no longer run,
 * nor about its code point (World.ords): they speak of a skolem nothing
 * reads any more, and free their places in the solver.
 */
export function forgetItem(world: World, item: SkolemId): World {
  let facts = forgetFacts(world.facts, item);
  const point = world.ords.get(item);
  if (point !== undefined) facts = forgetFacts(facts, point);
  return { ...world, facts };
}
