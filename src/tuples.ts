/*
 * Tuples of unknown length inside a verification (docs/verify.md, "Tuples
 * of unknown length"). A skolem known to be a tuple may have no length the
 * world knows: a parameter `x: string`, or `tuple[x]`. The world keeps such
 * a tuple lazily (TupleModel in src/world.tuples.ts): a length skolem n, made only
 * once an operation needs it, the items read so far at their indices, and
 * the kinds every other item may be. An append of such tuples keeps its
 * parts. Each step here asks the world as a step on a skolem does ("Asking
 * before splitting"), and gives the kind of transition the same step gives
 * on the tuple the skolem stands for.
 *
 * Only steps on a skolem come here, so nothing here runs outside a
 * verification.
 */
import type { Operation, Transition, Value } from "./runtime.ts";
import type { SkolemId } from "./runtime.ts";
import type { Comparison, Term } from "./solver.ts";
import { dereference, formatValue } from "./store.ts";
import type { Store } from "./store.ts";
import { integerTerm, kindText, kindsOf } from "./world.state.ts";
import type { Kind, Question, World, WorldHolder } from "./world.state.ts";
import {
  appended,
  indexPast,
  lengthTerm,
  positionQuestion,
  readAtComputed,
  skolemFor,
  tupleModel,
  withItemAt,
} from "./world.tuples.ts";
import { ask } from "./world.ts";
import { cellFacts, cellIntervals, contains } from "./cells.ts";
import type { Cell } from "./cells.ts";

function progress(message: string, ...operations: Operation[]): Transition {
  return { kind: "progress", message, operations };
}

function holderOf(store: Store): WorldHolder {
  if (store.world === null) throw new Error("A skolem exists only inside a verification.");
  return store.world;
}

function unmodelled(message: string): Transition {
  return { kind: "unmodelled", message };
}

/** A transition, or the answer the world gives without splitting. */
type Answer<T> =
  | { readonly kind: "answer"; readonly value: T }
  | { readonly kind: "ask"; readonly transition: Transition };

const answer = <T>(value: T): Answer<T> => ({ kind: "answer", value });
const asking = <T>(transition: Transition): Answer<T> => ({ kind: "ask", transition });

/** A question's answer, or the split on it where the world does not say. */
function decide(world: World, question: Question): Answer<boolean> {
  const said = ask(world, question);
  if (said === "unknown") return asking({ kind: "assume", question });
  return answer(said === "true");
}

function compare(left: Term, relation: Comparison["relation"], right: Term): Question {
  return { kind: "compare", comparison: { left, relation, right } };
}

const constant = (value: bigint): Term => ({ variable: null, offset: value });

/**
 * The world after a change it needed for itself, or why it cannot go on: a
 * fact the solver could not hold (World.lost), or none that can hold.
 */
function adopt(holder: WorldHolder, next: World | "unsat"): Transition | null {
  if (next === "unsat") {
    return unmodelled("Verify cannot give a tuple of unknown length a length the facts allow.");
  }
  holder.current = next;
  return next.lost === null ? null : unmodelled(next.lost);
}

/**
 * Before a tuple of unknown length is used: where the facts fix its length
 * but not where each known item is, the world splits on each such index's
 * position (positionQuestion). The solver alone does not see that three
 * different indices below 2 cannot be; once each index is a constant, the
 * tuple is made one of known items (materialiseFixed in src/world.tuples.ts).
 */
function settle(world: World, id: SkolemId): Transition | null {
  const question = positionQuestion(world, id);
  if (question === "unsat") {
    return {
      kind: "discharge",
      message: "The items read at different indices do not fit in the tuple's length.",
    };
  }
  return question === null ? null : { kind: "assume", question };
}

/** The item at an index of a skolem tuple, or "outside" its bounds. */
type Read = Answer<SkolemId | "outside">;

/**
 * `t[i]` on a skolem known to be a tuple, i an integer term. Out of bounds,
 * there is no item, as for a known tuple. In bounds:
 *
 * - a tuple of known items: the world splits on `i = 0`, `i = 1`, …, as
 *   selectBySkolem in src/evaluator.ts does;
 * - an append: on whether i is below the first part's length, reading the
 *   first part at i or the rest at `i - length` (indexPast);
 * - a tuple of unknown length: on `0 <= i < n`, then on `i = j` for the index
 *   j of each item already read: equal, it is that item; different from all,
 *   it is a fresh item at i, of the kinds every item may be.
 *
 * Each split is a fact of the zone, so the answer is exact but for the
 * solver's own limits (a count of distinct indices, World.summarised).
 */
function readItem(holder: WorldHolder, id: SkolemId, index: Term): Read {
  holder.current = readAtComputed(holder.current, index);
  const nonNegative = decide(holder.current, compare(constant(0n), "<=", index));
  if (nonNegative.kind === "ask") return nonNegative;
  if (!nonNegative.value) return answer("outside");
  const model = tupleModel(holder.current, id);
  switch (model.kind) {
    case "items": {
      for (const [position, item] of model.items.entries()) {
        const here = decide(holder.current, compare(index, "=", constant(BigInt(position))));
        if (here.kind === "ask") return here;
        if (here.value) return answer(item);
      }
      return answer("outside");
    }
    case "segments":
      return readSegments(holder, model.segments, index);
    case "unknown": {
      const settled = settle(holder.current, id);
      if (settled !== null) return asking(settled);
      const made = lengthTerm(holder.current, id);
      if (made === null) throw new Error("A tuple of unknown length has a length term.");
      const failed = adopt(holder, made === "unsat" ? made : made[0]);
      if (failed !== null || made === "unsat") return asking(failed ?? unmodelled("unsat"));
      const below = decide(holder.current, compare(index, "<", made[1]));
      if (below.kind === "ask") return below;
      if (!below.value) return answer("outside");
      // Every item one value: the item at any index in bounds is it.
      if (model.same !== null) return answer(model.same);
      for (const known of model.known) {
        const same = decide(holder.current, compare(index, "=", known.index));
        if (same.kind === "ask") return same;
        if (same.value) return answer(known.item);
      }
      const [read, item] = withItemAt(holder.current, id, index);
      holder.current = read;
      return answer(item);
    }
  }
}

/** An item of an append's parts, by the first part's length (never their sum). */
function readSegments(holder: WorldHolder, segments: readonly SkolemId[], index: Term): Read {
  const [first, ...rest] = segments;
  if (first === undefined) return answer("outside");
  if (rest.length === 0) return readItem(holder, first, index);
  const made = lengthTerm(holder.current, first);
  if (made === null) throw new Error("No part of an append is an append.");
  const failed = adopt(holder, made === "unsat" ? made : made[0]);
  if (failed !== null || made === "unsat") return asking(failed ?? unmodelled("unsat"));
  const below = decide(holder.current, compare(index, "<", made[1]));
  if (below.kind === "ask") return below;
  if (below.value) return readItem(holder, first, index);
  const [past, rebased] = indexPast(holder.current, index, made[1]);
  holder.current = past;
  return readSegments(holder, rest, rebased);
}

/**
 * `x[i]` where x is a skolem known to be a tuple and no tuple of known items
 * (that one reads as a tuple, src/store.ts). An integer index, known or a
 * skolem, reads the item (readItem). An index that is not an integer is a
 * choice over the positions, each of which then fails, as for a known tuple:
 * a choice with no alternatives, which waits as a choice does. An unknown
 * index would choose among the positions, which a tuple of unknown length
 * does not list: not modelled.
 */
export function indexUnknownLength(
  store: Store,
  operation: Extract<Operation, { kind: "apply" }>,
  callee: Extract<Value, { kind: "skolem" }>,
): Transition {
  const holder = holderOf(store);
  const index = dereference(store, operation.argument);
  const noPosition = progress(
    `${formatValue(store, index)} is no integer: a choice over the positions of ${formatValue(store, callee)}, none of which it is.`,
    { kind: "choose", alternatives: [] },
  );
  let term: Term;
  switch (index.kind) {
    case "variable":
      return unmodelled(
        `Verify does not model an unknown index into a tuple of unknown length (${formatValue(store, callee)}): a run would choose among its positions.`,
      );
    case "integer":
      term = constant(index.value);
      break;
    case "skolem": {
      const integer = decide(holder.current, { kind: "is", skolem: index.id, is: "int" });
      if (integer.kind === "ask") return integer.transition;
      if (!integer.value) return noPosition;
      term = integerTerm(index);
      break;
    }
    default:
      return noPosition;
  }
  const read = readItem(holder, callee.id, term);
  if (read.kind === "ask") return read.transition;
  if (read.value === "outside")
    return { kind: "failure", message: "Tuple index is out of bounds." };
  return progress(`Select item ${formatValue(store, index)} of ${formatValue(store, callee)}.`, {
    kind: "unify",
    left: operation.destination,
    right: { kind: "skolem", id: read.value, offset: 0n },
  });
}

/** Whether every item of a skolem tuple is of one of some kinds: yes, or the first item found not to be (null: one at an index of its own). */
type Every = Answer<
  { readonly holds: true } | { readonly holds: false; readonly item: SkolemId | null }
>;

/**
 * Whether every item of a skolem known to be a tuple is of one of these
 * kinds, as `string` asks with char. Each item the world knows
 * individually is asked first, kind by kind, as checkString asks each item
 * of a known tuple; then, for a tuple of unknown length, the every-item
 * question (src/world.tuples.ts), whose "no" is an item at an index of its own. An
 * append's items are its parts'.
 */
export function everyItem(store: Store, id: SkolemId, kinds: readonly Kind[]): Every {
  const holder = holderOf(store);
  const model = tupleModel(holder.current, id);
  /** Whether the item is of one of the kinds, asking it of each it may be. */
  const isOne = (item: SkolemId): Answer<boolean> => {
    // Of one of them whatever it is: nothing to ask.
    const own = kindsOf(holder.current, item);
    if ([...own].every((kind) => kinds.includes(kind))) return answer(true);
    for (const kind of kinds) {
      const is = decide(holder.current, { kind: "is", skolem: item, is: kind });
      if (is.kind === "ask" || is.value) return is;
    }
    return answer(false);
  };
  const eachIs = (items: readonly SkolemId[]): Every | null => {
    for (const item of items) {
      const is = isOne(item);
      if (is.kind === "ask") return is;
      if (!is.value) return answer({ holds: false, item });
    }
    return null;
  };
  switch (model.kind) {
    case "items":
      return eachIs(model.items) ?? answer({ holds: true });
    case "segments": {
      for (const segment of model.segments) {
        const found = everyItem(store, segment, kinds);
        if (found.kind === "ask" || !found.value.holds) return found;
      }
      return answer({ holds: true });
    }
    case "unknown": {
      if (model.same !== null) {
        // Every item one value: none if the tuple is empty, else that one's kind.
        const empty = decide(holder.current, { kind: "tuple", skolem: id, length: 0, names: [] });
        if (empty.kind === "ask") return empty;
        if (empty.value) return answer({ holds: true });
        return eachIs([model.same]) ?? answer({ holds: true });
      }
      const settled = settle(holder.current, id);
      if (settled !== null) return asking(settled);
      const known = eachIs(model.known.map(({ item }) => item));
      if (known !== null) return known;
      const every = decide(holder.current, { kind: "every", skolem: id, kinds });
      if (every.kind === "ask") return every;
      return answer(every.value ? { holds: true } : { holds: false, item: null });
    }
  }
}

/**
 * Whether every item of a skolem known to be a tuple is of a permitted
 * kind and, for each such kind, outside its excluded cells (src/cells.ts):
 * the every-item question of a for checked per item kind whose rounds of
 * one kind end differently on different values. Each item the world knows
 * is placed first: its kind, then whether it lies in each excluded cell of
 * that kind, by the cell's comparisons. Then, for a tuple of unknown length,
 * whether every item is of a permitted kind, and for each excluded cell
 * whether some item lies in it (the question someInCell, whose "yes" is an
 * item at an index of its own in the cell): one existential question per
 * cell, never a disjunctive world.
 */
export function everyInCells(
  store: Store,
  id: SkolemId,
  permitted: ReadonlyMap<Kind, readonly Cell[]>,
): Every {
  const holder = holderOf(store);
  const kinds = [...permitted.keys()];
  /** Whether the item lies in the cell, asking each of its comparisons. */
  const inCell = (item: SkolemId, cell: Cell): Answer<boolean> => {
    const value = dereference(store, { kind: "skolem", id: item, offset: 0n });
    if (value.kind === "integer" || value.kind === "char") {
      const point =
        value.kind === "integer" ? value.value : BigInt(value.value.codePointAt(0) ?? 0);
      return answer(contains(cellIntervals(cell), point));
    }
    for (const fact of cellFacts(cell, item)) {
      const holds = decide(holder.current, { kind: "compare", comparison: fact });
      if (holds.kind === "ask" || !holds.value) return holds;
    }
    return answer(true);
  };
  /** Whether the item is of a permitted kind, outside that kind's excluded cells. */
  const placed = (item: SkolemId): Answer<boolean> => {
    // Of a kind with no cell left out whatever it is: nothing to ask.
    const own = kindsOf(holder.current, item);
    if ([...own].every((kind) => permitted.get(kind)?.length === 0)) return answer(true);
    for (const kind of kinds) {
      const is = decide(holder.current, { kind: "is", skolem: item, is: kind });
      if (is.kind === "ask") return is;
      if (!is.value) continue;
      for (const cell of permitted.get(kind) ?? []) {
        const inside = inCell(item, cell);
        if (inside.kind === "ask" || inside.value) {
          return inside.kind === "ask" ? inside : answer(false);
        }
      }
      return answer(true);
    }
    return answer(false);
  };
  const eachPlaced = (items: readonly SkolemId[]): Every | null => {
    for (const item of items) {
      const is = placed(item);
      if (is.kind === "ask") return is;
      if (!is.value) return answer({ holds: false, item });
    }
    return null;
  };
  const model = tupleModel(holder.current, id);
  switch (model.kind) {
    case "items":
      return eachPlaced(model.items) ?? answer({ holds: true });
    case "segments": {
      for (const segment of model.segments) {
        const found = everyInCells(store, segment, permitted);
        if (found.kind === "ask" || !found.value.holds) return found;
      }
      return answer({ holds: true });
    }
    case "unknown": {
      if (model.same !== null) {
        const empty = decide(holder.current, { kind: "tuple", skolem: id, length: 0, names: [] });
        if (empty.kind === "ask") return empty;
        if (empty.value) return answer({ holds: true });
        return eachPlaced([model.same]) ?? answer({ holds: true });
      }
      const settled = settle(holder.current, id);
      if (settled !== null) return asking(settled);
      const known = eachPlaced(model.known.map(({ item }) => item));
      if (known !== null) return known;
      const every = decide(holder.current, { kind: "every", skolem: id, kinds });
      if (every.kind === "ask") return every;
      if (!every.value) return answer({ holds: false, item: null });
      for (const [kind, cells] of permitted) {
        for (const cell of cells) {
          const some = decide(holder.current, { kind: "someInCell", skolem: id, is: kind, cell });
          if (some.kind === "ask") return some;
          if (some.value) return answer({ holds: false, item: null });
        }
      }
      return answer({ holds: true });
    }
  }
}

/** Why `string` fails on a skolem tuple, worded as checkString words it. */
export function notEveryText(
  store: Store,
  shown: string,
  item: SkolemId | null,
  kind: Kind,
): string {
  if (item === null) return `string fails: some item of ${shown} is not ${kindText[kind]}.`;
  const value: Value = { kind: "skolem", id: item, offset: 0n };
  return `string fails: ${shown} has ${formatValue(store, value)}, which is not ${kindText[kind]}.`;
}

/**
 * `p + q` with a skolem operand that is not an integer, inside a
 * verification. Two tuples append, as in a run; so where an operand may be
 * a tuple (a known one, or a skolem not known otherwise), the world splits on
 * "is a tuple", the left operand first. Null where `+` adds integers or is
 * blocked as before (executeOnSkolems in src/evaluator.ts): an integer
 * operand, or one that is no tuple.
 *
 * The result of appending a tuple of unknown length is a skolem whose parts
 * are the operands: its length, the sum of theirs, is never a fact.
 */
export function appendOnSkolems(
  store: Store,
  operation: Extract<Operation, { kind: "arithmetic" }>,
  left: Value,
  right: Value,
): Transition | null {
  const holder = holderOf(store);
  const mayBeTuple = (value: Value): boolean =>
    value.kind === "tuple" ||
    (value.kind === "skolem" &&
      ask(holder.current, { kind: "is", skolem: value.id, is: "tuple" }) !== "false");
  // The question executeOnSkolems asks first: whether the left skolem is an integer.
  if (left.kind === "skolem") {
    const integer = decide(holder.current, { kind: "is", skolem: left.id, is: "int" });
    if (integer.kind === "ask") return integer.transition;
    if (integer.value) return null;
  } else if (left.kind !== "tuple") {
    return null;
  }
  if (!mayBeTuple(right)) return null;
  for (const operand of [left, right]) {
    if (operand.kind !== "skolem") continue;
    const tuple = decide(holder.current, { kind: "is", skolem: operand.id, is: "tuple" });
    if (tuple.kind === "ask") return tuple.transition;
    if (!tuple.value) return null;
  }
  const parts: SkolemId[] = [];
  for (const operand of [left, right]) {
    const made = skolemFor(holder.current, operand, (value) => dereference(store, value));
    if (made === null) {
      return unmodelled(
        `Verify does not model appending ${formatValue(store, operand)}, which holds an unknown or a function, to a tuple of unknown length.`,
      );
    }
    const failed = adopt(holder, made === "unsat" ? made : made[0]);
    if (failed !== null || made === "unsat") return failed ?? unmodelled("unsat");
    const model = tupleModel(holder.current, made[1]);
    if (model.kind === "segments") parts.push(...model.segments);
    else parts.push(made[1]);
  }
  const text = `${formatValue(store, left)} + ${formatValue(store, right)}`;
  const [world, result] = appended(holder.current, `(${text})`, parts);
  holder.current = world;
  return progress(`Append ${text}: a tuple of unknown length.`, {
    kind: "unify",
    left: operation.destination,
    right: { kind: "skolem", id: result, offset: 0n },
  });
}

/**
 * An append matched against a tuple of k items: the world splits on the
 * first part's length, 0 to k (the question "tuple of m"), and the parts are
 * matched against the items they then hold. Longer than k, the append is
 * too long, and the match fails.
 */
export function matchAppend(
  store: Store,
  segments: readonly SkolemId[],
  items: readonly Value[],
  shown: { readonly skolem: string; readonly other: string },
): Transition {
  const holder = holderOf(store);
  const [first, ...rest] = segments;
  if (first === undefined || rest.length === 0) throw new Error("An append has two parts or more.");
  for (let length = 0; length <= items.length; length++) {
    const fits = decide(holder.current, { kind: "tuple", skolem: first, length, names: [] });
    if (fits.kind === "ask") return fits.transition;
    if (!fits.value) continue;
    let remainder: Value;
    const [only] = rest;
    if (rest.length === 1 && only !== undefined) {
      remainder = { kind: "skolem", id: only, offset: 0n };
    } else {
      const [world, id] = appended(holder.current, `(${shown.skolem} after its first part)`, rest);
      holder.current = world;
      remainder = { kind: "skolem", id, offset: 0n };
    }
    return progress(
      `Match ${shown.skolem} with ${shown.other}: its first part has ${length} items.`,
      {
        kind: "unify",
        left: { kind: "skolem", id: first, offset: 0n },
        right: { kind: "tuple", items: items.slice(0, length) },
      },
      { kind: "unify", left: remainder, right: { kind: "tuple", items: items.slice(length) } },
    );
  }
  return {
    kind: "failure",
    message: `${shown.skolem} does not match ${shown.other}: its first part alone has more than ${items.length} items.`,
  };
}

/**
 * Before a tuple of unknown length is matched against a tuple: its known
 * items' positions, where the facts fix its length (settle). Null when
 * there is nothing to split on.
 */
export function settleBeforeMatch(store: Store, id: SkolemId): Transition | null {
  return settle(holderOf(store).current, id);
}
