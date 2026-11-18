/*
 * Tuples of unknown length, as a world keeps them (docs/verify.md, "Tuples
 * of unknown length"): a lazy length skolem, the items read at an index,
 * the kinds every other item may be, appends kept as parts, and the
 * every-item and per-cell questions. The steps that ask them are in
 * src/tuples.ts.
 */
import { ask as askFacts, negate, valueOf } from "./solver.ts";
import type { Comparison, Term } from "./solver.ts";
import { charText } from "./lexer.ts";
import type { SkolemId, Value } from "./runtime.ts";
import { cellFacts, everywhere, meetsCell, subtract } from "./cells.ts";
import type { Cell } from "./cells.ts";
import {
  skolemAt,
  ZERO,
  constant,
  shifted,
  computedInteger,
  integerTerm,
  lengthIs,
  withFact,
  freshSkolem,
  withSkolem,
  skolemText,
  termText,
} from "./world.state.ts";
import type { Kind, Question, KnownItem, Skolem, World } from "./world.state.ts";
import { HOLE, inheritAllowed } from "./world.cells.ts";

/** How the world knows a skolem tuple's items. */
export type TupleModel =
  /** A tuple of known length: its items. */
  | { readonly kind: "items"; readonly items: readonly SkolemId[] }
  /** An append: the tuples appended, none an append itself. */
  | { readonly kind: "segments"; readonly segments: readonly SkolemId[] }
  /** A tuple of unknown length: its length once made, the items read at an index, and the kinds of the others. */
  | {
      readonly kind: "unknown";
      readonly length: SkolemId | null;
      readonly known: readonly KnownItem[];
      readonly every: ReadonlySet<Kind>;
      /** Every item is this skolem (Skolem.same), or null. */
      readonly same: SkolemId | null;
    };

export function tupleModel(world: World, id: SkolemId): TupleModel {
  const skolem = skolemAt(world, id);
  if (skolem.items !== null) return { kind: "items", items: skolem.items };
  if (skolem.segments !== null) return { kind: "segments", segments: skolem.segments };
  return {
    kind: "unknown",
    length: skolem.length,
    known: skolem.known,
    every: skolem.every,
    same: skolem.same,
  };
}

/**
 * The world where the tuple has a length skolem n, with what is known of it
 * as facts: `n >= 0`, and `n ≠ k` for each length it is assumed not to have.
 * The skolem's own name with `length(…)` around it names n.
 */
export function withLength(world: World, id: SkolemId): [World, SkolemId] | "unsat" {
  const skolem = skolemAt(world, id);
  if (skolem.length !== null) return [world, skolem.length];
  if (skolem.items !== null || skolem.segments !== null) {
    throw new Error("Only a tuple of unknown length gets a length skolem.");
  }
  const [made, length] = freshSkolem(world, `length(${skolem.name})`, new Set<Kind>(["int"]));
  let next: World | "unsat" = {
    ...withSkolem(made, id, { ...skolem, length }),
    lengths: new Set(made.lengths).add(length),
  };
  next = withFact(next, { left: ZERO, relation: "<=", right: { variable: length, offset: 0n } });
  for (const excluded of skolem.notLengths) {
    if (next === "unsat") return next;
    next = withFact(next, negate(lengthIs(length, excluded)));
  }
  return next === "unsat" ? next : [next, length];
}

/**
 * The length of a skolem tuple as a term of the facts: a constant for one
 * of known items, its length skolem otherwise (made here if need be); null
 * for an append, whose length is a sum.
 */
export function lengthTerm(world: World, id: SkolemId): [World, Term] | "unsat" | null {
  const model = tupleModel(world, id);
  if (model.kind === "items") return [world, constant(BigInt(model.items.length))];
  if (model.kind === "segments") return null;
  const made = withLength(world, id);
  return made === "unsat" ? made : [made[0], { variable: made[1], offset: 0n }];
}

/** Names an index as an item's name shows it: `x.0`, `x[i]`, `x[i + 1]`. */
function itemName(world: World, tuple: SkolemId, index: Term): string {
  const { name } = skolemAt(world, tuple);
  return index.variable === null ? `${name}.${index.offset}` : `${name}[${termText(world, index)}]`;
}

/**
 * The world where the tuple of unknown length has a known item at this
 * index, which the caller has found to be in bounds and different from the
 * index of each item already known. The item has the kinds of the tuple's
 * every-item summary, and nothing else is known of it: as any item no
 * question has looked at.
 */
export function withItemAt(world: World, id: SkolemId, index: Term): [World, SkolemId] {
  const skolem = skolemAt(world, id);
  const [made, item] = freshSkolem(world, itemName(world, id, index), skolem.every);
  const known = [...skolem.known, { index, item }];
  const next = withSkolem(made, id, { ...skolem, known });
  const read = { ...next, summarised: next.summarised || distinctUnknowns(skolem.known, index) };
  // A hole of the tuple's values discharges the world: none of its items lies there.
  const kept = inheritAllowed(read, id, item);
  return [kept === "unsat" ? { ...read, lost: read.lost ?? HOLE } : kept, item];
}

/**
 * The tuple of unknown length made one of known items, once the facts fix
 * its length L and the index of each known item: those are its items at
 * their positions, and each other position a fresh skolem with the kinds of
 * the every-item summary. Unchanged otherwise, or past MATERIALISED items.
 */
const MATERIALISED = 64;

export function materialise(
  world: World,
  id: SkolemId,
  names: readonly (string | null)[] = [],
): World {
  const skolem = skolemAt(world, id);
  if (skolem.length === null || skolem.items !== null || skolem.segments !== null) return world;
  const length = valueOf(world.facts, { variable: skolem.length, offset: 0n });
  if (length === null || length < 0n || length > BigInt(MATERIALISED)) return world;
  const positions = new Map<number, SkolemId>();
  for (const { index, item } of skolem.known) {
    const position = valueOf(world.facts, index);
    if (position === null) return world;
    positions.set(Number(position), item);
  }
  let next = world;
  const items: SkolemId[] = [];
  for (let position = 0; position < Number(length); position++) {
    const known = positions.get(position);
    if (known !== undefined) {
      items.push(known);
      continue;
    }
    // Every item one value: it is at each position.
    if (skolem.same !== null) {
      items.push(skolem.same);
      continue;
    }
    const name = names[position] ?? `${skolem.name}.${position}`;
    const [made, item] = freshSkolem(next, name, skolem.every);
    const kept = inheritAllowed(made, id, item);
    next = kept === "unsat" ? { ...made, lost: made.lost ?? HOLE } : kept;
    items.push(item);
  }
  return withSkolem(next, id, { ...skolem, kinds: new Set<Kind>(["tuple"]), items });
}

/** Every tuple whose length and known indices the facts fix, made one of known items. */
export function materialiseFixed(world: World): World {
  let next = world;
  for (const [id, skolem] of world.skolems) {
    if (skolem.length !== null && skolem.items === null) next = materialise(next, id);
  }
  return next;
}

/**
 * Whether the facts fix the tuple's length but not the index of each known
 * item: before it is used again, each such index is split on its position,
 * so the tuple can be made one of known items (the solver alone does not
 * find three different indices below 2 impossible). The first index
 * position question still open; "unsat" where an index can take no position
 * (each is refuted, as for three different indices in 1..2 under n = 3); or
 * null.
 */
export function positionQuestion(world: World, id: SkolemId): Question | "unsat" | null {
  const skolem = skolemAt(world, id);
  if (skolem.length === null || skolem.items !== null || skolem.segments !== null) return null;
  const length = valueOf(world.facts, { variable: skolem.length, offset: 0n });
  if (length === null || length > BigInt(MATERIALISED)) return null;
  for (const { index } of skolem.known) {
    if (valueOf(world.facts, index) !== null) continue;
    for (let position = 0n; position < length; position++) {
      const question: Question = {
        kind: "compare",
        comparison: { left: index, relation: "=", right: constant(position) },
      };
      if (askFacts(world.facts, question.comparison) === "unknown") return question;
    }
    // Not fixed, and no position open: none is possible (0 <= index < n).
    return "unsat";
  }
  return null;
}

export function askEvery(
  world: World,
  id: SkolemId,
  kinds: readonly Kind[],
): "true" | "false" | "unknown" {
  const skolem = skolemAt(world, id);
  if (!skolem.kinds.has("tuple")) return "false";
  const among = (item: SkolemId): boolean =>
    [...skolemAt(world, item).kinds].every((kind) => kinds.includes(kind));
  const items = skolem.items ?? skolem.known.map(({ item }) => item);
  if (items.some((item) => !kinds.some((kind) => skolemAt(world, item).kinds.has(kind)))) {
    return "false";
  }
  if (skolem.segments !== null) throw new Error("Every item of an append is asked of its parts.");
  if (!items.every(among)) return "unknown";
  if (skolem.items !== null) return "true";
  if ([...skolem.every].every((other) => kinds.includes(other))) return "true";
  // Every item is a known one: the length is their number.
  if (
    skolem.length !== null &&
    askFacts(world.facts, lengthIs(skolem.length, skolem.known.length)) === "true"
  ) {
    return "true";
  }
  return "unknown";
}

/**
 * Every item is of one of the kinds: so is each known item, and each item
 * read later. Where no item may be of one, every item is a known one: the
 * length is their number (their indices are different and below it).
 */
export function everyItemIs(world: World, id: SkolemId, kinds: readonly Kind[]): World | "unsat" {
  const skolem = skolemAt(world, id);
  if (skolem.segments !== null) throw new Error("Every item of an append is asked of its parts.");
  let next: World = world;
  for (const item of skolem.items ?? skolem.known.map((known) => known.item)) {
    const own = skolemAt(next, item);
    const narrowed = new Set([...own.kinds].filter((kind) => kinds.includes(kind)));
    if (narrowed.size === 0) return "unsat";
    next = withSkolem(next, item, { ...own, kinds: narrowed });
  }
  const every = new Set([...skolem.every].filter((other) => kinds.includes(other)));
  next = withSkolem(next, id, { ...skolem, every });
  if (skolem.items !== null || every.size > 0) return next;
  const made = withLength(next, id);
  if (made === "unsat") return made;
  return withFact(made[0], lengthIs(made[1], skolem.known.length));
}

/**
 * Some item is of none of the kinds. Each known item is of one (the caller
 * asks them first), so it is an item at an index of its own: a fresh index
 * skolem k with `0 <= k < n` and k different from each known index, and an
 * item there of the summary's other kinds.
 */
export function someItemIsNot(world: World, id: SkolemId, kinds: readonly Kind[]): World | "unsat" {
  const skolem = skolemAt(world, id);
  if (skolem.segments !== null || skolem.items !== null) {
    throw new Error("Only a tuple of unknown length is asked for an item at an index of its own.");
  }
  for (const { item } of skolem.known) {
    if (![...skolemAt(world, item).kinds].every((kind) => kinds.includes(kind))) {
      throw new Error("Each known item is asked about before every item is.");
    }
  }
  const others = new Set([...skolem.every].filter((other) => !kinds.includes(other)));
  if (others.size === 0) return "unsat";
  return itemOfItsOwn(world, id, others, () => []);
}

/**
 * The world with an item of the tuple of unknown length at an index of its
 * own: a fresh index k with `0 <= k < n`, different from each known index,
 * and an item there of these kinds, with these facts about it (a cell's).
 */
function itemOfItsOwn(
  world: World,
  id: SkolemId,
  kinds: ReadonlySet<Kind>,
  facts: (item: SkolemId) => readonly Comparison[],
): World | "unsat" {
  const skolem = skolemAt(world, id);
  const made = withLength(world, id);
  if (made === "unsat") return made;
  const [withN, length] = made;
  const count = skolem.known.length;
  const [indexed, index] = freshSkolem(
    withN,
    `index(${skolem.name}${count === 0 ? "" : `, ${count + 1}`})`,
    new Set<Kind>(["int"]),
  );
  const at: Term = { variable: index, offset: 0n };
  let next: World | "unsat" = withFact(indexed, { left: ZERO, relation: "<=", right: at });
  if (next !== "unsat") {
    next = withFact(next, { left: at, relation: "<", right: { variable: length, offset: 0n } });
  }
  for (const known of skolem.known) {
    if (next !== "unsat") next = withFact(next, { left: at, relation: "!=", right: known.index });
  }
  if (next === "unsat") return next;
  const [withItem, item] = freshSkolem(next, itemName(next, id, at), kinds);
  const current = skolemAt(withItem, id);
  let read: World | "unsat" = withSkolem(withItem, id, {
    ...current,
    known: [...current.known, { index: at, item }],
  });
  for (const fact of facts(item)) {
    if (read !== "unsat") read = withFact(read, fact);
  }
  if (read !== "unsat") read = inheritAllowed(read, id, item);
  if (read === "unsat") return read;
  return { ...read, summarised: read.summarised || distinctUnknowns(skolem.known, at) };
}

// Value cells of a for checked per item kind (src/cells.ts, src/each.ts).

/**
 * Whether some item of the tuple is of the kind and in the cell: yes where
 * a known item surely is, no where the tuple's items may not be there
 * (Skolem.allowed, its every-item kinds), else unknown.
 */
export function askSomeInCell(
  world: World,
  id: SkolemId,
  kind: Kind,
  cell: Cell,
): "true" | "false" | "unknown" {
  const skolem = skolemAt(world, id);
  const inCell = (item: SkolemId): boolean => {
    const { kinds } = skolemAt(world, item);
    return (
      kinds.size === 1 &&
      kinds.has(kind) &&
      cellFacts(cell, item).every((fact) => askFacts(world.facts, fact) === "true")
    );
  };
  const items = skolem.items ?? skolem.known.map(({ item }) => item);
  if (items.some(inCell)) return "true";
  if (skolem.items !== null || !skolem.every.has(kind)) return "false";
  return meetsCell(skolem.allowed?.get(kind) ?? everywhere, cell) ? "unknown" : "false";
}

/** Some item is of the kind and in the cell: one at an index of its own. */
export function someInCellIs(world: World, id: SkolemId, kind: Kind, cell: Cell): World | "unsat" {
  return itemOfItsOwn(world, id, new Set<Kind>([kind]), (item) => cellFacts(cell, item));
}

/**
 * No item is of the kind and in the cell: the tuple's items may not be
 * there (Skolem.allowed), and none of them is of the kind where nowhere is
 * left for it.
 */
export function noneInCell(world: World, id: SkolemId, kind: Kind, cell: Cell): World | "unsat" {
  const skolem = skolemAt(world, id);
  const rest = subtract(skolem.allowed?.get(kind) ?? everywhere, cell);
  const allowed = new Map(skolem.allowed ?? []).set(kind, rest);
  const every =
    rest.length === 0 ? new Set([...skolem.every].filter((other) => other !== kind)) : skolem.every;
  return withSkolem(world, id, { ...skolem, allowed, every });
}

/**
 * Whether an item read at this index makes two known items at indices that
 * are not constants: the facts then keep them apart by a disequality of two
 * unknowns, which the solver does not count (three different indices below
 * 2 are not found unsat). With one such index, or constants only, the
 * solver's answers stay exact (a disequality with a constant sharpens a
 * bound).
 */
function distinctUnknowns(known: readonly KnownItem[], index: Term): boolean {
  return index.variable !== null && known.some((item) => item.index.variable !== null);
}

/**
 * The world marked summarised where an index is a computed integer
 * (World.computed): a product or sum is related to its operands by bounds
 * only, so a split on its position may open a world no argument takes
 * (`(i * 2) = 1`).
 */
export function readAtComputed(world: World, index: Term): World {
  if (world.summarised || index.variable === null || !world.computed.has(index.variable)) {
    return world;
  }
  return { ...world, summarised: true };
}

/** A new skolem for the result of appending these tuples, none an append. */
export function appended(
  world: World,
  name: string,
  segments: readonly SkolemId[],
): [World, SkolemId] {
  const [made, id] = freshSkolem(world, name, new Set<Kind>(["tuple"]));
  const skolem = skolemAt(made, id);
  return [withSkolem(made, id, { ...skolem, segments }), id];
}

/**
 * A new skolem standing for an item of a tuple, of exactly this kind: a for
 * checked per item kind runs its body once on such an item for each kind
 * the tuple's items may be. Nothing else is known of it.
 */
export function kindItem(world: World, name: string, kind: Kind): [World, SkolemId] {
  return freshSkolem(world, name, new Set<Kind>([kind]));
}

/**
 * A new tuple skolem with as many items as the tuple, each of one of these
 * kinds and nothing else known of it: the result of a for checked per item
 * kind, one item per item of the tuple. For a tuple of unknown length, the
 * two share its length skolem (made here if need be), so a length fact
 * about one is about both, and the result is made one of known items with
 * it (materialiseFixed). For a tuple of known items, its items are fresh.
 * "unsat" where the tuple can have no length.
 */
export function sameLengthTuple(
  world: World,
  tuple: SkolemId,
  name: string,
  kinds: ReadonlySet<Kind>,
): [World, SkolemId] | "unsat" {
  const model = tupleModel(world, tuple);
  switch (model.kind) {
    case "segments":
      throw new Error("A for is checked per item kind only over a tuple of unknown length.");
    case "items": {
      let next = world;
      const items: SkolemId[] = [];
      for (const [position] of model.items.entries()) {
        const [made, item] = freshSkolem(next, `${name}.${position}`, kinds);
        next = made;
        items.push(item);
      }
      const [made, id] = freshSkolem(next, name, new Set<Kind>(["tuple"]));
      const result = withSkolem(made, id, { ...skolemAt(made, id), items, every: kinds });
      return [{ ...result, forResults: new Map(result.forResults).set(id, tuple) }, id];
    }
    case "unknown": {
      const lengthOf = withLength(world, tuple);
      if (lengthOf === "unsat") return lengthOf;
      const [withN, length] = lengthOf;
      const [made, id] = freshSkolem(withN, name, new Set<Kind>(["tuple"]));
      const shared = withSkolem(made, id, { ...skolemAt(made, id), length, every: kinds });
      return [
        { ...materialise(shared, id), forResults: new Map(shared.forResults).set(id, tuple) },
        id,
      ];
    }
  }
}

/**
 * A new tuple skolem for what a filtering for over a tuple keeps
 * (src/each.results.ts), where its filter keeps some items and drops others: a
 * length of its own, between 0 and the tuple's (World.boundedLengths), and
 * items of these kinds, among these values (Skolem.allowed), or each the
 * one value given (Skolem.same). Unless every item is that value, its items
 * are a for's summarised ones (World.forResults). "unsat" where the tuple
 * can have no length.
 */
export function boundedTuple(
  world: World,
  tuple: SkolemId,
  name: string,
  items:
    | { readonly kinds: ReadonlySet<Kind>; readonly allowed: Skolem["allowed"] }
    | { readonly same: SkolemId },
): [World, SkolemId] | "unsat" {
  const lengthOf = lengthTerm(world, tuple);
  if (lengthOf === null || lengthOf === "unsat") return "unsat";
  const [withN, length] = lengthOf;
  const [counted, count] = freshSkolem(withN, `length(${name})`, new Set<Kind>(["int"]));
  const term: Term = { variable: count, offset: 0n };
  let next: World | "unsat" = {
    ...counted,
    lengths: new Set(counted.lengths).add(count),
    boundedLengths: new Set(counted.boundedLengths).add(count),
  };
  next = withFact(next, { left: ZERO, relation: "<=", right: term });
  if (next !== "unsat") next = withFact(next, { left: term, relation: "<=", right: length });
  if (next === "unsat") return next;
  const [made, id] = freshSkolem(next, name, new Set<Kind>(["tuple"]));
  const skolem = skolemAt(made, id);
  if ("same" in items) {
    const every = skolemAt(made, items.same).kinds;
    return [withSkolem(made, id, { ...skolem, length: count, every, same: items.same }), id];
  }
  const result = withSkolem(made, id, {
    ...skolem,
    length: count,
    every: items.kinds,
    allowed: items.allowed,
  });
  return [{ ...result, forResults: new Map(result.forResults).set(id, tuple) }, id];
}

/**
 * A new tuple skolem as long as the tuple, every item of which is the one
 * value given (Skolem.same): the result of a for checked per item kind
 * whose rounds all give that value, which holds no unknown and nothing the
 * rounds made (`for (c: x) { 1 }`, `{ y + 1 }` on an outer y). Exact: the
 * value is the same on every item. It shares the tuple's length skolem, as
 * sameLengthTuple's result does; for a tuple of known items, it has the
 * value at as many positions. Null where the value has no skolem
 * (skolemFor), "unsat" where the tuple can have no length.
 */
export function sameValueTuple(
  world: World,
  tuple: SkolemId,
  name: string,
  value: Value,
  resolve: (value: Value) => Value,
): [World, SkolemId] | "unsat" | null {
  const itemOf = skolemFor(world, value, resolve);
  if (itemOf === null || itemOf === "unsat") return itemOf;
  const [withItem, item] = itemOf;
  const model = tupleModel(withItem, tuple);
  const every = skolemAt(withItem, item).kinds;
  switch (model.kind) {
    case "segments":
      throw new Error("A for is checked per item kind only over a tuple of unknown length.");
    case "items": {
      const [made, id] = freshSkolem(withItem, name, new Set<Kind>(["tuple"]));
      const items = model.items.map(() => item);
      return [withSkolem(made, id, { ...skolemAt(made, id), items, every, same: item }), id];
    }
    case "unknown": {
      const lengthOf = withLength(withItem, tuple);
      if (lengthOf === "unsat") return lengthOf;
      const [withN, length] = lengthOf;
      const [made, id] = freshSkolem(withN, name, new Set<Kind>(["tuple"]));
      const shared = withSkolem(made, id, { ...skolemAt(made, id), length, every, same: item });
      return [materialise(shared, id), id];
    }
  }
}

/**
 * `index - length` as a term: exact where the length is a constant, else a
 * computed integer (World.computed) with the bounds the zone gives the
 * difference. The same difference is the same skolem, so a step that asks
 * about it and runs again finds the skolem it asked about.
 */
export function indexPast(world: World, index: Term, length: Term): [World, Term] {
  if (length.variable === null) return [world, shifted(index, -length.offset)];
  for (const [id, { operator, left, right }] of world.computed) {
    if (operator === "-" && sameTerm(left, index) && sameTerm(right, length)) {
      return [world, { variable: id, offset: 0n }];
    }
  }
  const [made, difference] = computedInteger(
    world,
    `(${termText(world, index)} - ${termText(world, length)})`,
    { operator: "-", left: index, right: length },
  );
  return [{ ...made, summarised: true }, integerTerm(difference)];
}

function sameTerm(left: Term, right: Term): boolean {
  return left.variable === right.variable && left.offset === right.offset;
}

/**
 * A skolem standing for a known value, so that it can be a part of an
 * append: itself for a skolem, one that reads as the value for an integer
 * or a character (Skolem.constant), one of these items for a tuple. Null for anything else (an
 * unknown, a function, a reference), which no world-side fact describes.
 */
export function skolemFor(
  world: World,
  value: Value,
  resolve: (value: Value) => Value,
): [World, SkolemId] | "unsat" | null {
  const resolved = resolve(value);
  switch (resolved.kind) {
    case "skolem": {
      if (resolved.offset === 0n) return [world, resolved.id];
      const [made, id] = freshSkolem(
        world,
        skolemText(world, resolved.id, resolved.offset),
        new Set<Kind>(["int"]),
      );
      const fixed = withFact(made, {
        left: { variable: id, offset: 0n },
        relation: "=",
        right: integerTerm(resolved),
      });
      return fixed === "unsat" ? fixed : [fixed, id];
    }
    case "integer":
    case "char": {
      // A known value stays one: the skolem reads as it, with no fact.
      const integer = resolved.kind === "integer";
      const [made, id] = freshSkolem(
        world,
        integer ? String(resolved.value) : charText(resolved.value),
        new Set<Kind>([integer ? "int" : "char"]),
      );
      return [withSkolem(made, id, { ...skolemAt(made, id), constant: resolved }), id];
    }
    case "tuple": {
      let next = world;
      const items: SkolemId[] = [];
      for (const item of resolved.items) {
        const made = skolemFor(next, item, resolve);
        if (made === null || made === "unsat") return made;
        [next] = made;
        items.push(made[1]);
      }
      const [made, id] = freshSkolem(next, "(…)", new Set<Kind>(["tuple"]));
      return [withSkolem(made, id, { ...skolemAt(made, id), items }), id];
    }
    default:
      return null;
  }
}
