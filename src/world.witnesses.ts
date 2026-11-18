/*
 * Witnesses (docs/verify.md, "An example for every finding"): arguments a
 * world's assumptions allow, as funl source, drawn from its facts and the
 * kinds and values it leaves open. Replay runs them, and a finding shows
 * the first.
 */
import { comparisons, difference, holds, variables } from "./solver.ts";
import type { Comparison, Term } from "./solver.ts";
import { unreachable } from "./ast.ts";
import { charText, literalCodePoints, stringText, tokenize } from "./lexer.ts";
import { ParseError } from "./source.ts";
import type { SkolemId } from "./runtime.ts";
import { contains, endsWithin } from "./cells.ts";
import type { Intervals } from "./cells.ts";
import {
  everyKind,
  ARGUMENT,
  skolemAt,
  isCharacter,
  characterTerm,
  MAX_CODE_POINT,
} from "./world.state.ts";
import type { Kind, Skolem, Computation, World } from "./world.state.ts";
import { questionSkolems } from "./world.ts";

/** Witnesses drawn from one world: near zero, at each end of its bounds, and inside. */
const WITNESSES = 4;
/** Assignments tried for one witness before giving up on it. */
const WITNESS_TRIES = 20_000;
/** How far past a bound, or from zero, a witness goes where nothing bounds it. */
const WITNESS_REACH = 50n;

export type Witnesses =
  | { readonly kind: "found"; readonly arguments: readonly string[] }
  /** No argument can be written for the world, and why. */
  | { readonly kind: "none"; readonly reason: string };

/**
 * Arguments the world's assumptions allow, as funl source: `7`, `(0, -1)`.
 * They make a path condition concrete, and let a test replay the world on
 * the ordinary machine. The integers solve the facts: each is taken from the
 * bounds the facts give against those already chosen, the first witness
 * nearest zero and the others at the ends of the bounds and inside them, and
 * a computed skolem is computed, so facts about `x * 2` are checked on real
 * values. What the assumptions leave open is varied too: a value never
 * asked about is an integer in one witness and a tuple or a function in
 * others, and a tuple holds functions in some.
 */
export function witnesses(world: World, wanted = WITNESSES): Witnesses {
  if (world.results.size > 0) {
    return {
      kind: "none",
      reason: "its path assumes the result of a call taken by its declaration",
    };
  }
  // A call taken by a declaration leaves no result where the declared
  // effect is <fails>, or the world is discharged; the path is still one
  // the declaration chose, not the argument. `f[y]` taken as failing by f's
  // own <fails>, which f breaks, gave a witness whose run is stuck.
  if (world.relies.size > 0) {
    return { kind: "none", reason: "its path takes a call by a declaration" };
  }
  if (world.ascribed.size > 0) {
    return { kind: "none", reason: "its path forgets the value of an ascription" };
  }
  if (world.typeResults.size > 0) {
    return { kind: "none", reason: "its path takes a call to an unknown type as <decides>" };
  }
  if (asksOfForItems(world)) {
    return {
      kind: "none",
      reason: "its path asks about an item of a for's tuple, of which only the kinds are kept",
    };
  }
  const found: string[] = [];
  let reason = "no integers satisfying its facts were found";
  for (let strategy = 0; strategy < wanted; strategy++) {
    const values = integers(world, strategy);
    if (values === null) continue;
    const text = skolemSource(world, ARGUMENT, values, strategy);
    const tooLong = [...world.lengths].some((length) => (values.get(length) ?? 0n) > 1_000n);
    if (text === null) {
      reason = tooLong
        ? "its tuple is longer than a witness writes (over 1,000 items)"
        : "it needs a reference from outside the call, which has no source";
    } else if (!found.includes(text)) found.push(text);
  }
  return found.length > 0 ? { kind: "found", arguments: found } : { kind: "none", reason };
}

/**
 * Whether the path asked about an item of a for's summarised tuple
 * (World.forResults), about what was derived from one, or whether every
 * item is of a kind: the argument does not determine those items, so the
 * facts about them are not the argument's. The tuple's own length is the
 * tuple's it ran over, so a question about it keeps the witnesses.
 */
function asksOfForItems(world: World): boolean {
  if (world.forResults.size === 0) return false;
  const derived = forItemsAndDerived(world);
  return world.asked.some(
    ({ question }) =>
      questionSkolems(question).some((id) => derived.has(id)) ||
      (question.kind === "every" && world.forResults.has(question.skolem)),
  );
}

/**
 * The items of the for's summarised tuples, and every skolem derived from
 * one, closed under: the items and known items of a tuple in the set, and
 * its length skolem (an item may be a tuple of unknown length); an append
 * with a part in the set; a computed integer with an operand in the set;
 * a skolem the facts tie to one at a fixed distance (`r.0 + 1` made a
 * skolem of its own to be appended); a summarised tuple whose own
 * source is in the set (a for over an item of another for's tuple), with
 * its length; and any tuple whose length skolem is in the set (one every
 * item of which is one value, as long as a derived tuple). A summarised tuple whose source is outside the set is not in
 * it, nor is its length, shared with that source and exact.
 */
function forItemsAndDerived(world: World): Set<SkolemId> {
  const derived = new Set<SkolemId>();
  /** The length of a summarised tuple whose source is not derived: exact. */
  const exactLength = (id: SkolemId): boolean =>
    [...world.forResults.keys()].some(
      (result) => !derived.has(result) && skolemAt(world, result).length === id,
    );
  const add = (id: SkolemId | null): boolean => {
    if (id === null || derived.has(id)) return false;
    // A summarised tuple enters only through its source (below).
    if (world.forResults.has(id) || exactLength(id)) return false;
    derived.add(id);
    return true;
  };
  for (const id of world.forResults.keys()) {
    const skolem = skolemAt(world, id);
    for (const item of [...(skolem.items ?? []), ...skolem.known.map((known) => known.item)]) {
      add(item);
    }
  }
  // The length a filtering for's tuple has of its own: how many items the
  // filter keeps, which no argument fixes.
  for (const length of world.boundedLengths) derived.add(length);
  const tied = variables(world.facts);
  let grew = true;
  while (grew) {
    grew = false;
    for (const [result, source] of world.forResults) {
      if (derived.has(source) && !derived.has(result)) {
        derived.add(result);
        grew = true;
      }
    }
    for (const id of derived) {
      const skolem = skolemAt(world, id);
      for (const part of [
        ...(skolem.items ?? []),
        ...skolem.known.map((known) => known.item),
        skolem.length,
      ]) {
        grew = add(part) || grew;
      }
    }
    for (const [id, skolem] of world.skolems) {
      if (skolem.segments?.some((part) => derived.has(part)) === true) grew = add(id) || grew;
      // A tuple as long as a derived one (a for's tuple over it, every item
      // one value): its length, and a question about it, is derived too.
      if (skolem.length !== null && derived.has(skolem.length) && !derived.has(id)) {
        if (world.forResults.has(id)) {
          derived.add(id);
          grew = true;
        } else grew = add(id) || grew;
      }
    }
    for (const [id, { left, right }] of [...world.computed].sort(([a], [b]) => a - b)) {
      const operands = [left.variable, right.variable];
      if (operands.some((operand) => operand !== null && derived.has(operand))) {
        grew = add(id) || grew;
      }
    }
    for (const other of tied) {
      if (derived.has(other)) continue;
      const fixed = [...derived].some((id) => {
        const { min, max } = difference(
          world.facts,
          { variable: other, offset: 0n },
          { variable: id, offset: 0n },
        );
        return min !== null && min === max;
      });
      if (fixed) grew = add(other) || grew;
    }
  }
  return derived;
}

/** The first witness: the one a finding shows. */
export function witness(world: World): string | null {
  const found = witnesses(world, 1);
  return found.kind === "found" ? (found.arguments[0] ?? null) : null;
}

/** Integers for the skolems the facts and computations mention, or null when none are found. */
function integers(world: World, strategy: number): Map<SkolemId, bigint> | null {
  const facts = comparisons(world.facts);
  const mentioned = new Set<SkolemId>(variables(world.facts));
  for (const [id, { left, right }] of world.computed) {
    mentioned.add(id);
    for (const term of [left, right]) if (term.variable !== null) mentioned.add(term.variable);
  }
  // A computed skolem comes after its operands, so ascending order computes it from them.
  const ids = [...mentioned].sort((a, b) => a - b);
  const values = new Map<SkolemId, bigint>();
  const valueOfTerm = (term: Term): bigint | null => {
    if (term.variable === null) return term.offset;
    const value = values.get(term.variable);
    return value === undefined ? null : value + term.offset;
  };
  const consistent = (): boolean =>
    facts.every((fact) => {
      const decided = valueOfTerm(fact.left) !== null && valueOfTerm(fact.right) !== null;
      return !decided || holds(fact, (variable) => values.get(variable) ?? 0n);
    });
  let tries = 0;
  const assign = (position: number): boolean => {
    const id = ids[position];
    if (id === undefined) return true;
    const computation = world.computed.get(id);
    const candidates = keptTo(
      world,
      id,
      computation !== undefined
        ? [calculated(computation, valueOfTerm)]
        : isCharacter(world, id)
          ? candidateCharacters(facts, id, valueOfTerm, strategy)
          : world.lengths.has(id)
            ? candidateLengths(facts, id, valueOfTerm, strategy)
            : candidateIntegers(facts, id, valueOfTerm, strategy),
    );
    for (const candidate of candidates) {
      if (candidate === null || tries++ > WITNESS_TRIES) break;
      values.set(id, candidate);
      if (consistent() && assign(position + 1)) return true;
    }
    values.delete(id);
    return false;
  };
  return assign(0) ? values : null;
}

function calculated(
  { operator, left, right }: Computation,
  valueOfTerm: (term: Term) => bigint | null,
): bigint | null {
  const [a, b] = [valueOfTerm(left), valueOfTerm(right)];
  if (a === null || b === null) return null;
  switch (operator) {
    case "+":
      return a + b;
    case "-":
      return a - b;
    case "*":
      return a * b;
    default:
      return unreachable(operator);
  }
}

/**
 * Candidates for a skolem that lies among some values only (Skolem.allowed,
 * an item of a tuple some cells of which hold none): those of them in the
 * values, and the ends of the values' intervals first.
 */
function keptTo(
  world: World,
  id: SkolemId,
  candidates: readonly (bigint | null)[],
): (bigint | null)[] {
  const skolem = skolemAt(world, id);
  const [kind] = skolem.kinds;
  const set = kind === undefined || skolem.kinds.size !== 1 ? undefined : skolem.allowed?.get(kind);
  if (set === undefined) return [...candidates];
  const ends = endsWithin(set, null, null).filter((value) => kind !== "char" || writable(value));
  return [...ends, ...candidates].filter(
    (value): value is bigint => value !== null && contains(set, value),
  );
}

/**
 * Values to try for one skolem, given those already chosen: within the
 * bounds the facts give against them (the facts are closed, so for plain
 * difference constraints any value there extends to the rest). The strategy
 * picks which comes first: nearest zero, the low end, the high end, inside.
 */
function candidateIntegers(
  facts: readonly Comparison[],
  id: SkolemId,
  valueOfTerm: (term: Term) => bigint | null,
  strategy: number,
): bigint[] {
  const { low, high } = boundsAgainst(facts, id, valueOfTerm);
  const nearest = low !== null && low > 0n ? low : high !== null && high < 0n ? high : 0n;
  const bottom = low ?? (high !== null && high < 0n ? high : 0n) - WITNESS_REACH;
  const top = high ?? (low !== null && low > 0n ? low : 0n) + WITNESS_REACH;
  const ordered = [nearest, bottom, top, bottom + 1n, top - 1n, nearest + 1n, nearest - 1n];
  const allowed = [...new Set(ordered)].filter(
    (value) => (low === null || value >= low) && (high === null || value <= high),
  );
  const first = strategy % Math.max(allowed.length, 1);
  return [...allowed.slice(first), ...allowed.slice(0, first)];
}

/**
 * Lengths to try for a tuple's length skolem: the shortest the facts allow
 * first, then up to three more, so that a world whose tuple may be empty is
 * also replayed on tuples that are not. The strategy picks which comes first.
 */
function candidateLengths(
  facts: readonly Comparison[],
  id: SkolemId,
  valueOfTerm: (term: Term) => bigint | null,
  strategy: number,
): bigint[] {
  const { low, high } = boundsAgainst(facts, id, valueOfTerm);
  const shortest = low !== null && low > 0n ? low : 0n;
  const allowed = [0n, 1n, 2n, 3n]
    .map((more) => shortest + more)
    .filter((value) => high === null || value <= high);
  const first = strategy % Math.max(allowed.length, 1);
  return [...allowed.slice(first), ...allowed.slice(0, first)];
}

/** Characters past ASCII a witness tries where the facts put a character there. */
const BEYOND_ASCII: readonly string[] = ["é", "λ", "€", "😀"];

/** Printable characters a witness tries for a character skolem the facts leave open. */
const PRINTABLE: readonly string[] = Array.from(
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789",
);

/**
 * Code points to try for a character skolem: the one the facts pin it to
 * (an equation with a character, or with a character chosen already), or
 * else printable characters; the disequalities are checked on them as they
 * are chosen. The facts hold no bounds of their own on a character, so a
 * pinned value is a real character, and an open one may be any.
 */
function candidateCharacters(
  facts: readonly Comparison[],
  id: SkolemId,
  valueOfTerm: (term: Term) => bigint | null,
  strategy: number,
): bigint[] {
  const { low, high } = boundsAgainst(facts, id, valueOfTerm);
  if (low !== null && low === high) return writable(low) ? [low] : [];
  // The low end of the bounds, where a literal can write the character
  // there (`ord(c) > 200` is 'É'), then letters and digits, a few
  // characters past ASCII, and the high end (`ord(c) < 48` is '/'), inside
  // them.
  const points = [
    ...(low === null ? [] : [low]),
    ...PRINTABLE.map((character) => characterTerm(character).offset),
    ...BEYOND_ASCII.map((character) => characterTerm(character).offset),
    ...(high === null ? [] : [high]),
  ].filter((value) => (low === null || value >= low) && (high === null || value <= high));
  const unique = [...new Set(points)].filter(writable);
  const first = strategy % Math.max(unique.length, 1);
  return [...unique.slice(first), ...unique.slice(0, first)];
}

/**
 * Whether a code point is a character a witness can write as a literal
 * that reads back as it: never a wrong witness, rather none.
 */
function writable(point: bigint): boolean {
  if (point < 0n || point > MAX_CODE_POINT || (point >= 0xd800n && point <= 0xdfffn)) {
    return false;
  }
  const character = String.fromCodePoint(Number(point));
  // A literal cannot hold a control character: the lexer rejects it, and
  // such a character has no witness.
  try {
    return sourceCharacter(charText(character)) === character;
  } catch (error) {
    if (error instanceof ParseError) return false;
    throw error;
  }
}

/** The bounds the facts give one skolem against the values already chosen. */
function boundsAgainst(
  facts: readonly Comparison[],
  id: SkolemId,
  valueOfTerm: (term: Term) => bigint | null,
): { readonly low: bigint | null; readonly high: bigint | null } {
  let low: bigint | null = null;
  let high: bigint | null = null;
  for (const { left, relation, right } of facts) {
    if (relation !== "<=") continue;
    if (left.variable === id && right.variable !== id) {
      const bound = valueOfTerm(right);
      if (bound !== null && (high === null || bound - left.offset < high)) {
        high = bound - left.offset;
      }
    }
    if (right.variable === id && left.variable !== id) {
      const bound = valueOfTerm(left);
      if (bound !== null && (low === null || bound - right.offset > low)) {
        low = bound - right.offset;
      }
    }
  }
  return { low, high };
}

/** The character a witness's source text writes, or null when it is not one character literal. */
function sourceCharacter(text: string): string | null {
  const [token, end] = tokenize(text);
  if (token?.kind !== "char" || end?.kind !== "eof") return null;
  return literalCodePoints(token)[0] ?? null;
}

/** A skolem as source, under the integers chosen; null when no source can stand for it. */
function skolemSource(
  world: World,
  id: SkolemId,
  values: ReadonlyMap<SkolemId, bigint>,
  strategy: number,
): string | null {
  const skolem = skolemAt(world, id);
  if (skolem.items !== null) {
    const items = skolem.items.map((item) => skolemSource(world, item, values, strategy));
    if (items.some((item) => item === null)) return null;
    // A tuple of characters is written as the string it is: ('a', 'b') as "ab".
    const characters = items.map((item) => (item === null ? null : sourceCharacter(item)));
    // So is `()` where every item is assumed a character: "".
    const string = characters.length > 0 || (skolem.every.size === 1 && skolem.every.has("char"));
    if (string && characters.every((character) => character !== null)) {
      return stringText(characters);
    }
    return `(${items.join(", ")}${items.length === 1 ? "," : ""})`;
  }
  if (skolem.segments !== null) return null;
  // A tuple of unknown length the world knows something of: its length and
  // items as the facts and the summary allow. One it knows nothing of is
  // drawn among the kinds below, as before.
  if (skolem.length !== null || skolem.every.size < everyKind.size) {
    return unknownLengthSource(world, skolem, values, strategy);
  }
  const value = values.get(id);
  if (value !== undefined) {
    return isCharacter(world, id) ? charText(String.fromCodePoint(Number(value))) : String(value);
  }
  // Whatever the assumptions leave open: each kind in turn, and tuples holding functions.
  const options: string[] = [];
  if (skolem.kinds.has("int")) options.push(["0", "1", "-2", "7"][strategy % 4] ?? "0");
  const tuples = ["()", "(((q: any) => q),)", "(0, (1, 2))", "(1, 2, 3)"].filter(
    (_, length) => !skolem.notLengths.has(length),
  );
  const [shortest, ...longer] = skolem.kinds.has("tuple") ? tuples : [];
  if (shortest !== undefined) options.push(shortest);
  // A function that is not a type declares <iterates>.
  if (skolem.kinds.has("function")) {
    options.push(skolem.type === false ? "((q: any)<iterates> => q)" : "((q: any) => q)");
  }
  options.push(...longer);
  // Last, so that witnesses of a value never asked about stay as they were.
  if (skolem.kinds.has("char"))
    options.push(charText(PRINTABLE[strategy % PRINTABLE.length] ?? "a"));
  return options[strategy % Math.max(options.length, 1)] ?? null;
}

/**
 * A tuple of unknown length as source: as long as the integers make its
 * length, each known item at the position its index takes, and each other
 * position a value of a kind the every-item summary allows, varied by the
 * strategy and the position. A tuple of characters is written as a string.
 */
function unknownLengthSource(
  world: World,
  skolem: Skolem,
  values: ReadonlyMap<SkolemId, bigint>,
  strategy: number,
): string | null {
  // Without a length skolem, the shortest length not excluded, then longer ones.
  const length =
    skolem.length === null
      ? shortestAllowed(skolem.notLengths) + BigInt(strategy % 4)
      : values.get(skolem.length);
  if (length === undefined || length < 0n || length > 1_000n) return null;
  if (skolem.length === null && skolem.notLengths.has(Number(length))) return null;
  const at = new Map<bigint, SkolemId>();
  for (const { index, item } of skolem.known) {
    const position = index.variable === null ? index.offset : (values.get(index.variable) ?? null);
    if (position === null) return null;
    at.set(index.variable === null ? position : position + index.offset, item);
  }
  const items: string[] = [];
  for (let position = 0n; position < length; position++) {
    const known = at.get(position);
    const item =
      known === undefined
        ? fillerSource(skolem.every, skolem.allowed, strategy + Number(position))
        : skolemSource(world, known, values, strategy);
    if (item === null) return null;
    items.push(item);
  }
  const characters = items.map(sourceCharacter);
  if (characters.every((character) => character !== null)) {
    // Every item a character, or none at all where the summary says only characters.
    if (characters.length > 0 || (skolem.every.size === 1 && skolem.every.has("char"))) {
      return stringText(characters.filter((character) => character !== null));
    }
  }
  return `(${items.join(", ")}${items.length === 1 ? "," : ""})`;
}

function shortestAllowed(excluded: ReadonlySet<number>): bigint {
  let length = 0;
  while (excluded.has(length)) length++;
  return BigInt(length);
}

/** A value of one of these kinds, for an item no question looked at; null where none can be written. */
function fillerSource(
  kinds: ReadonlySet<Kind>,
  allowed: ReadonlyMap<Kind, Intervals> | null,
  strategy: number,
): string | null {
  const options: string[] = [];
  // Where the tuple's items may only be some integers or characters
  // (Skolem.allowed), a filler is one of those: the ends of their
  // intervals, or the usual values where they lie there.
  const kept = (kind: Kind, usual: readonly bigint[]): bigint[] => {
    const set = allowed?.get(kind);
    if (set === undefined) return [...usual];
    return [...usual, ...endsWithin(set, null, null)].filter((value) => contains(set, value));
  };
  if (kinds.has("char")) {
    const points = kept(
      "char",
      PRINTABLE.map((character) => characterTerm(character).offset),
    ).filter(writable);
    const point = points[strategy % Math.max(points.length, 1)];
    if (point !== undefined) options.push(charText(String.fromCodePoint(Number(point))));
  }
  if (kinds.has("int")) {
    const values = kept("int", [0n, 1n, -2n, 7n]);
    const value = values[strategy % Math.max(values.length, 1)];
    if (value !== undefined) options.push(String(value));
  }
  if (kinds.has("tuple")) options.push("()");
  if (kinds.has("function")) options.push("((q: any) => q)");
  return options[strategy % Math.max(options.length, 1)] ?? null;
}
