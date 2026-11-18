/*
 * Value cells of a for checked per item kind (docs/verify.md, "A for over a
 * tuple of unknown length"). An integer or a character item is a point on
 * the line of integers (a character as its code point). A round of the for
 * may ask its item a comparison with a constant; the round is then split in
 * two, one per side, each on an item that lies in its own cell from the
 * start. A cell is an interval with some points left out (`c ≠ 'a'`);
 * cells of one kind partition the line.
 *
 * What a tuple's items may be, once some cells are known to hold none of
 * them, is a set of disjoint intervals (Intervals), not always convex.
 */
import type { Comparison, Relation } from "./solver.ts";

/** The integers from low to high, an end null where the line goes on. */
export interface Interval {
  readonly low: bigint | null;
  readonly high: bigint | null;
}

/** An interval with some points left out: what a round's item may be. */
export interface Cell extends Interval {
  /** Points inside the interval the cell leaves out, ascending. */
  readonly excluded: readonly bigint[];
}

/** Disjoint intervals, in ascending order. */
export type Intervals = readonly Interval[];

export const wholeLine: Cell = { low: null, high: null, excluded: [] };

/** Whether two cells hold the same values. */
export function sameCell(one: Cell, other: Cell): boolean {
  return (
    one.low === other.low &&
    one.high === other.high &&
    one.excluded.length === other.excluded.length &&
    one.excluded.every((point, at) => point === other.excluded[at])
  );
}

/** A condition on an item: `item < 48`, `item = 97`, `item ≠ 5`. */
export interface Condition {
  readonly relation: Relation | ">" | ">=";
  readonly value: bigint;
}

/** Whether a cell holds no integer. */
function isEmpty(cell: Cell): boolean {
  if (cell.low !== null && cell.high !== null) {
    if (cell.low > cell.high) return true;
    return cell.high - cell.low + 1n === BigInt(cell.excluded.length);
  }
  return false;
}

function within(interval: Interval, value: bigint): boolean {
  return (
    (interval.low === null || value >= interval.low) &&
    (interval.high === null || value <= interval.high)
  );
}

/** The cell narrowed to an interval, its excluded points kept where they still lie. */
function narrowed(cell: Cell, low: bigint | null, high: bigint | null): Cell | null {
  const lower = low === null ? cell.low : cell.low === null || low > cell.low ? low : cell.low;
  const upper =
    high === null ? cell.high : cell.high === null || high < cell.high ? high : cell.high;
  const result: Cell = {
    low: lower,
    high: upper,
    excluded: cell.excluded.filter((point) => within({ low: lower, high: upper }, point)),
  };
  return isEmpty(result) ? null : result;
}

/** The cell without one more point. */
function without(cell: Cell, point: bigint): Cell | null {
  if (!within(cell, point) || cell.excluded.includes(point)) return cell;
  const excluded = [...cell.excluded, point].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  const result: Cell = { ...cell, excluded };
  return isEmpty(result) ? null : result;
}

/**
 * A cell split by a condition: the part where it holds, and the part where
 * it does not; null for a part that holds no integer.
 */
export function splitCell(cell: Cell, condition: Condition): [Cell | null, Cell | null] {
  const { relation, value } = condition;
  switch (relation) {
    case "<":
      return [narrowed(cell, null, value - 1n), narrowed(cell, value, null)];
    case "<=":
      return [narrowed(cell, null, value), narrowed(cell, value + 1n, null)];
    case ">":
      return [narrowed(cell, value + 1n, null), narrowed(cell, null, value)];
    case ">=":
      return [narrowed(cell, value, null), narrowed(cell, null, value - 1n)];
    case "=": {
      const point = within(cell, value) && !cell.excluded.includes(value);
      return [point ? { low: value, high: value, excluded: [] } : null, without(cell, value)];
    }
    case "!=": {
      const [equal, other] = splitCell(cell, { relation: "=", value });
      return [other, equal];
    }
  }
}

/**
 * The comparisons that place an item in a cell, as facts of the zone:
 * `low ≤ item`, `item ≤ high`, `item ≠ p` for each point left out.
 */
export function cellFacts(cell: Cell, item: number): Comparison[] {
  const term = { variable: item, offset: 0n };
  const constant = (value: bigint) => ({ variable: null, offset: value });
  return [
    ...(cell.low === null
      ? []
      : [{ left: constant(cell.low), relation: "<=" as const, right: term }]),
    ...(cell.high === null
      ? []
      : [{ left: term, relation: "<=" as const, right: constant(cell.high) }]),
    ...cell.excluded.map((point) => ({
      left: term,
      relation: "!=" as const,
      right: constant(point),
    })),
  ];
}

/** The cell as intervals. */
export function cellIntervals(cell: Cell): Intervals {
  const parts: Interval[] = [];
  let low = cell.low;
  for (const point of cell.excluded) {
    if (low === null || low <= point - 1n) parts.push({ low, high: point - 1n });
    low = point + 1n;
  }
  if (low === null || cell.high === null || low <= cell.high) parts.push({ low, high: cell.high });
  return parts;
}

/** The whole line, as intervals. */
export const everywhere: Intervals = [{ low: null, high: null }];

/** The intervals without a cell's points. */
export function subtract(set: Intervals, cell: Cell): Intervals {
  const removed = cellIntervals(cell);
  let rest: Interval[] = [...set];
  for (const hole of removed) {
    rest = rest.flatMap((part): Interval[] => {
      // Below the hole, and above it.
      const below: Interval | null =
        hole.low === null
          ? null
          : part.low === null || part.low <= hole.low - 1n
            ? { low: part.low, high: minHigh(part.high, hole.low - 1n) }
            : null;
      const above: Interval | null =
        hole.high === null
          ? null
          : part.high === null || part.high >= hole.high + 1n
            ? { low: maxLow(part.low, hole.high + 1n), high: part.high }
            : null;
      return [below, above].filter(
        (piece): piece is Interval =>
          piece !== null && (piece.low === null || piece.high === null || piece.low <= piece.high),
      );
    });
  }
  return rest;
}

function minHigh(high: bigint | null, other: bigint): bigint {
  return high === null || other < high ? other : high;
}

function maxLow(low: bigint | null, other: bigint): bigint {
  return low === null || other > low ? other : low;
}

/** Whether some integer from low to high lies in the intervals. */
export function meets(set: Intervals, low: bigint | null, high: bigint | null): boolean {
  return set.some(
    (part) =>
      (part.low === null || high === null || part.low <= high) &&
      (part.high === null || low === null || part.high >= low),
  );
}

/** Whether some integer of the cell lies in the intervals. */
export function meetsCell(set: Intervals, cell: Cell): boolean {
  return cellIntervals(cell).some((part) => meets(set, part.low, part.high));
}

/** Whether a value lies in the intervals. */
export function contains(set: Intervals, value: bigint): boolean {
  return set.some((part) => within(part, value));
}

/** The smallest interval holding all of them, or null for none. */
export function hull(set: Intervals): Interval | null {
  const [first] = set;
  const last = set.at(-1);
  if (first === undefined || last === undefined) return null;
  return { low: first.low, high: last.high };
}

/** The ends of each interval within low..high: values a witness may take. */
export function endsWithin(set: Intervals, low: bigint | null, high: bigint | null): bigint[] {
  return set.flatMap((part) =>
    [part.low, part.high].filter(
      (end): end is bigint =>
        end !== null && (low === null || end >= low) && (high === null || end <= high),
    ),
  );
}

/** `5`, `5 and 7`, `5, 6 and 7`. */
function pointsText(points: readonly bigint[]): string {
  const texts = points.map(String);
  const last = texts.at(-1) ?? "";
  return texts.length <= 1 ? last : `${texts.slice(0, -1).join(", ")} and ${last}`;
}

/** The interval of a cell, `48..57`, `..47`, `58..`, or `97`. */
function rangeText(cell: Cell): string {
  return cell.low !== null && cell.low === cell.high
    ? String(cell.low)
    : `${cell.low ?? ""}..${cell.high ?? ""}`;
}

/** A cell as a label shows it: `48..57`, `48..57 but not 50`, `any but 48 and 57`, `97`. */
export function cellText(cell: Cell): string {
  if (cell.excluded.length === 0) return rangeText(cell);
  if (cell.low === null && cell.high === null) return `any but ${pointsText(cell.excluded)}`;
  return `${rangeText(cell)} but not ${pointsText(cell.excluded)}`;
}

/**
 * Where an item of a kind lies, as a question about it reads after the
 * kind: `equal to 5`, `other than 5 and 7`, `in 48..57 but not 50`; for a
 * character by its code point, `with code point 48`, `with any code point
 * but 48 and 57`.
 */
export function cellPhrase(cell: Cell, character: boolean): string {
  const single = cell.low !== null && cell.low === cell.high;
  const anyBut = cell.low === null && cell.high === null && cell.excluded.length > 0;
  const holes = cell.excluded.length === 0 ? "" : ` but not ${pointsText(cell.excluded)}`;
  if (character) {
    if (single) return `with code point ${rangeText(cell)}`;
    if (anyBut) return `with any code point but ${pointsText(cell.excluded)}`;
    return `with code point in ${rangeText(cell)}${holes}`;
  }
  if (single) return `equal to ${rangeText(cell)}`;
  if (anyBut) return `other than ${pointsText(cell.excluded)}`;
  return `in ${rangeText(cell)}${holes}`;
}
