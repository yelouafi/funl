import type { BuiltinName, Expression, Pattern } from "./ast.ts";

/**
 * The static side of a value, for inference shown beside the run: a shape is a
 * set of values, as a Verse type is. `int | (int, int)` holds integers and
 * pairs of integers; `any` holds every value and the empty union none. Unions
 * are kept in a normal form: integers, characters, at most one tuple per arity (whose
 * items are joined), tuples of any length (`[]t`, Verse's array notation),
 * functions and references.
 */
export type Shape =
  | {
      readonly kind: "any";
      /**
       * A value from outside a verify: its unknown argument (a skolem), a part
       * of it, or a contract's result there. Verify trusts it to keep a
       * contract and takes it as ground. A join with anything but plain data
       * loses this, and so does widening: what the analysis lost track of is
       * plain any.
       */
      readonly external?: true;
    }
  | Union;

export interface Union {
  readonly kind: "union";
  readonly int: boolean;
  /** Characters; a string is a tuple of them (see the char atom). */
  readonly char: boolean;
  /** Fixed-length tuples, at most one per arity, sorted by arity. */
  readonly tuples: readonly (readonly Shape[])[];
  /** Tuples of any length whose items have this shape. */
  readonly array: Shape | null;
  /** Known callees, or "unknown" for a function the analysis cannot see into. */
  readonly functions: readonly Callee[] | "unknown" | null;
  /**
   * References, as the allocation sites they may come from (abstract heap
   * locations), or "unknown" for any reference.
   */
  readonly reference: readonly number[] | "unknown" | null;
}

/** A function the analysis can follow into: a builtin, or a lambda and the cells it captured. */
export type Callee =
  | { readonly kind: "builtin"; readonly name: BuiltinName }
  | { readonly kind: "closure"; readonly closure: Closure };

export interface Closure {
  readonly lambda: Expression;
  /** The lambda and the cells it captured: closures with the same key are the same callee. */
  readonly key: string;
  readonly parameter: Pattern;
  readonly body: Expression;
  /** Names to the analysis cells they had where the lambda was created. */
  readonly environment: ReadonlyMap<string, number>;
}

/** Deeper parts are widened to any, so recursion over growing tuples ends. */
const DEPTH_LIMIT = 4;
/** A shape has at most this many parts; past it, parts are widened to any. */
const SIZE_LIMIT = 256;
/** More known callees than this become an unknown function. */
const CALLEE_LIMIT = 6;

export const anyShape: Shape = { kind: "any" };
export const externalShape: Shape = { kind: "any", external: true };

export function isExternal(shape: Shape): boolean {
  return shape.kind === "any" && shape.external === true;
}

/** Data with no function or reference in it, external parts allowed: joining it keeps trust. */
function plainData(shape: Shape): boolean {
  if (shape.kind === "any") return shape.external === true;
  if (shape.functions !== null || shape.reference !== null) return false;
  return (
    shape.tuples.every((items) => items.every(plainData)) &&
    (shape.array === null || plainData(shape.array))
  );
}

/** The shape with each any part in it external: what an external value of that shape holds. */
function externalized(shape: Shape): Shape {
  if (shape.kind === "any") return externalShape;
  return {
    ...shape,
    tuples: shape.tuples.map((items) => items.map(externalized)),
    array: shape.array === null ? null : externalized(shape.array),
  };
}

export const none: Union = {
  kind: "union",
  int: false,
  char: false,
  tuples: [],
  array: null,
  functions: null,
  reference: null,
};

export const intShape: Shape = { ...none, int: true };

export const charShape: Shape = { ...none, char: true };

export function tupleShape(items: readonly Shape[]): Shape {
  return items.some(isEmpty) ? none : limit({ ...none, tuples: [items] });
}

/** Tuples of any length; with no possible item, only `()`. */
export function arrayShape(item: Shape): Shape {
  return isEmpty(item) ? tupleShape([]) : limit({ ...none, array: item });
}

/** Tuples of any length and any items: what `+` must be given to append. */
export const anyTupleShape: Shape = { ...none, array: anyShape };

/**
 * The tuples `left + right` may append to: each tuple of left followed by
 * each tuple of right. A tuple of any length on either side gives tuples of
 * any length, with any item either side may hold.
 */
export function appendShape(left: Shape, right: Shape): Shape {
  const parts = (shape: Shape) =>
    shape.kind === "any"
      ? { fixed: [] as readonly (readonly Shape[])[], array: shape }
      : { fixed: shape.tuples, array: shape.array };
  const [first, second] = [parts(left), parts(right)];
  let result: Shape = none;
  for (const items of first.fixed) {
    for (const others of second.fixed) result = join(result, tupleShape([...items, ...others]));
  }
  const hasTuples = (side: typeof first) => side.fixed.length > 0 || side.array !== null;
  if ((first.array !== null || second.array !== null) && hasTuples(first) && hasTuples(second)) {
    const items = [first, second].flatMap((side) => [
      ...side.fixed.flat(),
      ...(side.array === null ? [] : [side.array]),
    ]);
    result = join(result, arrayShape(items.reduce<Shape>(join, none)));
  }
  return result;
}

export function functionShape(callee: Callee): Shape {
  return { ...none, functions: [callee] };
}

export const unknownFunction: Shape = { ...none, functions: "unknown" };

export function referenceShape(locations: readonly number[] | "unknown"): Shape {
  return { ...none, reference: locations };
}

export function isEmpty(shape: Shape): boolean {
  return (
    shape.kind === "union" &&
    !shape.int &&
    !shape.char &&
    shape.tuples.length === 0 &&
    shape.array === null &&
    shape.functions === null &&
    shape.reference === null
  );
}

/** Values in either shape: a choice's results. */
export function join(left: Shape, right: Shape): Shape {
  if (left.kind === "any" || right.kind === "any") {
    // Trust survives only a join of external values with plain data.
    const trusted = (isExternal(left) || isExternal(right)) && plainData(left) && plainData(right);
    return trusted ? externalShape : anyShape;
  }
  if (isEmpty(left)) return right;
  if (isEmpty(right)) return left;
  const tuples = new Map<number, readonly Shape[]>();
  for (const items of [...left.tuples, ...right.tuples]) {
    const earlier = tuples.get(items.length);
    tuples.set(
      items.length,
      earlier === undefined
        ? items
        : items.map((item, index) => join(earlier[index] ?? none, item)),
    );
  }
  const array = joinOptional(left.array, right.array);
  // Tuples of any length already hold the fixed ones whose items they allow.
  for (const [arity, items] of tuples) {
    if (array !== null && items.every((item) => within(item, array))) tuples.delete(arity);
  }
  return limit({
    kind: "union",
    int: left.int || right.int,
    char: left.char || right.char,
    tuples: sortedTuples(tuples),
    array,
    functions: joinFunctions(left.functions, right.functions),
    reference: joinReferences(left.reference, right.reference),
  });
}

/**
 * Values in both shapes: what an equation leaves. An empty meet means the
 * equation cannot hold.
 */
export function meet(left: Shape, right: Shape): Shape {
  // An external value that also has a shape is an external value of that
  // shape. This makes trust pass through a successful equation with one:
  // sound, as equal values are data (functions never equal), or the
  // equation waits.
  if (left.kind === "any") return isExternal(left) ? externalized(right) : right;
  if (right.kind === "any") return isExternal(right) ? externalized(left) : left;
  const tuples = new Map<number, readonly Shape[]>();
  const arities = new Set([...left.tuples, ...right.tuples].map((items) => items.length));
  for (const arity of arities) {
    const leftItems = itemsAt(left, arity);
    const rightItems = itemsAt(right, arity);
    if (leftItems === null || rightItems === null) continue;
    const items = leftItems.map((item, index) => meet(item, rightItems[index] ?? none));
    if (!items.some(isEmpty)) tuples.set(arity, items);
  }
  let array: Shape | null = null;
  if (left.array !== null && right.array !== null) {
    const item = meet(left.array, right.array);
    // Tuples of any length whose items cannot exist: only the empty tuple.
    if (isEmpty(item)) tuples.set(0, []);
    else array = item;
  }
  return {
    kind: "union",
    int: left.int && right.int,
    char: left.char && right.char,
    tuples: sortedTuples(tuples),
    array,
    functions: meetFunctions(left.functions, right.functions),
    reference: meetReferences(left.reference, right.reference),
  };
}

/** Whether every value of the shape is also in the other: a check on it surely holds. */
export function within(shape: Shape, other: Shape): boolean {
  if (other.kind === "any") return true;
  if (shape.kind === "any") return false;
  if (shape.int && !other.int) return false;
  if (shape.char && !other.char) return false;
  // Each tuple must fit one alternative whole: a fixed tuple, or the array.
  for (const items of shape.tuples) {
    const fixed = other.tuples.find((allowed) => allowed.length === items.length);
    const array = other.array;
    const fits =
      (fixed !== undefined && items.every((item, index) => within(item, fixed[index] ?? none))) ||
      (array !== null && items.every((item) => within(item, array)));
    if (!fits) return false;
  }
  if (shape.array !== null && (other.array === null || !within(shape.array, other.array))) {
    return false;
  }
  return (
    setWithin(shape.functions, other.functions, calleeKey) &&
    setWithin(shape.reference, other.reference, String)
  );
}

/** A set of known members, or "unknown" for any, within another such set. */
function setWithin<T>(
  members: readonly T[] | "unknown" | null,
  others: readonly T[] | "unknown" | null,
  key: (member: T) => string,
): boolean {
  if (members === null || others === "unknown") return true;
  if (others === null || members === "unknown") return false;
  const allowed = new Set(others.map(key));
  return members.every((member) => allowed.has(key(member)));
}

/**
 * A fixed-length tuple's items as a match against a tuple of `arity` items
 * sees them, or null when no value of the shape is such a tuple. `sure` says
 * every value of the shape is one.
 */
export function tupleItems(
  shape: Shape,
  arity: number,
): { readonly items: readonly Shape[]; readonly sure: boolean } | null {
  if (shape.kind === "any")
    return { items: Array.from({ length: arity }, () => shape), sure: false };
  const items = itemsAt(shape, arity);
  if (items === null) return null;
  const only =
    !shape.int &&
    !shape.char &&
    shape.array === null &&
    shape.functions === null &&
    shape.reference === null &&
    shape.tuples.length === 1;
  return { items, sure: only };
}

/** The shape's items at one arity, from its tuple of that arity and its array. */
function itemsAt(shape: Union, arity: number): readonly Shape[] | null {
  const fixed = shape.tuples.find((items) => items.length === arity) ?? null;
  const fromArray =
    shape.array === null ? null : Array.from({ length: arity }, () => shape.array ?? none);
  if (fixed === null) return fromArray;
  if (fromArray === null) return fixed;
  return fixed.map((item, index) => join(item, fromArray[index] ?? none));
}

function sortedTuples(
  tuples: ReadonlyMap<number, readonly Shape[]>,
): readonly (readonly Shape[])[] {
  return [...tuples.entries()].sort(([left], [right]) => left - right).map(([, items]) => items);
}

function joinOptional(left: Shape | null, right: Shape | null): Shape | null {
  if (left === null) return right;
  if (right === null) return left;
  return join(left, right);
}

function joinReferences(left: Union["reference"], right: Union["reference"]): Union["reference"] {
  if (left === null) return right;
  if (right === null) return left;
  if (left === "unknown" || right === "unknown") return "unknown";
  return [...new Set([...left, ...right])].sort((a, b) => a - b);
}

/** One reference is one location: the sites both shapes allow. */
function meetReferences(left: Union["reference"], right: Union["reference"]): Union["reference"] {
  if (left === null || right === null) return null;
  if (left === "unknown") return right;
  if (right === "unknown") return left;
  const shared = left.filter((location) => right.includes(location));
  return shared.length > 0 ? shared : null;
}

function joinFunctions(left: Union["functions"], right: Union["functions"]): Union["functions"] {
  if (left === null) return right;
  if (right === null) return left;
  if (left === "unknown" || right === "unknown") return "unknown";
  const callees = [...left];
  for (const callee of right) {
    if (!callees.some((known) => calleeKey(known) === calleeKey(callee))) callees.push(callee);
  }
  return callees.length > CALLEE_LIMIT ? "unknown" : callees;
}

/**
 * Functions in both: an unknown function is any function. Two known sets
 * that share no callee are kept as the left one, since whether two lambdas
 * unify is not something shapes decide.
 */
function meetFunctions(left: Union["functions"], right: Union["functions"]): Union["functions"] {
  if (left === null || right === null) return null;
  if (left === "unknown") return right;
  if (right === "unknown") return left;
  const shared = left.filter((callee) =>
    right.some((other) => calleeKey(other) === calleeKey(callee)),
  );
  return shared.length > 0 ? shared : left;
}

/**
 * Widen what is deeper than the limit to any, and what lies past a budget of
 * parts too, so shapes stay small: shared parts would otherwise be copied
 * once per occurrence.
 */
function limit(shape: Shape, depth = 0, budget = { left: SIZE_LIMIT }): Shape {
  if (shape.kind === "any") return shape;
  if (isEmpty(shape)) return shape;
  if (depth >= DEPTH_LIMIT || --budget.left < 0) return anyShape;
  return {
    ...shape,
    tuples: shape.tuples.map((items) => items.map((item) => limit(item, depth + 1, budget))),
    array: shape.array === null ? null : limit(shape.array, depth + 1, budget),
  };
}

function calleeKey(callee: Callee): string {
  return callee.kind === "builtin" ? callee.name : `λ${callee.closure.key}`;
}

/** A key that tells shapes apart, functions included: for memo keys and fixpoints. */
export function shapeKey(shape: Shape): string {
  return text(
    shape,
    (functions) =>
      functions === "unknown" ? "function" : `function{${functions.map(calleeKey).join(",")}}`,
    (locations) => (locations === "unknown" ? "ref" : `ref{${locations.join(",")}}`),
    true,
  );
}

/** The shape as text with functions written by the caller, as signatures for instance. */
export function shapeWithFunctions(
  shape: Shape,
  functions: Show<readonly Callee[] | "unknown">,
): string {
  return text(shape, functions, () => "ref");
}

/** The shape as funl-like text: `int | (int, int)`, `[]int`, `function`, `ref`. */
export function shapeText(shape: Shape): string {
  return text(
    shape,
    () => "function",
    () => "ref",
  );
}

type Show<T> = (value: T) => string;

function text(
  shape: Shape,
  functions: Show<readonly Callee[] | "unknown">,
  references: Show<readonly number[] | "unknown">,
  keyed = false,
): string {
  // Keys tell an external any apart; shown text does not.
  if (shape.kind === "any") return keyed && shape.external === true ? "any!" : "any";
  const parts: string[] = [];
  if (shape.int) parts.push("int");
  if (shape.char) parts.push("char");
  for (const items of shape.tuples) {
    const shown = items.map((item) => text(item, functions, references, keyed));
    parts.push(shown.length === 1 ? `(${shown[0] ?? ""},)` : `(${shown.join(", ")})`);
  }
  if (shape.array !== null) {
    const item = text(shape.array, functions, references, keyed);
    parts.push(`[]${item.includes(" | ") ? `(${item})` : item}`);
  }
  if (shape.functions !== null) parts.push(functions(shape.functions));
  if (shape.reference !== null) parts.push(references(shape.reference));
  return parts.length === 0 ? "none" : parts.join(" | ");
}

/**
 * How many results an expression can give, as a range. max is Infinity for
 * unboundedly many. A choice adds ranges and a sequence multiplies them.
 */
export interface Count {
  readonly min: number;
  readonly max: number;
}

export const once: Count = { min: 1, max: 1 };
export const never: Count = { min: 0, max: 0 };
export const maybe: Count = { min: 0, max: 1 };
export const many: Count = { min: 0, max: Infinity };

/** 0 × ∞ is 0: no results, each giving many, is still none. */
function product(left: number, right: number): number {
  return left === 0 || right === 0 ? 0 : left * right;
}

export function times(left: Count, right: Count): Count {
  return { min: product(left.min, right.min), max: product(left.max, right.max) };
}

export function plus(left: Count, right: Count): Count {
  return { min: left.min + right.min, max: left.max + right.max };
}

/** Either count: a join, when only one of two paths runs. */
export function either(left: Count, right: Count): Count {
  return { min: Math.min(left.min, right.min), max: Math.max(left.max, right.max) };
}

/** base^exponent with ∞ allowed in both and 0^0 = 1, for a for's combinations. */
export function power(base: number, exponent: number): number {
  if (exponent === 0) return 1;
  if (base <= 1) return base;
  return exponent === Infinity ? Infinity : base ** exponent;
}

/** Verse's effect name where one fits, otherwise the range: `1..2`, `0..∞`. */
export function countText(count: Count): string {
  const bound = (value: number) => (value === Infinity ? "∞" : String(value));
  if (count.max === 0) return "fails";
  if (count.min === 0 && count.max === 1) return "decides";
  if (count.min === 1 && count.max === 1) return "succeeds";
  if (count.min === 0 && count.max === Infinity) return "iterates";
  return `${bound(count.min)}..${bound(count.max)}`;
}
