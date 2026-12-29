// Facts and measures that nobody wrote down, for the checker to try.
import {
  atMost,
  constant,
  distinct,
  each,
  equal,
  integer,
  length,
  minus,
  moveClaim,
  outside,
  part,
  place,
  plus,
  same,
  size,
  times,
  upTo,
} from "./claims.ts";
import type { Claim, Term } from "./core.ts";
import type { Helper } from "./loops.ts";
import type { Conditions } from "./meaning.ts";

const zero = constant(0n);
const isInteger = (claims: Conditions, at: number): boolean =>
  claims.some((claim) => same(claim, integer(place(at))));
/** The inputs that are integers, and the others. */
function split(inputs: number, needs: Conditions): readonly [readonly Term[], readonly Term[]] {
  const [integers, others]: [Term[], Term[]] = [[], []];
  for (const at of upTo(inputs)) (isInteger(needs, at) ? integers : others).push(place(at));
  return [integers, others];
}

/** What may be true of a value on its own. */
export const aboutValue = (value: Term): readonly Claim[] => [
  integer(value),
  integer(value, false),
  atMost(constant(1n), value),
  atMost(zero, value),
];
const ordered = (value: Term, other: Term): readonly Claim[] => [
  atMost(value, other),
  atMost(other, value),
  atMost(other, value, false),
  atMost(value, other, false),
];
/** What may be true of every item: also what is said of the items of others. */
export function aboutItems(
  of: Term,
  known: Conditions,
  integers: readonly Term[],
): readonly Claim[] {
  const others = known.flatMap((claim) => (claim.kind === "each" ? [claim.item] : []));
  const compared = integers.flatMap((other) => ordered(place(0), outside(other)));
  return distinct([...aboutValue(place(0)), ...compared, ...others]).map((item) => each(of, item));
}

/** Facts about a result that are often true and useful to callers. */
export function guesses(inputs: number, needs: Conditions, result: Term): readonly Claim[] {
  const [integers, others] = split(inputs, needs);
  const total = others.map(size).reduce<Term>(plus, zero);
  // An answer that is an item of a tuple is what every item of it is.
  const asItem = needs.flatMap((claim) => {
    if (claim.kind !== "each") return [];
    const moved = moveClaim(claim.item, (at) => (at === 0 ? result : place(at - 1)));
    return moved === null ? [] : [moved];
  });
  return distinct([
    ...aboutValue(result),
    ...upTo(inputs).map((at) => equal(result, place(at))),
    ...integers.flatMap((other) => ordered(result, other)),
    ...others.flatMap((other) => [
      atMost(size(result), size(other)),
      atMost(size(other), size(result), false),
      atMost(length(result), length(other)),
      atMost(length(other), length(result), false),
      equal(length(result), length(other)),
      atMost(result, length(other)),
      atMost(length(other), result, false),
    ]),
    ...(others.length > 1 ? [atMost(size(result), total)] : []),
    // Division: result * right <= left.
    ...integers.flatMap((left) =>
      integers.flatMap((right) => (left === right ? [] : [atMost(times(result, right), left)])),
    ),
    ...asItem,
    ...aboutItems(result, needs, integers),
    // Indices that were collected are places in the tuple.
    ...others.map((other) => each(result, atMost(length(outside(other)), place(0), false))),
  ]);
}

/** The single values in the result of a helper. */
const partsOf = ({ parts, inputs }: Helper): readonly Term[] =>
  parts === null ? [place(inputs)] : upTo(parts).map((at) => part(place(inputs), at));
/** What a helper's result is by the way it is built, for a caller to assume. */
export function shapeOf({ parts, inputs, result }: Helper): Conditions {
  const whole = place(inputs);
  if (parts !== null) return [integer(whole, false), equal(length(whole), constant(BigInt(parts)))];
  return result === "tuple" ? [integer(whole, false)] : [];
}
/** How far the index of a loop is from the end. */
export const remaining = ({ tuple }: Helper): Term =>
  tuple === null ? zero : minus(length(place(tuple)), place(0));
export function helperGuesses(
  helper: Helper,
  needs: Conditions,
  types: readonly string[],
  hoped: Conditions,
): readonly Claim[] {
  const { inputs, result, tuple, item } = helper;
  // What is said of the item is said of every item where the test is called.
  if (item !== undefined) {
    const { [item]: of = place(item) } = upTo(inputs).map(place);
    return distinct([...guesses(inputs, needs, of), ...ofTypes(of, types), ...hoped]).filter(
      (claim) =>
        !((claim.kind === "equal" || claim.kind === "at most") && same(claim.left, claim.right)),
    );
  }
  const whole = place(inputs);
  const left = remaining(helper);
  return distinct([
    ...(result === "tuple"
      ? [
          atMost(length(whole), left),
          atMost(left, length(whole), false),
          equal(length(whole), left),
        ]
      : []),
    ...partsOf(helper).flatMap((value) => [
      ...guesses(inputs, needs, value),
      ...ofTypes(value, types),
      ...(tuple === null ? [] : [atMost(size(place(tuple)), size(value), false)]),
    ]),
  ]).filter((claim) => !shapeOf(helper).some((other) => same(claim, other)));
}

/** Claims about every item of a tuple as claims about the one that a test is given. */
export const aboutItem = (
  claims: Conditions,
  item: number,
  to: (outer: number) => number | null = (outer) => outer,
): readonly Claim[] =>
  claims.flatMap((claim) => {
    if (claim.kind !== "each" || claim.of.kind !== "place" || to(claim.of.place) !== item)
      return [];
    const moved = moveClaim(claim.item, (at) => {
      const found = at === 0 ? item : to(at - 1);
      return found === null || (at > 0 && found === item) ? null : place(found);
    });
    return moved === null ? [] : [moved];
  });
/** The index is an integer, and not past the end of the tuple. */
export const indexNeeds = ({ tuple }: Helper): Conditions =>
  tuple === null
    ? []
    : [
        integer(place(0)),
        atMost(zero, place(0)),
        integer(place(tuple), false),
        atMost(place(0), length(place(tuple))),
      ];
/** What a helper may rely on, beyond what its caller is said to rely on. */
export function possibleNeeds(
  { captured, tuple }: Helper,
  known: Conditions,
  types: readonly string[],
  holding: (claims: readonly Claim[]) => readonly Claim[],
): readonly Claim[] {
  const before = tuple === null ? 0 : 1;
  const places = captured.map((_, at) => place(at + before));
  const sure = holding(places.map((of) => integer(of)));
  const integers = places.filter((of) => sure.some((claim) => same(claim, integer(of))));
  const others = places.filter((of) => !integers.includes(of));
  const pairs = (among: readonly Term[], make: (left: Term, right: Term) => readonly Claim[]) =>
    among.flatMap((left) =>
      among.flatMap((right) => (left === right ? [] : [equal(left, right), ...make(left, right)])),
    );
  return distinct([
    ...integers.flatMap((of) => [...aboutValue(of), ...ofTypes(of, types)]),
    ...pairs(integers, (left, right) => [atMost(left, right), atMost(left, right, false)]),
    ...others.flatMap((of) => integers.map((index) => atMost(length(of), index, false))),
    ...others.flatMap((of) => [
      integer(of, false),
      ...aboutItems(of, known, integers),
      ...ofTypes(of, types),
    ]),
    ...pairs(others, (left, right) => [
      atMost(size(left), size(right)),
      atMost(size(right), size(left), false),
      atMost(length(left), length(right)),
      atMost(length(right), length(left), false),
    ]),
  ]);
}
/** That the program's own types accept a value, or each item of it. */
export const ofTypes = (value: Term, types: readonly string[]): readonly Claim[] =>
  types.flatMap((by): readonly Claim[] => [
    { kind: "accepted", by, args: [value], truth: true },
    each(value, { kind: "accepted", by, args: [place(0)], truth: true }),
  ]);
/**
 * Values that divide a loop in two: rounds up to there, and those after.
 * `for (x = xs[i]; i > 0) { x }` is shorter than xs because of round 0.
 */
export const splits = ({ captured, tuple }: Helper, needs: Conditions): readonly Term[] =>
  tuple === null
    ? []
    : [
        zero,
        ...captured
          .map((_, at) => place(at + 1))
          .filter((of) => needs.some((claim) => same(claim, integer(of)))),
      ];

/**
 * What is accepted, apart for empty and other tuples, and for numbers above
 * 0 and others: half of a number is smaller than it, but only above 0, and the
 * rest of a tuple is shorter than it only if there was an item.
 */
export const byEmptiness = (arity: number, accepts: Conditions): readonly Conditions[] =>
  upTo(arity)
    .map(place)
    .flatMap((of): readonly Term[] => {
      const isKnown = (truth: boolean) => accepts.some((claim) => same(claim, integer(of, truth)));
      return isKnown(true) ? [of] : isKnown(false) ? [length(of)] : [];
    })
    .slice(0, 2)
    .reduce<readonly Conditions[]>(
      (cases, amount) =>
        cases.flatMap((claims) => [
          [...claims, atMost(amount, zero, false)],
          [...claims, atMost(amount, zero)],
        ]),
      [accepts],
    );

/** What may get smaller at each recursive call of a function. Simple first. */
export function measures(arity: number, needs: Conditions): readonly (readonly Term[])[] {
  const [integers, others] = split(arity, needs);
  const single = [...integers, ...others.map(size)];
  // `n: any` or `n: even` may be a number all the same.
  const unsure = others.filter((of) => !needs.some((claim) => same(claim, integer(of, false))));
  const pairs = <T>(make: (left: Term, right: Term) => T, among: readonly Term[]): T[] =>
    among.flatMap((left) =>
      among.filter((right) => right !== left).map((right) => make(left, right)),
    );
  const sums = (among: readonly Term[]): (readonly Term[])[] =>
    among.flatMap((left, at) => among.slice(at + 1).map((right) => [plus(left, right)]));
  return [
    ...single.map((term) => [term]),
    ...others.map((other) => [length(other)]),
    ...pairs((left, right) => [minus(left, right)], integers),
    ...others.flatMap((left) => integers.map((right) => [minus(length(left), right)])),
    ...sums(others.map(length)),
    ...sums(single),
    ...pairs((left, right) => [left, right], single),
    ...unsure.map((term) => [term]),
  ];
}
