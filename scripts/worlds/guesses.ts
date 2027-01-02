// Facts and measures that nobody wrote down, for the checker to try.
import {
  has,
  isOfNumber,
  propertiesIn,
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
  aTuple,
  character,
} from "./claims.ts";
import { hasLetters } from "./core.ts";
import type { Claim, Goal, Term } from "./core.ts";
import { equalPlaces, goalsIn } from "./loops.ts";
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

/** The tuple of a function's arguments, which is the one value that it is called with. */
export const allOf = (arity: number): Term =>
  arity === 1 ? place(0) : { kind: "tuple", items: upTo(arity).map((at) => place(at)) };

/** What may be true of a value on its own. */
export const aboutValue = (value: Term): readonly Claim[] => [
  integer(value),
  ...aTuple(value),
  ...(hasLetters() ? [character(value)] : []),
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
  const items = [...aboutValue(place(0)), ...propertiesIn(known), ...compared, ...others];
  return distinct(items).map((item) => each(of, item));
}

/** Facts about a result that are often true and useful to callers. */
export const guesses = (
  inputs: number,
  needs: Conditions,
  result: Term,
  isTuple = false,
): readonly Claim[] =>
  guessesOfAny(inputs, needs, result).filter((claim) => !isTuple || !isOfNumber(claim, result));
function guessesOfAny(inputs: number, needs: Conditions, result: Term): readonly Claim[] {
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
    ...propertiesIn(needs).map((property) => has(result, property)),
    ...upTo(inputs).map((at) => equal(result, place(at))),
    // `person(name: string, age: nat) := (name, age)` gives back all that it is given.
    ...(inputs > 1 ? [equal(result, allOf(inputs))] : []),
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
    // Division: result * right <= left < (result + 1) * right.
    ...integers.flatMap((left) =>
      integers.flatMap((right) =>
        left === right
          ? []
          : [
              atMost(times(result, right), left),
              atMost(plus(times(result, right), right), left, false),
            ],
      ),
    ),
    ...asItem,
    ...aboutItems(result, needs, integers),
    // Indices that were collected are places in the tuple.
    ...others.map((other) => each(result, atMost(length(outside(other)), place(0), false))),
  ]);
}

/** The numbers inside of tuples that claims speak of, such as those of a position (x, y). */
const integerParts = (claims: Conditions): readonly Term[] =>
  distinct(
    claims.flatMap((claim) =>
      claim.kind === "integer" && claim.truth && claim.of.kind === "part" ? [claim.of] : [],
    ),
  );
/** The parts of a value that are said to be tuples, or to be accepted by a type. */
const tupleParts = (claims: Conditions, whole: Term): readonly Term[] =>
  distinct(
    claims.flatMap((claim) => {
      if (claim.kind === "integer" && !claim.truth) return [claim.of];
      return claim.kind === "accepted" && claim.truth ? claim.args : [];
    }),
  ).filter(
    (of) =>
      of.kind === "part" &&
      same(of.tuple, whole) &&
      !claims.some((claim) => same(claim, integer(of))),
  );
const sumOf = (terms: readonly Term[]): Term | null =>
  terms.length < 2 || terms.length > mostParts ? null : terms.reduce(plus);
/**
 * How the numbers in a result such as `(n / 10, n % 10)` compare with the arguments, for
 * a result that is declared to have such parts.
 */
export function aboutParts(inputs: number, needs: Conditions, gives: Conditions): Conditions {
  const [integers, others] = split(inputs, needs);
  const parts = integerParts(gives);
  // `(line, rest) = take(…, ws)` leaves a rest that is no larger than ws, so a loop over it ends.
  const tuples = tupleParts(gives, place(inputs));
  const sizes =
    tuples.length > mostParts
      ? []
      : tuples.flatMap((of) =>
          others.flatMap((other) => [
            atMost(size(of), size(other)),
            atMost(size(other), size(of), false),
          ]),
        );
  if (parts.length > mostParts) return sizes;
  // A move takes something from one part or the other, so their sum gets smaller.
  const [before, after] = [sumOf(integerParts(needs)), sumOf(parts)];
  return [
    ...sizes,
    ...parts.flatMap((of) =>
      integers.flatMap((other) => [atMost(of, other), atMost(other, of, false)]),
    ),
    ...(before === null || after === null
      ? []
      : [atMost(after, before), atMost(before, after, false)]),
    ...quotients(parts, integers),
  ];
}
/** That two numbers of a result are a quotient and what is left over, in one order or the other. */
function quotients(parts: readonly Term[], integers: readonly Term[]): Conditions {
  const [one, other, ...more] = parts;
  if (one === undefined || other === undefined || more.length > 0) return [];
  return integers.flatMap((whole) =>
    integers
      .filter((by) => by !== whole)
      .flatMap((by) => [
        equal(plus(times(one, by), other), whole),
        equal(plus(times(other, by), one), whole),
      ]),
  );
}

/** What each part is of a result that a function always writes out with so many, as in `((t,) + v, n)`. */
export function aboutWritten(result: Term, count: number | null, needs: Conditions): Conditions {
  if (count === null || count > mostWritten) return [];
  const parts = upTo(count).map((at) => part(result, at));
  return [
    ...aTuple(result),
    equal(length(result), constant(BigInt(count))),
    ...parts.flatMap((of) => [...aboutValue(of), ...aboutItems(of, needs, [])]),
  ];
}
const mostWritten = 4;
/**
 * What is so of every row of a table that a function writes out, such as `((1000, "M"), (900, "CM"), …)`: how
 * long the table and the rows are, and what is in each column.
 */
export function aboutTable(result: Term, body: Goal): Conditions {
  const goals = goalsIn(body);
  const whole = result.kind === "place" ? valueAt(result.place, goals) : null;
  if (whole === null || whole.kind !== "tuple" || whole.items.length <= mostWritten) return [];
  const about = (of: Term, values: readonly (Written | null)[]): Conditions => {
    const [first] = values;
    if (first === undefined || first === null) return [];
    const numbers = values.flatMap((value) => (value?.kind === "number" ? [value.value] : []));
    if (numbers.length === values.length) return [integer(of), ...betweenNumbers(of, numbers)];
    if (values.every((value) => value?.kind === "letter")) return [character(of)];
    const rows = values.flatMap((value) => (value?.kind === "tuple" ? [value.items] : []));
    if (rows.length < values.length) return [];
    const items = rows.flat();
    const isText = items.every((item) => item?.kind === "letter");
    const width = rows[0]?.length ?? 0;
    const isEven = rows.every((row) => row.length === width);
    return [
      ...aTuple(of),
      ...(isText ? [each(of, character(place(0)))] : []),
      ...(isEven ? [equal(length(of), constant(BigInt(width)))] : []),
      ...(isEven && !isText && width <= mostWritten
        ? upTo(width).flatMap((at) =>
            about(
              part(of, at),
              rows.map((row) => row[at] ?? null),
            ),
          )
        : []),
    ];
  };
  return [
    ...aTuple(result),
    equal(length(result), constant(BigInt(whole.items.length))),
    ...about(place(0), whole.items).map((claim) => each(result, claim)),
  ];
}
const deepestValue = 4;
/** A value that is written out, as far as it is. */
type Written =
  | { readonly kind: "number"; readonly value: bigint }
  | { readonly kind: "letter" }
  | { readonly kind: "tuple"; readonly items: readonly (Written | null)[] };
function valueAt(at: number, goals: readonly Goal[], deep = 0): Written | null {
  // An equation may say that a tuple is in itself, which has no answer.
  if (deep >= deepestValue) return null;
  const places = equalPlaces(at, goals);
  for (const goal of goals) {
    if (goal.kind === "literal" && places.has(goal.place))
      return { kind: "number", value: goal.value };
    if (goal.kind === "letter" && places.has(goal.place)) return { kind: "letter" };
    if (goal.kind === "pack" && places.has(goal.place))
      return {
        kind: "tuple",
        items: goal.items.map((item) => valueAt(item, goals, deep + 1)),
      };
  }
  return null;
}
/** That a number is among those that the function is written with, as in `if … { 1 } else { 0 }`. */
export function betweenNumbers(of: Term, numbers: readonly bigint[]): Conditions {
  const [first, ...others] = numbers;
  if (first === undefined) return [];
  const [least, most] = [
    others.reduce((a, b) => (b < a ? b : a), first),
    others.reduce((a, b) => (b > a ? b : a), first),
  ];
  return [
    atMost(constant(least), of),
    atMost(of, constant(most)),
    // `n < 26` is as good an index into an alphabet as it gets.
    atMost(constant(most), of, false),
  ];
}

/** The single values in the result of a helper. */
export const partsOf = ({ parts, inputs }: Helper): readonly Term[] =>
  parts === null ? [place(inputs)] : upTo(parts).map((at) => part(place(inputs), at));
/** What a helper's result is by the way it is built, for a caller to assume. */
export function shapeOf({ parts, inputs, result }: Helper): Conditions {
  const whole = place(inputs);
  if (parts !== null) return [...aTuple(whole), equal(length(whole), constant(BigInt(parts)))];
  return result === "tuple" ? aTuple(whole) : [];
}
/** How far the index of a loop is from the end. */
export const remaining = ({ tuple }: Helper): Term =>
  tuple === null ? zero : minus(length(place(tuple)), place(0));
export function helperGuesses(
  helper: Helper,
  needs: Conditions,
  types: readonly KnownType[],
  hoped: Conditions,
  properties: Conditions,
): readonly Claim[] {
  const { inputs, result, tuple, item } = helper;
  const isTuple = result === "tuple";
  const like = (of: Term): readonly Claim[] =>
    properties.flatMap((property) => [
      ...(isTuple && isOfNumber(property, place(0)) ? [] : [has(of, property)]),
      each(of, property),
    ]);
  // What is said of the item is said of every item where the test is called.
  if (item !== undefined) {
    const { [item]: of = place(item) } = upTo(inputs).map(place);
    return distinct([
      ...guesses(inputs, needs, of),
      ...like(of),
      ...ofTypes(of, types),
      ...hoped,
    ]).filter(
      (claim) =>
        !((claim.kind === "equal" || claim.kind === "at most") && same(claim.left, claim.right)),
    );
  }
  const whole = place(inputs);
  const left = remaining(helper);
  const parts = partsOf(helper);
  // A search gives an index and what it found there.
  const found =
    tuple === null
      ? []
      : parts.flatMap((at) =>
          parts.flatMap((value) =>
            same(at, value) ? [] : [equal(value, { kind: "part", tuple: place(tuple), index: at })],
          ),
        );
  return distinct([
    ...(result === "tuple"
      ? [
          atMost(length(whole), left),
          atMost(left, length(whole), false),
          equal(length(whole), left),
        ]
      : []),
    ...found,
    ...parts.flatMap((value) => [
      ...guesses(inputs, needs, value, isTuple),
      ...like(value),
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
        ...aTuple(place(tuple)),
        atMost(place(0), length(place(tuple))),
      ];
/** What is said of every item of some tuple, said of one value: it may be such an item. */
const asOneItem = (of: Term, known: Conditions): Conditions =>
  known.flatMap((claim) => {
    if (claim.kind !== "each") return [];
    const moved = moveClaim(claim.item, (at) => (at === 0 ? of : null));
    return [...(moved === null ? [] : [moved]), ...asOneItem(of, [claim.item])];
  });
/**
 * What a helper may rely on, beyond what its caller is said to rely on. `properties` are said
 * of some value in what is declared, and may be so of others.
 */
export function possibleNeeds(
  { captured, tuple }: Helper,
  properties: Conditions,
  known: Conditions,
  types: readonly KnownType[],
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
    ...places.flatMap((of) =>
      properties
        .filter((property) => isOfNumber(property, place(0)) === integers.includes(of))
        .map((property) => has(of, property)),
    ),
    ...integers.flatMap((of) => [...aboutValue(of), ...ofTypes(of, types)]),
    ...pairs(integers, (left, right) => [atMost(left, right), atMost(left, right, false)]),
    ...others.flatMap((of) => integers.map((index) => atMost(length(of), index, false))),
    ...others.flatMap((of) => [
      ...aTuple(of),
      ...asOneItem(of, known),
      ...aboutItems(of, known, integers),
      ...properties.map((property) => each(of, property)),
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
/** A type of the program, and how many arguments it takes. */
export interface KnownType {
  readonly name: string;
  readonly arity: number;
}
/** That the program's own types accept a value, or each item of it. */
export const ofTypes = (value: Term, types: readonly KnownType[]): readonly Claim[] =>
  types.flatMap(({ name, arity }) =>
    [value, null].flatMap((whole) => {
      const of = whole ?? place(0);
      const args = arity === 1 ? [of] : upTo(arity).map((at) => part(of, at));
      const claims: readonly Claim[] = [
        ...(arity === 1 ? [] : [equal(length(of), constant(BigInt(arity)))]),
        { kind: "accepted", by: name, args, truth: true },
      ];
      return whole === null ? claims.map((claim) => each(value, claim)) : claims;
    }),
  );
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

/** With more numbers than this in tuples there are too many pairs to try. */
const mostParts = 3;
/**
 * What may get smaller at each recursive call of a function. Simple first. `looked` are the
 * tuples in which it looks for an item, and at which index.
 */
export function measures(
  arity: number,
  needs: Conditions,
  numbers: readonly bigint[] = [],
  looked: readonly (readonly [Term, Term])[] = [],
): readonly (readonly Term[])[] {
  const [integers, others] = split(arity, needs);
  const single = [...integers, ...others.map(size)];
  // `n: any` or `n: even` may be a number all the same.
  const unsure = others.filter((of) => !needs.some((claim) => same(claim, integer(of, false))));
  // With a type about other values, as in `n: size_of(waiting)`, that is mostly why it is there.
  const isTold = (of: Term): boolean =>
    needs.some(
      (claim) =>
        claim.kind === "accepted" &&
        claim.args.length > 1 &&
        claim.args.some((argument) => same(argument, of)),
    );
  const [counts, tuples] = [unsure.filter(isTold), unsure.filter((of) => !isTold(of))];
  const pairs = <T>(make: (left: Term, right: Term) => T, among: readonly Term[]): T[] =>
    among.flatMap((left) =>
      among.filter((right) => right !== left).map((right) => make(left, right)),
    );
  const sums = (among: readonly Term[]): (readonly Term[])[] =>
    among.flatMap((left, at) => among.slice(at + 1).map((right) => [plus(left, right)]));
  const among = (terms: readonly Term[]): (readonly [Term, Term])[] =>
    terms.flatMap((left, at) => terms.slice(at + 1).map((right) => [left, right] as const));
  /** The square of the distance, which says how far they are apart, whichever is larger. */
  const apart = (left: Term, right: Term): Term => times(minus(left, right), minus(left, right));
  // The same with numbers inside of a tuple, such as a position (x, y).
  const parts = integerParts(needs);
  const ofParts =
    parts.length > mostParts
      ? []
      : [
          ...parts.map((item) => [item]),
          ...sums(parts),
          ...[
            ...among(parts),
            ...parts.flatMap((part) => integers.map((to) => [part, to] as const)),
          ].flatMap(([left, right]) => [
            [minus(left, right)],
            [minus(right, left)],
            [apart(left, right)],
          ]),
        ];
  const distances = [
    ...pairs((to, from) => ({ from, to }), integers),
    ...others.flatMap((of) => integers.map((from) => ({ from, to: length(of) }))),
  ];
  const isPart = ([tuple]: readonly [Term, Term]): boolean => tuple.kind === "part";
  return [
    ...single.map((term) => [term]),
    ...counts.map((term) => [term]),
    ...others.map((other) => [length(other)]),
    ...pairs((left, right) => [minus(left, right)], integers),
    ...others.flatMap((left) => integers.map((right) => [minus(length(left), right)])),
    ...distinct(looked.filter(isPart).map(([of, index]) => minus(length(of), index))).map(
      (term) => [term],
    ),
    ...sums(others.map(length)),
    ...sums(single),
    ...pairs((left, right) => [left, right], single),
    ...among(integers).map(([left, right]) => [apart(left, right)]),
    ...tuples.map((term) => [term]),
    // A list that is worked off, and may get longer only when a count goes down. The count may
    // have a type of its own, such as `n: closed(seen)`.
    ...[...integers, ...unsure].flatMap((count) =>
      others.filter((of) => of !== count).map((of) => [count, length(of)]),
    ),
    // Up or down to a number in the program, as in `if (i > 9) then …`.
    ...integers.flatMap((term) =>
      numbers.flatMap((limit) => [[minus(constant(limit), term)], [minus(term, constant(limit))]]),
    ),
    ...ofParts,
    // First how many rounds are left, then how far there is to go, as when each of `d` rounds
    // moves on through a text: a call has a smaller d, or the same d and is further on.
    ...(single.length > mostOfRounds
      ? []
      : single.flatMap((rounds) =>
          distances
            .filter(({ from, to }) => !same(from, rounds) && !same(to, rounds))
            .map(({ from, to }) => [rounds, minus(to, from)]),
        )),
  ];
}
/**
 * For a number that is brought into a range from both sides, as by
 * `if (n < 0) then { f[n + 26] } else { if (n >= 26) then { f[n - 26] } else { n } }`. Nothing linear gets
 * smaller at both calls, but `n * (n - 25)` does, and n * n cancels out where it is compared.
 */
export function towards(
  arity: number,
  needs: Conditions,
  numbers: readonly bigint[],
): readonly (readonly Term[])[] {
  const [integers] = split(arity, needs);
  const parts = integerParts(needs);
  const sums = integers.flatMap((left) =>
    (parts.length > mostParts ? [] : parts).map((right) => plus(left, right)),
  );
  const ordered = [...numbers].sort((left, right) => (left < right ? -1 : 1));
  const ranges = ordered.flatMap((low, at) =>
    ordered
      .slice(at + 1)
      // With `n < low` and `n >= high`, or `n <= low` and `n > high`, or a mix of these.
      .flatMap((high) =>
        [low, low + 1n].flatMap((least) => [high - 1n, high].map((most) => [least, most] as const)),
      ),
  );
  return [...integers, ...sums].flatMap((term) =>
    ranges.map(([low, high]) => [times(minus(term, constant(low)), minus(term, constant(high)))]),
  );
}
/** With more arguments than these, there would be too many pairs of rounds and a distance. */
const mostOfRounds = 4;
