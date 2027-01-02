// Build, move and compare the claims of promises.
import { hasLetters } from "./core.ts";
import type { Claim, Term } from "./core.ts";

export const place = (at: number): Term => ({ kind: "place", place: at });
export const constant = (value: bigint): Term => ({ kind: "constant", value });
export const size = (of: Term): Term => ({ kind: "size", of });
export const length = (of: Term): Term => ({ kind: "length", of });
export const part = (whole: Term, at: number): Term => ({
  kind: "part",
  tuple: whole,
  index: constant(BigInt(at)),
});
const arithmetic =
  (operator: "+" | "-" | "*") =>
  (left: Term, right: Term): Term => ({ kind: "arithmetic", operator, left, right });
export const plus = arithmetic("+");
export const minus = arithmetic("-");
export const times = arithmetic("*");
export const atMost = (left: Term, right: Term, truth = true): Claim => ({
  kind: "at most",
  left,
  right,
  truth,
});
export const equal = (left: Term, right: Term, truth = true): Claim => ({
  kind: "equal",
  left,
  right,
  truth,
});
export const integer = (of: Term, truth = true): Claim => ({ kind: "integer", of, truth });
export const character = (of: Term, truth = true): Claim => ({ kind: "character", of, truth });
/** That a value is a tuple: no integer, and no character where the program has these. */
export const aTuple = (of: Term): readonly Claim[] =>
  hasLetters() ? [integer(of, false), character(of, false)] : [integer(of, false)];
/** In `item`, place 0 is the item and place k + 1 is the outer place k. */
export const each = (of: Term, item: Claim): Claim => ({ kind: "each", of, item, truth: true });
/** How many lists deep a claim speaks: 2 for the items of the items. */
export const nesting = (claim: Claim): number =>
  claim.kind === "each" ? 1 + nesting(claim.item) : 0;

const text = (value: unknown): string =>
  JSON.stringify(value, (_, inner: unknown) => (typeof inner === "bigint" ? `${inner}n` : inner));
export const same = (a: unknown, b: unknown): boolean => a === b || text(a) === text(b);
export const textOf = text;
export const distinct = <T>(all: readonly T[]): readonly T[] => {
  const seen = new Set<string>();
  return all.filter((each) => {
    const key = text(each);
    if (seen.has(key)) return false;
    seen.add(key);
    return true;
  });
};
export const upTo = (count: number): readonly number[] =>
  Array.from({ length: count }, (_, at) => at);

/** What a place becomes, or null if it has no counterpart. */
export type Move = (place: number) => Term | null;
/** The term about other places, or null if it mentions one that is lost. */
export function moveTerm(term: Term, to: Move): Term | null {
  switch (term.kind) {
    case "place":
      return to(term.place);
    case "constant":
    case "letter":
      return term;
    case "tuple": {
      const items = term.items.flatMap((item) => moveTerm(item, to) ?? []);
      return items.length < term.items.length ? null : { kind: "tuple", items };
    }
    case "part": {
      const whole = moveTerm(term.tuple, to);
      const index = moveTerm(term.index, to);
      return whole === null || index === null ? null : { kind: "part", tuple: whole, index };
    }
    case "length":
    case "size":
    case "rest": {
      const of = moveTerm(term.of, to);
      return of === null ? null : { kind: term.kind, of };
    }
    case "join":
    case "arithmetic": {
      const left = moveTerm(term.left, to);
      const right = moveTerm(term.right, to);
      return left === null || right === null ? null : { ...term, left, right };
    }
    case "result":
      return null;
  }
}
export function moveClaim(claim: Claim, to: Move): Claim | null {
  switch (claim.kind) {
    case "integer":
    case "character": {
      const of = moveTerm(claim.of, to);
      return of === null ? null : { ...claim, of };
    }
    case "each": {
      const of = moveTerm(claim.of, to);
      const item = moveClaim(claim.item, underItem(to));
      return of === null || item === null ? null : { ...claim, of, item };
    }
    case "at most":
    case "equal": {
      const left = moveTerm(claim.left, to);
      const right = moveTerm(claim.right, to);
      return left === null || right === null ? null : { ...claim, left, right };
    }
    case "accepted": {
      const args = claim.args.flatMap((arg) => moveTerm(arg, to) ?? []);
      return args.length < claim.args.length ? null : { ...claim, args };
    }
    case "answers":
      return null;
  }
}
/** The same move for what is said of an item. */
const underItem =
  (to: Move): Move =>
  (at) => {
    if (at === 0) return place(0);
    const moved = to(at - 1);
    return moved === null ? null : outside(moved);
  };
/** A term, as it is written inside a claim about items. */
export const outside = (term: Term): Term => {
  const moved = moveTerm(term, (at) => place(at + 1));
  if (moved === null) throw new Error("A promise cannot speak of a call.");
  return moved;
};
/** A term as it is written `depth` items further in. */
export const outsideBy = (depth: number, term: Term): Term =>
  depth <= 0 ? term : outsideBy(depth - 1, outside(term));
/** Move claims that have to be about places that are not lost. */
export const moveAll = (claims: readonly Claim[], to: Move): readonly Claim[] =>
  claims.map((claim) => {
    const moved = moveClaim(claim, to);
    if (moved === null) throw new Error("A claim about a place that is lost.");
    return moved;
  });

/**
 * A term with place 0 for the value that it is about, such as an argument, `p[1]` or an item.
 * The values that were there are added to `found`.
 */
function withHole(term: Term, found: Term[]): Term | null {
  switch (term.kind) {
    case "place":
      found.push(term);
      return place(0);
    case "part":
      if (term.index.kind !== "constant" || withHole(term.tuple, []) === null) return null;
      found.push(term);
      return place(0);
    case "constant":
    case "letter":
      return term;
    case "length":
    case "size":
    case "rest": {
      const of = withHole(term.of, found);
      return of === null ? null : { kind: term.kind, of };
    }
    case "arithmetic": {
      const left = withHole(term.left, found);
      const right = withHole(term.right, found);
      return left === null || right === null ? null : { ...term, left, right };
    }
    case "tuple":
    case "join":
    case "result":
      return null;
  }
}
/** What a claim says of the one value that it is about, or null if there are more. */
function propertyOf(claim: Claim, found: Term[] = []): Claim | null {
  const terms = (all: readonly Term[]): readonly Term[] =>
    all.flatMap((term) => withHole(term, found) ?? []);
  const isOne = (): boolean => distinct(found).length === 1;
  switch (claim.kind) {
    case "integer":
    case "character": {
      const [of] = terms([claim.of]);
      return of !== undefined && isOne() ? { ...claim, of } : null;
    }
    case "at most":
    case "equal": {
      const [left, right] = terms([claim.left, claim.right]);
      return left !== undefined && right !== undefined && isOne()
        ? { ...claim, left, right }
        : null;
    }
    case "accepted": {
      const args = terms(claim.args);
      return args.length === claim.args.length && isOne() ? { ...claim, args } : null;
    }
    case "each":
      found.push(claim.of);
      // The item may only be compared with itself and with constants.
      return moveClaim(claim.item, (at) => (at === 0 ? place(0) : null)) === null
        ? null
        : { ...claim, of: place(0) };
    case "answers":
      return null;
  }
}
/**
 * What these claims say of any value, about place 0: what a type says of one value, as in
 * `n <= 4`, is worth trying for others, such as each item of a tuple that is built of them.
 */
export const propertiesIn = (claims: readonly Claim[]): readonly Claim[] =>
  distinct(
    claims.flatMap((claim) => [
      ...[propertyOf(claim)].flatMap((property) => property ?? []),
      ...(claim.kind === "each" ? propertiesIn([claim.item]) : []),
    ]),
  );
/** What is claimed of this value, and of nothing else, as if it were place 0. */
export const propertiesOf = (value: Term, claims: readonly Claim[]): readonly Claim[] =>
  claims.flatMap((claim) => {
    const found: Term[] = [];
    const property = propertyOf(claim, found);
    return property !== null && found.every((each) => same(each, value)) ? [property] : [];
  });
/** Whether a claim is about a value as a number. A tuple counts as 0 there, so that says nothing. */
export function isOfNumber(claim: Claim, value: Term): boolean {
  const isIn = (term: Term): boolean =>
    same(term, value) || (term.kind === "arithmetic" && (isIn(term.left) || isIn(term.right)));
  switch (claim.kind) {
    case "integer":
      return claim.truth && same(claim.of, value);
    case "at most":
      return isIn(claim.left) || isIn(claim.right);
    case "equal":
      // A tuple may be equal to another one.
      return (
        (isIn(claim.left) || isIn(claim.right)) &&
        [claim.left, claim.right].some(({ kind }) => kind === "arithmetic" || kind === "constant")
      );
    case "each":
      return isOfNumber(claim.item, outside(value));
    case "character":
    case "accepted":
    case "answers":
      return false;
  }
}
/** That a value has a property. */
export const has = (value: Term, property: Claim): Claim => {
  const moved = moveClaim(property, () => value);
  if (moved === null) throw new Error("A property is about one value.");
  return moved;
};
