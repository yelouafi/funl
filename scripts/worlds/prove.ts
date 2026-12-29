// Find promises for the functions of a program and have them checked.
//
// Nothing here is trusted: the proved checker decides whether a promise is
// kept. This file only proposes. It reads the parameters' types and the
// declared count and range, tries termination measures, and tries facts about
// the result that nobody wrote down.
import { complaint } from "./core.ts";
import type { Claim, Complaint, CorePromise, Relation, Term } from "./core.ts";
import { isDefinition, translate } from "./translate.ts";
import type { Definition } from "./translate.ts";

export type Outcome =
  | { readonly kind: "unsupported"; readonly what: string }
  | { readonly kind: "refused"; readonly complaint: Complaint; readonly promise: CorePromise }
  | {
      readonly kind: "proved";
      readonly promise: CorePromise;
      /** The part of `promise.gives` that nobody declared. */
      readonly found: readonly Claim[];
      /** Whether a call with other arguments is proved to give no answer. */
      readonly rejectsOthers: boolean;
    };
export interface Proof {
  readonly name: string;
  readonly definition?: Definition;
  /** The relation itself, then those it can call, newest first. */
  readonly code: readonly Relation[];
  readonly outcome: Outcome;
}

const place = (at: number): Term => ({ kind: "place", place: at });
const constant = (value: bigint): Term => ({ kind: "constant", value });
const size = (of: Term): Term => ({ kind: "size", of });
const plus = (left: Term, right: Term): Term => ({
  kind: "arithmetic",
  operator: "+",
  left,
  right,
});
const minus = (left: Term, right: Term): Term => ({
  kind: "arithmetic",
  operator: "-",
  left,
  right,
});
const atMost = (left: Term, right: Term): Claim => ({ kind: "at most", left, right, truth: true });
const integer = (of: Term, truth = true): Claim => ({ kind: "integer", of, truth });
const same = (a: unknown, b: unknown): boolean => text(a) === text(b);
const text = (each: unknown): string =>
  JSON.stringify(each, (_, value: unknown) => (typeof value === "bigint" ? `${value}n` : value));

/** Whether the needs say that a parameter is an integer. */
const isInteger = (needs: readonly Claim[], at: number): boolean =>
  needs.some((claim) => same(claim, integer(place(at))));

/** Something that gets smaller at each call to itself. Simple ones first. */
function measures({ arity, needs, recursive }: Definition): readonly Term[] {
  if (!recursive) return [constant(0n)];
  const inputs = Array.from({ length: arity }, (_, at) => at);
  const integers = inputs.filter((at) => isInteger(needs, at)).map(place);
  const sizes = inputs.filter((at) => !isInteger(needs, at)).map((at) => size(place(at)));
  const single = [...integers, ...sizes];
  const pairs = <T>(make: (left: Term, right: Term) => T, among: readonly Term[]): T[] =>
    among.flatMap((left) =>
      among.filter((right) => right !== left).map((right) => make(left, right)),
    );
  const gaps = pairs(minus, integers);
  const sums = pairs(plus, single);
  return [...single, ...gaps, ...sums];
}

/** Facts about the result that are often true and useful to callers. */
function guesses({ arity, needs }: Definition): readonly Claim[] {
  const result = place(arity);
  const inputs = Array.from({ length: arity }, (_, at) => at);
  const integers = inputs.filter((at) => isInteger(needs, at)).map(place);
  const others = inputs.filter((at) => !isInteger(needs, at)).map(place);
  const total = others.map(size).reduce<Term>(plus, constant(0n));
  return [
    integer(result),
    integer(result, false),
    atMost(constant(1n), result),
    atMost(constant(0n), result),
    ...integers.flatMap((each) => [atMost(each, result), atMost(result, each)]),
    ...others.map((each) => atMost(size(result), size(each))),
    ...(others.length > 1 ? [atMost(size(result), total)] : []),
  ];
}

/** What is refused if an argument is outside its type: one claim at a time. */
function rejections(promise: CorePromise): readonly CorePromise[] {
  return promise.needs.map((claim, at) => ({
    ...promise,
    needs: [{ ...claim, truth: !claim.truth }, ...promise.needs.slice(0, at)],
    count: "never",
    gives: [],
  }));
}

function prove(
  definition: Definition,
  library: readonly (readonly CorePromise[])[],
): [Outcome, Relation] {
  const { arity, needs, count, gives, body } = definition;
  const inputs = Array.from({ length: arity + 1 }, (_, at) => at < arity);
  const attempt = (promise: CorePromise, promises: readonly CorePromise[]) =>
    complaint(library, { promises, body }, promise);

  let refused: Outcome | undefined;
  for (const measure of measures(definition)) {
    const declared: CorePromise = { inputs, needs, count, gives, measure };
    // Assume every guess, drop those that then fail, and repeat until the
    // rest support each other. This is induction with a guessed hypothesis.
    let found = guesses(definition).filter((guess) => !gives.some((claim) => same(claim, guess)));
    const others = rejections(declared);
    for (;;) {
      const strongest: CorePromise = { ...declared, gives: [...gives, ...found] };
      const kept = found.filter(
        (guess) => attempt({ ...declared, gives: [guess] }, [strongest, ...others]) === null,
      );
      if (kept.length === found.length) break;
      found = kept;
    }
    const promise: CorePromise = { ...declared, gives: [...gives, ...found] };
    const rejecting = others.filter((other) => attempt(other, [promise, other]) === null);
    const promises = [promise, ...rejecting];
    const problem = attempt(promise, promises);
    const relation: Relation = { promises, body };
    if (problem === null) {
      const rejectsOthers = rejecting.length === others.length;
      return [{ kind: "proved", promise, found, rejectsOthers }, relation];
    }
    // Among failures, a measure that works says more than one that does not.
    if (
      refused === undefined ||
      (refused.kind === "refused" && refused.complaint.reason === "NotSmaller")
    )
      refused = { kind: "refused", complaint: problem, promise };
  }
  if (refused === undefined) throw new Error("No measure was tried.");
  return [refused, { promises: [], body }];
}

/** Every top-level function of a program, oldest first. */
export function proveProgram(source: string): readonly Proof[] {
  const library: Relation[] = [];
  return translate(source).map((each): Proof => {
    const { name } = each;
    if (!isDefinition(each))
      return { name, code: [], outcome: { kind: "unsupported", what: each.unsupported } };
    const known = library.map(({ promises }) => promises);
    const [outcome, relation] = prove(each, known);
    // A refused function stays in the library with no promise, so nothing
    // that calls it is proved.
    const code = [relation, ...library];
    if (each.opaque) library.unshift(relation);
    return { name, definition: each, code, outcome };
  });
}
