// The ways through a body: when each is taken, and what the result then is.
import {
  atMost,
  constant,
  distinct,
  equal,
  integer,
  length,
  moveTerm,
  part,
  place,
  same,
  aTuple,
  character,
} from "./claims.ts";
import type { Claim, Goal, Term } from "./core.ts";
import { equalPlaces, steps } from "./loops.ts";
import type { Conditions } from "./meaning.ts";

/**
 * A tuple with these items. `meeting(from: nat, to: nat) := (from, to)` makes a new tuple of the
 * parts of what it is given, which is called by the name of that.
 */
function tupleOf(items: readonly Term[]): Term {
  const [first] = items;
  if (first?.kind === "part" && items.every((item, at) => same(item, part(first.tuple, at))))
    return first.tuple;
  return { kind: "tuple", items };
}
/** What each place is in terms of the inputs, as far as the goals say so. */
export function termsOf(
  goals: readonly Goal[],
  inputs: number,
  withArithmetic = false,
  known: ReadonlyMap<number, Term> = new Map(),
): ReadonlyMap<number, Term> {
  const terms = new Map<number, Term>(known);
  const learn = (at: number, term: Term | undefined): boolean => {
    if (term === undefined || terms.has(at)) return false;
    terms.set(at, term);
    return true;
  };
  for (let at = 0; at < inputs; at++) learn(at, place(at));
  // In `if (n = 0) then { … }` the place of n has the number, and is called n all the same.
  const isInput = (at: number): boolean =>
    [...equalPlaces(at, goals)].some((each) => each < inputs);
  for (const goal of goals)
    if (goal.kind === "literal" && !(withArithmetic && isInput(goal.place)))
      learn(goal.place, constant(goal.value));
    else if (goal.kind === "letter" && !isInput(goal.place))
      learn(goal.place, { kind: "letter", letter: goal.letter });
  const numbers = new Map(
    goals.flatMap((goal) => (goal.kind === "literal" ? [[goal.place, goal.value] as const] : [])),
  );
  for (let isNew = true; isNew;) {
    isNew = false;
    for (const goal of goals) {
      if (goal.kind === "same") {
        const { left, right } = goal;
        isNew = learn(left, terms.get(right)) || learn(right, terms.get(left)) || isNew;
      } else if (goal.kind === "item") {
        const [of, index] = [terms.get(goal.tuple), numbers.get(goal.index)];
        if (of === undefined || index === undefined) continue;
        const item = of.kind === "tuple" ? of.items[Number(index)] : undefined;
        isNew = learn(goal.result, item ?? part(of, Number(index))) || isNew;
      } else if (goal.kind === "pack") {
        const of = terms.get(goal.place);
        if (of === undefined) {
          const items = goal.items.flatMap((item) => terms.get(item) ?? []);
          const isAll = withArithmetic && items.length > 0 && items.length === goal.items.length;
          isNew = (isAll && learn(goal.place, tupleOf(items))) || isNew;
          continue;
        }
        for (const [at, item] of goal.items.entries()) isNew = learn(item, part(of, at)) || isNew;
      } else if (goal.kind === "arithmetic" && withArithmetic) {
        const [left, right] = [terms.get(goal.left), terms.get(goal.right)];
        if (left === undefined || right === undefined) continue;
        const { operator } = goal;
        isNew = learn(goal.result, { kind: "arithmetic", operator, left, right }) || isNew;
      }
    }
  }
  return terms;
}

/** One way through a body: the tests on it, and what they and its end say of the result. */
export interface Way {
  readonly needs: Conditions;
  readonly found: Conditions;
}
/** More ways than these would make too many cases for a caller. */
const mostWays = 6;
/** How deep inside of the result its parts are named: `((a, b), rest)` is two deep. */
const mostInside = 2;

/**
 * The ways through the `if`s at the end of a body. `book(m, ms)` that gives `(m, ())`, `(m, ms)` or
 * `(ms[0], book(m, ms[1]))` has three, and each says what the first meeting is then. This is only
 * what to try: a way is not divided further at a test that can't be said about the inputs.
 */
export function waysThrough(
  body: Goal,
  inputs: number,
  stepsOf: (goal: Goal) => readonly Goal[],
): readonly Way[] {
  const walk = (
    goals: readonly Goal[],
    before: readonly Goal[],
    needs: Conditions,
  ): readonly Way[] => {
    // One that gives nothing only makes sure of something.
    const at = goals
      .map((goal) => goal.kind === "if" && goal.thenGoal.kind !== "yes")
      .lastIndexOf(true);
    const last = goals[at];
    const others = goals.filter((_, other) => other !== at);
    const known = [...before, ...others.flatMap(stepsOf)];
    if (last?.kind === "if") {
      const condition = stepsOf(last.condition);
      const tests = testsOf(condition, termsOf([...known, ...condition], inputs, true));
      if (tests !== null) {
        const untold = tests.filter((claim) => !needs.some((other) => same(claim, other)));
        // In `m[0] < ms[0][0]` the types say that there are such items. In `if (ms[0])` they don't.
        const compared = untold.filter((claim) => !isAboutShape(claim));
        const news = compared.length > 0 ? compared : untold;
        const taken = walk(inOrder(last.thenGoal), [...known, ...condition], [...needs, ...news]);
        const left = news.flatMap((claim, which) =>
          // What is no number is a tuple, and the types say which.
          claim.kind === "integer" || claim.kind === "character"
            ? []
            : walk(inOrder(last.elseGoal), known, [
                ...needs,
                ...news.slice(0, which),
                { ...claim, truth: !claim.truth },
              ]),
        );
        return [...taken, ...left];
      }
    }
    return [{ needs, found: aboutResult(known, inputs) }];
  };
  const ways = walk(inOrder(body), [], []);
  return ways.length > mostWays || ways.length < 2 ? [] : ways;
}
const isAboutShape = (claim: Claim): boolean =>
  claim.kind === "integer" ||
  claim.kind === "character" ||
  ((claim.kind === "at most" || claim.kind === "equal") && claim.left.kind === "length");
const inOrder = (goal: Goal): readonly Goal[] =>
  goal.kind === "and"
    ? goal.goals.flatMap(inOrder)
    : goal.kind === "once"
      ? inOrder(goal.goal)
      : [goal];

/** What has to be so for these goals to have an answer, or null if that can't be said. */
function testsOf(goals: readonly Goal[], terms: ReadonlyMap<number, Term>): Conditions | null {
  const tests: Claim[] = [];
  const addEqual = (left: Term, right: Term): void => {
    if (!same(left, right)) tests.push(equal(left, right));
  };
  for (const goal of goals) {
    switch (goal.kind) {
      case "yes":
      case "called":
        break;
      case "literal": {
        const term = terms.get(goal.place);
        if (term === undefined) return null;
        addEqual(term, constant(goal.value));
        break;
      }
      case "letter": {
        const term = terms.get(goal.place);
        if (term === undefined) return null;
        addEqual(term, { kind: "letter", letter: goal.letter });
        break;
      }
      case "same":
      case "at most":
      case "below": {
        const [left, right] = [terms.get(goal.left), terms.get(goal.right)];
        if (left === undefined || right === undefined) return null;
        if (goal.kind === "same") addEqual(left, right);
        else tests.push(goal.kind === "at most" ? atMost(left, right) : atMost(right, left, false));
        break;
      }
      case "number": {
        const of = terms.get(goal.place);
        if (of === undefined) return null;
        tests.push(integer(of));
        break;
      }
      case "character": {
        const of = terms.get(goal.place);
        if (of === undefined) return null;
        tests.push(character(of));
        break;
      }
      case "item": {
        const [tuple, index] = [terms.get(goal.tuple), terms.get(goal.index)];
        if (tuple === undefined || index?.kind !== "constant") return null;
        tests.push(...aTuple(tuple), atMost(length(tuple), index, false));
        addEqual(
          terms.get(goal.result) ?? part(tuple, Number(index.value)),
          part(tuple, Number(index.value)),
        );
        break;
      }
      case "pack": {
        const tuple = terms.get(goal.place);
        if (tuple === undefined) return null;
        tests.push(...aTuple(tuple), equal(length(tuple), constant(BigInt(goal.items.length))));
        for (const [at, item] of goal.items.entries())
          addEqual(terms.get(item) ?? part(tuple, at), part(tuple, at));
        break;
      }
      case "arithmetic":
        if (!terms.has(goal.result)) return null;
        break;
      case "if": {
        // The index in `xs[0]` has to be a number, which it is.
        const inside = goal.thenGoal.kind === "yes" ? testsOf(steps(goal.condition), terms) : null;
        if (inside === null) return null;
        tests.push(...inside);
        break;
      }
      default:
        return null;
    }
  }
  return tests;
}

/** What the result is, or the parts that it is made of. */
function aboutResult(goals: readonly Goal[], result: number): Conditions {
  const terms = termsOf(goals, result, true);
  const packs = goals.flatMap((goal) => (goal.kind === "pack" ? [goal] : []));
  const alike = (at: number): ReadonlySet<number> => {
    const found = new Set([at]);
    for (const each of found)
      for (const goal of goals) {
        if (goal.kind !== "same") continue;
        if (goal.left === each) found.add(goal.right);
        if (goal.right === each) found.add(goal.left);
      }
    return found;
  };
  const about = (at: number, name: Term, inside: number): Conditions => {
    const term = terms.get(at);
    if (term !== undefined) return [equal(name, term)];
    const places = alike(at);
    const pack = packs.find((goal) => places.has(goal.place));
    if (pack === undefined || inside === 0) return [];
    return pack.items.flatMap((item, which) => about(item, part(name, which), inside - 1));
  };
  return about(result, place(result), mostInside);
}

/** The inputs that a term speaks of. */
function inputsIn(term: Term): ReadonlySet<number> {
  const found = new Set<number>();
  moveTerm(term, (at) => {
    found.add(at);
    return place(at);
  });
  return found;
}
/** The comparisons of one argument with another that a body makes somewhere. */
export function comparedIn(goals: readonly Goal[], inputs: number): Conditions {
  const terms = termsOf(goals, inputs, true);
  return distinct(
    goals.flatMap((goal) => {
      if (goal.kind !== "at most" && goal.kind !== "below") return [];
      const [left, right] = [terms.get(goal.left), terms.get(goal.right)];
      if (left === undefined || right === undefined) return [];
      if (new Set([...inputsIn(left), ...inputsIn(right)]).size < 2) return [];
      return [goal.kind === "at most" ? atMost(left, right) : atMost(right, left, false)];
    }),
  );
}
