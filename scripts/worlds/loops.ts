// Turn searches through a tuple into recursion on the index, and a collection
// of any number of answers into a call.
//
// In funl `xs[i]` with an unknown i gives every item of xs in turn. The core
// language waits for the index instead. So `for (x: xs) { e }` becomes a call
// to a helper relation: `loop(k)` is the item for xs[k] joined to `loop(k+1)`,
// and `()` past the end. `all { range[1, n] }` becomes a helper with the body's
// answers, and a call that takes all of them. A helper is a relation like any
// other, with one result, and is proved like any other.
//
// Whether an index is known decides what `xs[i]` means, so it is decided by
// what is known where the Machine gets to it. `flow` below only estimates that.
// It is never relied on: where it says that something is known, either a goal
// asks for that (`need`) or a call has it as an input, and the proved checker
// refuses if it isn't so. Where it cannot tell, the program is not covered.
//
// A call with an unknown argument runs backwards: `w = append[a, b]` with a
// known w becomes a call of a relation that gives (a, b) for w. As the Machine
// looks at later equations before it splits a choice, the equations after such
// a call come first. It does not look again at comparisons that wait, so the
// function also has to end without them (`unguarded`).
import { isListed } from "./core.ts";
import type { Goal, Origin } from "./core.ts";
import { Unsupported } from "./unsupported.ts";

export interface Helper {
  readonly name: string;
  /** What calls it: a function, or another helper. */
  readonly caller: string;
  /** How many places are inputs. The result comes after them. */
  readonly inputs: number;
  /** The caller's place for each input after the index, if there is one. */
  readonly captured: readonly number[];
  /** Where the parameters of the function are among the inputs, if known. */
  readonly parameters: readonly (number | undefined)[];
  /** Input 0 is an index into the tuple in this input. */
  readonly tuple: number | null;
  /**
   * A tuple of what the loop finds, the first find, each item with its index,
   * each answer of a goal, or an item that is given back if it passes a test.
   */
  readonly result: "tuple" | "first" | "items" | "answers" | "test";
  /** The input that is an item, for a test. The caller's place is its tuple. */
  readonly item?: number;
  /** How many values the result has, if it is a tuple of a known length. */
  readonly parts: number | null;
  readonly body: Goal;
}

type Known = ReadonlySet<number>;
type Item = Extract<Goal, { readonly kind: "item" }>;
type Either = Extract<Goal, { readonly kind: "or" }>;

export const all = (goals: readonly Goal[]): Goal => {
  const flat = goals.flatMap(steps);
  const [only] = flat;
  return flat.length === 1 && only !== undefined ? only : { kind: "and", goals: flat };
};
/** Refused unless the place is known here: a condition may leave nothing waiting. */
const need = (place: number): Goal => ({
  kind: "if",
  own: 0,
  condition: same(place, place),
  thenGoal: { kind: "yes" },
  elseGoal: { kind: "no" },
});
export const steps = (goal: Goal): readonly Goal[] =>
  goal.kind === "and" ? goal.goals.flatMap(steps) : goal.kind === "yes" ? [] : [goal];
const same = (left: number, right: number): Goal => ({ kind: "same", left, right });

/** Say where the goals come from that do not say so already. */
export function marked(goal: Goal, origin: Origin): Goal {
  if (goal.origin !== undefined) return goal;
  if (goal.kind !== "and") return { ...goal, origin };
  if (goal.goals.every((each) => each.origin !== undefined)) return goal;
  return { ...goal, goals: goal.goals.map((each) => marked(each, origin)) };
}

/** The same goal on other places. */
export function move(goal: Goal, to: (place: number) => number): Goal {
  const inner = (each: Goal) => move(each, to);
  switch (goal.kind) {
    case "yes":
    case "no":
    case "called":
      return goal;
    case "same":
    case "at most":
    case "below":
      return { ...goal, left: to(goal.left), right: to(goal.right) };
    case "literal":
    case "letter":
    case "number":
    case "character":
      return { ...goal, place: to(goal.place) };
    case "pack":
      return { ...goal, place: to(goal.place), items: goal.items.map(to) };
    case "arithmetic":
      return { ...goal, left: to(goal.left), right: to(goal.right), result: to(goal.result) };
    case "item":
      return { ...goal, tuple: to(goal.tuple), index: to(goal.index), result: to(goal.result) };
    case "tail":
      return { ...goal, tuple: to(goal.tuple), result: to(goal.result) };
    case "or":
      return { ...goal, left: inner(goal.left), right: inner(goal.right) };
    case "and":
      return { ...goal, goals: goal.goals.map(inner) };
    case "call":
      return { ...goal, args: goal.args.map(to) };
    case "if":
      return {
        ...goal,
        own: to(goal.own),
        condition: inner(goal.condition),
        thenGoal: inner(goal.thenGoal),
        elseGoal: inner(goal.elseGoal),
      };
    case "once":
      return { ...goal, own: to(goal.own), goal: inner(goal.goal) };
    case "all":
      return {
        ...goal,
        own: to(goal.own),
        goal: inner(goal.goal),
        item: to(goal.item),
        whole: to(goal.whole),
      };
    case "for":
      return {
        ...goal,
        own: to(goal.own),
        condition: inner(goal.condition),
        goal: inner(goal.goal),
        item: to(goal.item),
        whole: to(goal.whole),
      };
  }
}
/** How many goals there are in one, with itself. */
export function sizeOf(goal: Goal): number {
  const all = (goals: readonly Goal[]): number =>
    goals.reduce((sum, each) => sum + sizeOf(each), 1);
  switch (goal.kind) {
    case "and":
      return all(goal.goals);
    case "or":
      return all([goal.left, goal.right]);
    case "if":
      return all([goal.condition, goal.thenGoal, goal.elseGoal]);
    case "for":
      return all([goal.condition, goal.goal]);
    case "once":
    case "all":
      return all([goal.goal]);
    default:
      return 1;
  }
}
/** A goal and all goals inside of it. */
export function goalsIn(goal: Goal): readonly Goal[] {
  switch (goal.kind) {
    case "and":
      return goal.goals.flatMap(goalsIn);
    case "or":
      return [goal, ...[goal.left, goal.right].flatMap(goalsIn)];
    case "if":
      return [goal, ...[goal.condition, goal.thenGoal, goal.elseGoal].flatMap(goalsIn)];
    case "for":
      return [goal, ...[goal.condition, goal.goal].flatMap(goalsIn)];
    case "once":
    case "all":
      return [goal, ...goalsIn(goal.goal)];
    default:
      return [goal];
  }
}
/** The numbers that are written in a goal. */
export const numbersIn = (goal: Goal): readonly bigint[] =>
  goalsIn(goal).flatMap((each) => (each.kind === "literal" ? [each.value] : []));
/** A place outside of the goal, or a part of one: `r[1]`, and which. */
export interface PartOf {
  readonly place: number;
  readonly path: readonly bigint[];
}
/** The tuple that these are the parts of, in order. */
function wholeOf(parts: readonly (PartOf | undefined)[]): PartOf | undefined {
  const [first] = parts;
  if (first === undefined) return undefined;
  const whole = { place: first.place, path: first.path.slice(0, -1) };
  const isPart = (part: PartOf | undefined, at: number): boolean =>
    part?.place === whole.place &&
    part.path.length === whole.path.length + 1 &&
    part.path.every((index, depth) => index === (whole.path[depth] ?? BigInt(at)));
  return parts.every(isPart) ? whole : undefined;
}
/**
 * Where a function looks for an item at an index that it is given: `r[1]` and i in `r[1][i]`.
 * A guess, as it doesn't matter here which alternative the goals are in.
 */
export function lookups(
  goals: readonly Goal[],
  arity: number,
): readonly (readonly [PartOf, number])[] {
  const literals = new Map(
    goals.flatMap((goal) => (goal.kind === "literal" ? [[goal.place, goal.value] as const] : [])),
  );
  const found = new Map<number, PartOf>();
  for (let at = 0; at < arity; at++) found.set(at, { place: at, path: [] });
  const learn = (at: number, part: PartOf | undefined): boolean => {
    if (part === undefined || found.has(at)) return false;
    found.set(at, part);
    return true;
  };
  for (let isNew = true; isNew;) {
    isNew = false;
    for (const goal of goals) {
      if (goal.kind === "same") {
        const { left, right } = goal;
        isNew = learn(left, found.get(right)) || learn(right, found.get(left)) || isNew;
      } else if (goal.kind === "item") {
        const [tuple, index] = [found.get(goal.tuple), literals.get(goal.index)];
        if (tuple !== undefined && index !== undefined)
          isNew = learn(goal.result, { ...tuple, path: [...tuple.path, index] }) || isNew;
      } else if (goal.kind === "pack") {
        // `r = (a, b)` takes r apart, or puts its parts together again.
        const whole = found.get(goal.place) ?? wholeOf(goal.items.map((item) => found.get(item)));
        isNew = learn(goal.place, whole) || isNew;
        if (whole !== undefined)
          for (const [at, item] of goal.items.entries())
            isNew = learn(item, { ...whole, path: [...whole.path, BigInt(at)] }) || isNew;
      }
    }
  }
  return goals.flatMap((goal) => {
    if (goal.kind !== "item") return [];
    const [tuple, index] = [found.get(goal.tuple), found.get(goal.index)];
    return tuple === undefined || index === undefined || index.path.length > 0
      ? []
      : [[tuple, index.place] as const];
  });
}
/** Every place that a goal mentions. */
export function placesIn(goal: Goal): Known {
  const places = new Set<number>();
  const visit = (each: Goal): void => {
    switch (each.kind) {
      case "and":
        each.goals.forEach(visit);
        return;
      case "or":
        visit(each.left);
        visit(each.right);
        return;
      case "if":
        [each.condition, each.thenGoal, each.elseGoal].forEach(visit);
        return;
      case "once":
        visit(each.goal);
        return;
      case "all":
      case "for":
        places.add(each.item).add(each.whole);
        if (each.kind === "for") visit(each.condition);
        visit(each.goal);
        return;
      default:
        move(each, (place) => {
          places.add(place);
          return place;
        });
    }
  };
  visit(goal);
  return places;
}
type Call = Extract<Goal, { readonly kind: "call" }>;
const callGoals = (goal: Goal): readonly Call[] => {
  switch (goal.kind) {
    case "call":
      return [goal];
    case "and":
      return goal.goals.flatMap(callGoals);
    case "or":
      return [goal.left, goal.right].flatMap(callGoals);
    case "if":
      return [goal.condition, goal.thenGoal, goal.elseGoal].flatMap(callGoals);
    case "once":
    case "all":
      return callGoals(goal.goal);
    case "for":
      return [goal.condition, goal.goal].flatMap(callGoals);
    default:
      return [];
  }
};
export const callsIn = (goal: Goal): ReadonlySet<string> =>
  new Set(callGoals(goal).map(({ callee }) => callee));
/**
 * The functions that this goal calls for each item of a tuple, and which
 * argument the item is. The result is then taken to be the tuple, so whoever
 * proves the goal has to show that they give back that argument.
 */
export const returningIn = (goal: Goal): ReadonlyMap<string, number> =>
  new Map(
    callGoals(goal).flatMap(({ callee, take }) =>
      typeof take === "object" ? [[callee, take.each] as const] : [],
    ),
  );

/** How many items the value of this place has, if a tuple is written out wherever it gets one. */
export function writtenLength(goal: Goal, place: number): number | null {
  const goals = goalsIn(goal);
  const places = equalPlaces(place, goals);
  const lengths = goals.flatMap((each) =>
    each.kind === "pack" && places.has(each.place) ? [each.items.length] : [],
  );
  const [first] = lengths;
  return first !== undefined && lengths.every((each) => each === first) ? first : null;
}

/** The places of the items of this tuple, if these goals write it out. */
function writtenItems(goals: readonly Goal[], place: number): readonly number[] | null {
  const places = equalPlaces(place, goals);
  const pack = goals.find((each) => each.kind === "pack" && places.has(each.place));
  return pack?.kind === "pack" ? pack.items : null;
}
/** The places that surely have a value once this goal has ended with nothing waiting. */
export function settledBy(goal: Goal): readonly number[] {
  switch (goal.kind) {
    case "and":
      return goal.goals.flatMap(settledBy);
    case "same":
    case "literal":
    case "letter":
    case "pack":
    case "arithmetic":
    case "at most":
    case "below":
    case "number":
    case "character":
    case "item":
    case "tail":
      return [...placesIn(goal)];
    default:
      return [];
  }
}
/** Which places are known after these goals, and which goals still wait. */
function flow(goals: readonly Goal[], before: Known): { known: Set<number>; waiting: Goal[] } {
  const known = new Set(before);
  const has = (place: number) => known.has(place);
  const learn = (...places: readonly number[]) => {
    for (const place of places) known.add(place);
    return true;
  };
  /** Run a goal if it can run now. */
  const runs = (goal: Goal): boolean => {
    switch (goal.kind) {
      case "same":
        return (has(goal.left) || has(goal.right)) && learn(goal.left, goal.right);
      case "literal":
      case "letter":
        return learn(goal.place);
      case "pack":
        return (has(goal.place) || goal.items.every(has)) && learn(goal.place, ...goal.items);
      case "arithmetic":
        return has(goal.left) && has(goal.right) && learn(goal.result);
      case "at most":
      case "below":
        return has(goal.left) && has(goal.right);
      case "number":
      case "character":
        return has(goal.place);
      case "item":
        return has(goal.tuple) && has(goal.index) && learn(goal.result);
      case "tail":
        return has(goal.tuple) && learn(goal.result);
      case "call":
        return learn(...goal.args);
      case "or": {
        const right = flow(steps(goal.right), known).known;
        const left = flow(steps(goal.left), known).known;
        // A branch that fails says nothing.
        if (fails(goal.left)) return learn(...right);
        if (fails(goal.right)) return learn(...left);
        return learn(...[...left].filter((place) => right.has(place)));
      }
      case "if": {
        const inside = knownAfter(goal.condition, known);
        const yes = flow(steps(goal.thenGoal), inside).known;
        const no = flow(steps(goal.elseGoal), known).known;
        if (fails(goal.elseGoal)) return learn(...yes);
        if (fails(goal.thenGoal)) return learn(...no);
        return learn(...[...yes].filter((place) => no.has(place)));
      }
      case "once":
        return learn(...knownAfter(goal.goal, known));
      case "all":
      case "for":
        return learn(goal.whole);
      case "and":
        return goal.goals.every(runs);
      case "yes":
      case "no":
      case "called":
        return true;
    }
  };
  let waiting: Goal[] = [];
  for (const goal of goals) {
    waiting.push(goal);
    for (;;) {
      const ran = waiting.findIndex(runs);
      if (ran < 0) break;
      waiting = waiting.filter((_, at) => at !== ran);
    }
  }
  return { known, waiting };
}
/**
 * When a function may be called. The first two are for those that `orderless.ts` is about: whether a call
 * that waits keeps later goals from choosing. One that is in neither has one answer at most.
 */
export type CallOrder = "free" | "holds choices" | "may choose";
export type Orders = ReadonlyMap<string, CallOrder>;
/**
 * Whether this has to wait for a value that isn't known yet. An `if` and a loop give no name from outside
 * a value, so what their conditions mention has to have one. For `orders` see `orderless.ts`.
 */
function hasToWait(goal: Goal, known: Known, orders: Orders): boolean {
  if (goal.kind === "call")
    return (
      goal.take === undefined &&
      ["free", "holds choices"].includes(orders.get(goal.callee) ?? "") &&
      !goal.args.some((each) => known.has(each))
    );
  if ((goal.kind !== "if" && goal.kind !== "for" && goal.kind !== "all") || !isSingle(goal))
    return false;
  const { own } = goal;
  const needs = goal.kind === "if" ? placesIn(goal.condition) : placesIn(goal);
  const whole = goal.kind === "if" ? null : goal.whole;
  return [...needs].some((place) => place < own && place !== whole && !known.has(place));
}
/** Whether nothing after this may choose while it waits. An `if` is so, as its branches might choose. */
function holdsLater(goal: Goal, orders: Orders): boolean {
  switch (goal.kind) {
    case "if":
      return goal.isTest !== true;
    case "call":
      return orders.get(goal.callee) !== "free";
    // The rounds of a loop are part of what it is in. Its condition isn't, nor is what is checked.
    case "for":
      return holdsLater(goal.goal, orders);
    case "and":
      return goal.goals.some((each) => holdsLater(each, orders));
    case "or":
      return holdsLater(goal.left, orders) || holdsLater(goal.right, orders);
    default:
      return false;
  }
}
/** Whether this, or what it comes to, may have several answers. What is checked is a search of its own. */
function mayChoose(goal: Goal, known: Known, orders: Orders): boolean {
  const inside = (each: Goal, before = known): boolean => mayChoose(each, before, orders);
  switch (goal.kind) {
    case "item":
      return !known.has(goal.index);
    case "call":
      return typeof goal.take === "object" || orders.get(goal.callee) === "may choose";
    // Also if only one of them, or none, can have an answer, as in `()[i: int]`.
    case "or":
      return true;
    case "and": {
      const before = flow(goal.goals, known).known;
      return goal.goals.some((each) => inside(each, before));
    }
    case "if":
      return inside(goal.thenGoal, knownAfter(goal.condition, known)) || inside(goal.elseGoal);
    case "for":
      return inside(goal.goal, knownAfter(goal.condition, known));
    default:
      return false;
  }
}
/**
 * The goals with each that has to wait moved to where it can run. In `(name: string, k) = xs[i: int]`
 * the test of the name is written before the search that gives it a value. Only what has one answer at
 * most is moved, so the answers stay in order. As in the Machine, a search waits for an earlier `if`, and
 * `xs[i]` is a search for good if i has no value where it comes first.
 */
function whenKnown(goals: readonly Goal[], before: Known, orders: Orders): readonly Goal[] {
  if (!goals.some((goal) => hasToWait(goal, before, orders))) return goals;
  const ordered: Goal[] = [];
  let waiting: readonly { readonly goal: Goal; readonly chooses: boolean }[] = [];
  const known = (): Known => knownWithSearches(ordered, before);
  const isHeld = (earlier: typeof waiting): boolean =>
    earlier.some(({ goal }) => holdsLater(goal, orders));
  for (const goal of goals) {
    const chooses = mayChoose(goal, known(), orders);
    if (hasToWait(goal, known(), orders) || (chooses && isHeld(waiting))) {
      waiting = [...waiting, { goal, chooses }];
      continue;
    }
    ordered.push(goal);
    for (;;) {
      const ready = waiting.findIndex(
        (each, at) =>
          !hasToWait(each.goal, known(), orders) && !(each.chooses && isHeld(waiting.slice(0, at))),
      );
      const next = waiting[ready];
      if (next === undefined) break;
      ordered.push(next.goal);
      waiting = waiting.filter((_, at) => at !== ready);
    }
  }
  // The Machine would be stuck with that search, even one that finds nothing.
  if (waiting.some(({ chooses }, at) => chooses && isHeld(waiting.slice(0, at))))
    throw new Unsupported("a search after an `if` that waits for a value");
  return [...ordered, ...waiting.map(({ goal }) => goal)];
}
/** Those of these goals that only give a value to a place which has none yet, so they can't fail. */
function definitionsIn(goals: readonly Goal[], before: Known): readonly Goal[] {
  const defined = new Set(before);
  // Two tuples with the same items count as one place elsewhere. Here each is a definition.
  const equations = goals.filter(({ kind }) => kind === "same");
  return goals.filter((goal) => {
    if (goal.kind !== "pack" && goal.kind !== "literal" && goal.kind !== "letter") return false;
    // A part without a value may be this tuple itself, as in `a = (b,); b = (a,)`, which fails.
    if (goal.kind === "pack" && !goal.items.every((item) => defined.has(item))) return false;
    const places = equalPlaces(goal.place, equations);
    const isNew = ![...places].some((place) => defined.has(place));
    for (const place of places) defined.add(place);
    return isNew;
  });
}
/** What is known after these goals, where a search through a tuple has found an item by then. */
function knownWithSearches(goals: readonly Goal[], before: Known): Known {
  let given = before;
  for (;;) {
    const { known } = flow(goals, given);
    const found = goals.flatMap((goal) =>
      goal.kind === "item" && known.has(goal.tuple) ? [goal.index, goal.result] : [],
    );
    if (found.every((place) => known.has(place))) return known;
    given = new Set([...given, ...found]);
  }
}
/** What is known after a condition, or another part that ends with nothing waiting. See `settledBy`. */
const knownAfter = (goal: Goal, before: Known): Known =>
  new Set([...flow(steps(goal), before).known, ...settledBy(goal)]);
const fails = (goal: Goal): boolean => steps(goal).some(({ kind }) => kind === "no");

type Plan =
  | { readonly kind: "plain" }
  | { readonly kind: "search"; readonly at: number; readonly item: Item }
  | { readonly kind: "split"; readonly at: number; readonly either: Either };
/**
 * Whether each item is looked for at an index that is known, whatever is chosen before it. Then
 * there is no need to go through the choices, of which three with eight ways make 512.
 */
const isPlain = (goals: readonly Goal[], known: Known, from = 0): boolean =>
  goals.every((goal, at) => {
    if (at < from) return true;
    const before = goals.slice(0, at);
    if (goal.kind === "item") return flow(before, known).known.has(goal.index);
    if (goal.kind !== "or") return true;
    return [goal.left, goal.right].every((branch) =>
      isPlain([...before, ...steps(branch)], known, at),
    );
  });
/** Where the first search through a tuple is, or a choice that leads to one. */
function planFor(goals: readonly Goal[], known: Known): Plan {
  return isPlain(goals, known) ? { kind: "plain" } : planOf(goals, known);
}
function planOf(goals: readonly Goal[], known: Known): Plan {
  for (const [at, goal] of goals.entries()) {
    if (goal.kind === "item") {
      const before = flow(goals.slice(0, at), known).known;
      if (before.has(goal.tuple) && !before.has(goal.index))
        return { kind: "search", at, item: goal };
    }
    if (goal.kind === "or") {
      const branches = [goal.left, goal.right].map((branch) =>
        planOf([...goals.slice(0, at), ...steps(branch), ...goals.slice(at + 1)], known),
      );
      if (branches.some(({ kind }) => kind !== "plain")) return { kind: "split", at, either: goal };
    }
  }
  return { kind: "plain" };
}

/** Goals that only compare or build values, whatever is known of them. */
const isShape = ({ kind }: Goal): boolean =>
  kind === "same" || kind === "literal" || kind === "letter" || kind === "pack";
/** A table with more items than this is gone through by a loop. */
const mostListed = 32;
/** The same for a loop that may leave items out. */
const mostFiltered = 4;
/** In how many ways the choices among these goals can be made. */
const waysOf = (goals: readonly Goal[]): number =>
  goals.reduce((ways, goal) => {
    if (goal.kind !== "or") return ways;
    return ways * (waysOf(steps(goal.left)) + waysOf(steps(goal.right)));
  }, 1);
/** Goals with at most one answer that wait by themselves if they have to. */
const isEquation = (goal: Goal): boolean =>
  isShape(goal) || waitsForNumbers(goal) || goal.kind === "called";
const waitsForNumbers = ({ kind }: Goal): boolean =>
  ["arithmetic", "at most", "below", "number", "character"].includes(kind);
/** Whether no choice is made in a goal that shows in its answers. */
function isSingle(goal: Goal): boolean {
  switch (goal.kind) {
    case "or":
      return [goal.left, goal.right].some(fails) && isSingle(goal.left) && isSingle(goal.right);
    case "and":
      return goal.goals.every(isSingle);
    case "if":
      return isSingle(goal.thenGoal) && isSingle(goal.elseGoal);
    case "for":
      return isSingle(goal.goal);
    default:
      return true;
  }
}
const orOf = (ways: readonly Goal[]): Goal =>
  ways.reduceRight<Goal>((right, left) => ({ kind: "or", left, right }), { kind: "no" });
/**
 * In how many ways a condition can have no answer. Each way through its choices has a reason of its own
 * then, so with 7 ways that compare three things each these are more than 2,000 worlds to look at. And
 * there are none if one of the ways compares nothing.
 */
function worldsWithout(goals: readonly Goal[], known: Known): number {
  const at = goals.findIndex((goal) => goal.kind === "or");
  const either = goals[at];
  if (either?.kind !== "or") return testsIn(goals, known);
  const without = (goal: Goal): number => worldsWithout(replace(goals, at, steps(goal)), known);
  return Math.min(mostWorlds + 1, without(either.left) * without(either.right));
}
/** How many of these goals may turn out false, about. */
function testsIn(goals: readonly Goal[], before: Known): number {
  const known = new Set(before);
  const define = (place: number): number => {
    const isTest = known.has(place);
    known.add(place);
    return Number(isTest);
  };
  return goals.reduce((tests, goal) => {
    switch (goal.kind) {
      case "same": {
        const isTest = known.has(goal.left) && known.has(goal.right);
        for (const place of [goal.left, goal.right]) known.add(place);
        return tests + Number(isTest);
      }
      case "literal":
      case "letter":
        return tests + define(goal.place);
      case "pack": {
        // To compare a tuple is to compare its items.
        const isNew = define(goal.place) === 0;
        const compared = goal.items.reduce((sum, item) => sum + define(item), 0);
        return isNew ? tests : tests + 1 + compared;
      }
      case "item": {
        const isWritten = writtenItems(goals, goal.tuple) !== null;
        return tests + define(goal.result) + Number(!isWritten);
      }
      case "yes":
      case "called":
      case "arithmetic":
        return tests;
      default:
        return tests + 1;
    }
  }, 0);
}
/** With more worlds than this each way through a condition is a helper of its own. */
const mostWorlds = 1_000;
/** But not with so few ways: in a helper nobody knows what the values are that it is given. */
const fewWays = 4;
const isLookedAtApart = (goals: readonly Goal[], known: Known): boolean =>
  choicesIn(all(goals)) > fewWays && worldsWithout(goals, known) > mostWorlds;
/** How many ways there are through the choices of a goal: 12 for `(1 | 2 | 3), (1 | 2 | 3 | 4)`. */
export function choicesIn(goal: Goal): number {
  switch (goal.kind) {
    case "or":
      return choicesIn(goal.left) + choicesIn(goal.right);
    case "and":
      return goal.goals.reduce((ways, each) => ways * choicesIn(each), 1);
    case "if":
      return Math.max(choicesIn(goal.thenGoal), choicesIn(goal.elseGoal));
    default:
      return 1;
  }
}
/** Whether goals choose among many values and then test what they chose. */
const isSearchOfMany = (goals: readonly Goal[]): boolean =>
  goals.some((goal) => !isEquation(goal) && choicesIn(goal) === 1) &&
  !isListed(choicesIn(all(goals)));
/** Goals before a search, apart from equations that wait for what it finds. */
function divide(before: readonly Goal[], known: Known) {
  const { known: inside, waiting } = flow(before, known);
  if (!waiting.every(isEquation)) throw new Unsupported("a search inside what waits for it");
  return { inside, waiting, ready: before.filter((goal) => !waiting.includes(goal)) };
}
/** Refuse if `flow` cannot tell whether earlier goals gave a place a value. */
function mustBeClear(ready: readonly Goal[], rest: readonly Goal[], inside: Known): void {
  const later = placesIn(all(rest));
  for (const place of placesIn(all(ready)))
    if (later.has(place) && !inside.has(place))
      throw new Unsupported("a search after a value that may be unknown");
}

/**
 * The tuple of which `all { goal }` gives all items but the first, or null if it does something
 * else: `all { i: int; i > 0; xs[i] }` with an `item` that is `xs[i]`. Nothing proves that this is
 * right, so only that shape is taken, and whatever isn't known to belong to it is refused. The
 * index, the zero and the item have to be three different places of the loop itself (from `own`
 * on). A place from outside would be waited for, and two that are equal are one more condition.
 */
function restOf(goal: Goal, item: number, own: number, known: Known): number | null {
  const goals = steps(goal).filter((each) => !isNothing(each));
  const looked = goals.find((each) => each.kind === "item");
  const above = goals.find((each) => each.kind === "below");
  const zero = goals.find((each) => each.kind === "literal");
  if (looked === undefined || above === undefined || zero?.value !== 0n) return null;
  const [indexes, results, zeros] = [
    equalPlaces(looked.index, goals),
    equalPlaces(looked.result, goals),
    equalPlaces(zero.place, goals),
  ];
  const classes = [indexes, results, zeros];
  const isLocal = classes.every((places) => [...places].every((at) => at >= own && !known.has(at)));
  const areDifferent =
    !indexes.has(looked.result) && !indexes.has(zero.place) && !results.has(zero.place);
  const isShape = goals.every((each) => {
    switch (each.kind) {
      case "item":
      case "literal":
        return each === looked || each === zero;
      case "below":
        return each === above && zeros.has(above.left) && indexes.has(above.right);
      case "number":
        return indexes.has(each.place);
      case "same":
        // Both sides are in one of the three, or this is about something else.
        return classes.some((places) => places.has(each.left));
      default:
        return false;
    }
  });
  const isRest = isLocal && areDifferent && isShape && results.has(item);
  return isRest && known.has(looked.tuple) ? looked.tuple : null;
}

/**
 * What is left of a relation if all that waits for numbers never happens. If
 * it ends, a run ends in which those comparisons come too late. Null if the
 * rest depends on them, or on a function whose body runs here, as the Machine
 * does not look into calls. Null too if it could call itself without making a
 * choice, which is when the Machine looks ahead. `nameOf` gives the relation
 * for a call, or null if there is none that ends in this way.
 */
export function unguarded(goal: Goal, nameOf: (callee: string) => string | null): Goal | null {
  let forked = false;
  const visit = (each: Goal): Goal | null => {
    switch (each.kind) {
      case "yes":
      case "no":
      case "same":
      case "literal":
      case "letter":
      case "pack":
        return each;
      case "number":
      case "character":
      case "at most":
      case "below":
        return { kind: "yes" };
      case "and": {
        const parts = each.goals.map(visit);
        return parts.every((part) => part !== null) ? all(parts) : null;
      }
      case "or": {
        forked = true;
        const [left, right] = [visit(each.left), visit(each.right)];
        return left === null || right === null ? null : { kind: "or", left, right };
      }
      case "call": {
        const callee = nameOf(each.callee);
        const isFine = forked && each.take === undefined && callee !== null;
        return isFine ? { ...each, callee } : null;
      }
      default:
        return null;
    }
  };
  return visit(goal);
}

/**
 * The name of the relation that runs a function from the places that are
 * known, its result last, and gives the tuple of the others. `ahead` says that
 * some of those are known from equations after the call. Null if nothing is known.
 */
export type Backwards = (
  callee: string,
  known: readonly boolean[],
  ahead: boolean,
) => string | null;

/** Functions that give back the argument at a place, or the tuple of all their arguments. */
export type Tests = ReadonlyMap<string, number | "all">;
/** What collects or uses the answers of a condition. */
type Use =
  | { readonly kind: "all"; readonly item: number }
  | { readonly kind: "for"; readonly item: number; readonly body: Goal };

interface Shared {
  readonly helpers: Helper[];
  /** Where the construct comes from that is being lowered. */
  origin: Origin | undefined;
  /** Relations that may give several answers. */
  readonly several: ReadonlySet<string>;
  /** Functions that return the argument at a place, if they have an answer. */
  readonly tests: Tests;
  readonly orders: Orders;
  /** The function, and those that are defined together with it. */
  readonly recursive: ReadonlySet<string>;
  readonly backwards: Backwards;
  /** Whether the inputs of the relation come from equations after its call. */
  readonly ahead: boolean;
}
/** Rewrites the goals of one relation. */
class Lowering {
  private next: number;
  /** Whether these goals are for one item of a table, and run beside those for the others. */
  private isInAlternative = false;
  private readonly owner: string;
  private readonly parameters: readonly (number | undefined)[];
  private readonly shared: Shared;
  constructor(
    owner: string,
    next: number,
    parameters: readonly (number | undefined)[],
    shared: Shared,
  ) {
    this.owner = owner;
    this.next = next;
    this.parameters = parameters;
    this.shared = shared;
  }

  private fresh(): number {
    return this.next++;
  }
  /** Whether the goals can have more answers than those of choices in them. */
  private givesSeveral(goals: readonly Goal[]): boolean {
    return goals.some((goal) => {
      switch (goal.kind) {
        case "call":
          return this.shared.several.has(goal.callee);
        case "and":
          return this.givesSeveral(goal.goals);
        case "or":
          return this.givesSeveral([goal.left, goal.right]);
        case "if":
          return this.givesSeveral([goal.thenGoal, goal.elseGoal]);
        default:
          return false;
      }
    });
  }

  /** Goals outside any construct that counts answers. */
  sequence(goals: readonly Goal[], known: Known): Goal {
    const done: Goal[] = [];
    let left = whenKnown(goals, known, this.shared.orders);
    for (;;) {
      const [goal, ...rest] = left;
      if (goal === undefined) return all(done);
      left = rest;
      const before = flow(done, known).known;
      if (goal.kind === "call") {
        const ahead = this.ahead(goal, done, rest, known);
        if (ahead !== null) {
          done.push(...rest.slice(0, ahead.count).filter(isShape));
          left = rest.filter((each, at) => at >= ahead.count || !isShape(each));
        }
        const now = ahead?.known ?? before;
        const turned = this.turned(goal, now, ahead !== null || this.shared.ahead);
        done.push(...steps(goal.origin === undefined ? turned : marked(turned, goal.origin)));
        continue;
      }
      done.push(this.single(goal, before));
    }
  }
  /**
   * How many of the goals after a call the Machine tries before a choice in it,
   * and what is known then. Null if that is no more than what is known anyway.
   *
   * This claims as little as possible. The Machine does not look into calls,
   * nor go back to arithmetic that waits from before, so only plain equations
   * count, up to the first call.
   */
  private ahead(
    { args }: Extract<Goal, { readonly kind: "call" }>,
    done: readonly Goal[],
    rest: readonly Goal[],
    known: Known,
  ): { readonly count: number; readonly known: Known } | null {
    const { known: before, waiting } = flow(done, known);
    if (args.slice(0, -1).every((place) => before.has(place))) return null;
    const tried = count(rest, (each) => isEquation(each) && each.kind !== "called");
    const shapes = [...waiting, ...rest.slice(0, tried)].filter(isShape);
    const later = flow(shapes, before).known;
    const isMore = args.some((place) => later.has(place) && !before.has(place));
    return isMore ? { count: tried, known: later } : null;
  }
  /** A call from what is known now, which may include its result. */
  private turned(
    goal: Extract<Goal, { readonly kind: "call" }>,
    known: Known,
    ahead: boolean,
  ): Goal {
    const { callee, args } = goal;
    const pattern = args.map((place) => known.has(place));
    if (goal.take !== undefined) return goal;
    if (!ahead && pattern.slice(0, -1).every((is) => is)) {
      const result = args.at(-1);
      if (result === undefined || !known.has(result)) return goal;
      // A promise is about a result that isn't known before the call.
      const found = this.fresh();
      return all([{ ...goal, args: [...args.slice(0, -1), found] }, same(result, found)]);
    }
    const relation = this.shared.backwards(callee, pattern, ahead);
    if (relation === null) return goal;
    const found = this.fresh();
    const unknown = args.filter((place) => !known.has(place));
    const given = args.filter((place) => known.has(place));
    return all([
      {
        kind: "call",
        callee: relation,
        args: [...given, found],
      },
      joined(found, unknown),
    ]);
  }
  private single(goal: Goal, known: Known): Goal {
    const { origin: before } = this.shared;
    const origin = goal.origin ?? before;
    this.shared.origin = origin;
    const lowered = this.lowered(goal, known);
    this.shared.origin = before;
    return origin === undefined ? lowered : marked(lowered, origin);
  }
  private lowered(goal: Goal, known: Known): Goal {
    switch (goal.kind) {
      case "item": {
        if (known.has(goal.index) || !known.has(goal.tuple)) return all([need(goal.index), goal]);
        const [from, found] = [this.fresh(), this.fresh()];
        const [index, item] = [this.fresh(), this.fresh()];
        return all([
          { kind: "literal", place: from, value: 0n },
          { kind: "call", callee: this.items(), args: [from, goal.tuple, found] },
          { kind: "pack", place: found, items: [index, item] },
          same(goal.index, index),
          same(goal.result, item),
        ]);
      }
      case "or":
        return {
          kind: "or",
          left: this.sequence(steps(goal.left), known),
          right: this.sequence(steps(goal.right), known),
        };
      case "if": {
        const condition = this.condition(steps(goal.condition), known, goal.own, goal.thenGoal);
        const inside = knownAfter(goal.condition, known);
        return {
          kind: "if",
          own: goal.own,
          condition,
          thenGoal: this.sequence(steps(goal.thenGoal), inside),
          elseGoal: this.sequence(steps(goal.elseGoal), known),
        };
      }
      case "once":
        return { ...goal, goal: this.sequence(steps(goal.goal), known) };
      case "all": {
        const tuple = restOf(goal.goal, goal.item, goal.own, known);
        if (tuple !== null) return { kind: "tail", tuple, result: goal.whole };
        const use: Use = { kind: "all", item: goal.item };
        return this.collect(steps(goal.goal), use, goal.whole, goal.own, known);
      }
      case "for": {
        const use: Use = { kind: "for", item: goal.item, body: goal.goal };
        return this.collect(steps(goal.condition), use, goal.whole, goal.own, known);
      }
      default:
        return goal;
    }
  }

  /** `whole` is the tuple of what `use` makes of each answer of the goals. */
  private collect(
    written: readonly Goal[],
    use: Use,
    whole: number,
    own: number,
    known: Known,
  ): Goal {
    const goals = whenKnown(written, known, this.shared.orders);
    const every =
      this.everyItem(goals, use, whole, known) ?? this.testItems(goals, use, whole, own, known);
    if (every !== null) return every;
    const plan = planFor(goals, known);
    if (this.givesSeveral(goals)) return this.collectAnswers(goals, use, whole, own, known);
    // Each choice that may find nothing makes two cases of each one before, as with
    // `d := (-1 | 0 | 1); xs[i + d] = '*'`. So each is a helper of its own.
    const ways = waysOf(goals);
    const isLookup = goals.some(({ kind }) => kind === "item");
    const isEach =
      plan.kind !== "search" && ways <= mostListed && (isLookup ? ways > 1 : ways > mostFiltered);
    if (isEach && !goals.every((goal) => isShape(goal) || goal.kind === "or"))
      return this.collectEach(goals, use, whole, own, known);
    if (plan.kind === "plain" && isSearchOfMany(goals))
      return this.collectAnswers(goals, use, whole, own, known);
    switch (plan.kind) {
      case "plain": {
        const goal = this.sequence(goals, known);
        if (use.kind === "all") return { kind: "all", own, goal, item: use.item, whole };
        const body = this.sequence(steps(use.body), knownAfter(all(goals), known));
        return { kind: "for", own, condition: goal, goal: body, item: use.item, whole };
      }
      case "split": {
        if (ways > mostListed) return this.collectAnswers(goals, use, whole, own, known);
        // all{ a | b } is all{ a } joined to all{ b }.
        const [left, right] = [this.fresh(), this.fresh()];
        const branch = (goal: Goal, part: number) =>
          this.collect(replace(goals, plan.at, steps(goal)), use, part, own, known);
        return all([
          branch(plan.either.left, left),
          branch(plan.either.right, right),
          { kind: "arithmetic", operator: "+", left, right, result: whole },
        ]);
      }
      case "search": {
        const before = goals.slice(0, plan.at);
        const ways = before.every(isEquation) ? this.listed(goals, plan, known) : null;
        // Each item that may be left out makes two cases of each one before. So if there are many, then each
        // is a helper of its own, with the constants in it. What is said of the index alone, as in
        // `i: int`, leaves out none.
        const { index: looked } = plan.item;
        const isOfIndex = (goal: Goal): boolean => {
          const same = equalPlaces(looked, goals);
          return [...placesIn(goal)].every((place) => same.has(place));
        };
        const isAll = goals.every(
          (goal) =>
            isShape(goal) || goal.kind === "item" || goal.kind === "called" || isOfIndex(goal),
        );
        const isFew = isAll || (ways !== null && ways.goals.length <= mostFiltered);
        const isListed = ways !== null && ways.goals.length <= mostListed;
        if (isListed && (isFew || ways.ready.every(isShape))) {
          // What only says what the table is comes once, before. All else belongs to the loop, as `n = 3`
          // does in `for (n = 3; x: (5, 6)) { x }`: if it fails, then the loop gives ().
          const shared = isFew && !this.isInAlternative ? definitionsIn(ways.ready, known) : [];
          const inside = knownAfter(all(shared), known);
          const left = ways.ready.filter((goal) => !shared.includes(goal));
          const before = this.isInAlternative;
          this.isInAlternative = true;
          const parts = ways.goals.map((each) => {
            const part = this.fresh();
            const goal = isFew
              ? this.collect([...left, ...each], use, part, own, inside)
              : this.collectAnswers([...ways.ready, ...each], use, part, own, known);
            return { part, goal };
          });
          this.isInAlternative = before;
          return all([
            ...shared,
            ...parts.map(({ goal }) => goal),
            ...this.joinedAll(
              parts.map(({ part }) => part),
              whole,
            ),
          ]);
        }
        // A search in a loop on its index would try the choices before it in
        // another order.
        if (!before.every(isSingle)) return this.collectAnswers(goals, use, whole, own, known);
        // What is no equation runs once, and before the index is known.
        if (!before.every(isEquation) || !known.has(plan.item.tuple))
          return this.hoist(goals, plan.at, own, known, (rest, inside, bound, rename) => ({
            thenGoal: this.collect(rest, renameUse(use, rename), whole, bound, inside),
            elseGoal: { kind: "pack", place: whole, items: [] },
          }));
        // The item may have got its value before the loop, and then no goal in it needs to mention it.
        const used = [...goals, use.kind === "all" ? same(use.item, use.item) : use.body];
        const { index } = plan.item;
        return this.loop("tuple", plan.item, used, own, known, whole, (inner, to, places) => {
          const [part, rest, { result }] = [inner.fresh(), inner.fresh(), places];
          const moved = goals.map((goal) => move(goal, to));
          return {
            found: all([
              inner.collect(
                [same(to(index), places.index), ...moved],
                renameUse(use, to),
                part,
                places.own,
                places.known,
              ),
              places.again(rest),
              { kind: "arithmetic", operator: "+", left: part, right: rest, result },
            ]),
            past: { kind: "pack", place: result, items: [] },
          };
        });
      }
    }
  }

  /**
   * `for (x: xs) { test[x] }` needs no helper: each item has to pass, and as
   * the test returns its argument, the loop returns xs.
   */
  private everyItem(goals: readonly Goal[], use: Use, whole: number, known: Known): Goal | null {
    if (use.kind !== "for") return null;
    const body = steps(use.body);
    const others = [...goals, ...body].filter((goal) => goal.kind !== "same" && !isNothing(goal));
    const [search, call, ...more] = others;
    if (search?.kind !== "item" || call?.kind !== "call" || more.length > 0) return null;
    const at = this.shared.tests.get(call.callee);
    if (typeof at !== "number" || call.take !== undefined || !goals.includes(search)) return null;
    // Places that are the same as the item, and as the result of the test.
    const equalTo = (place: number) => equalPlaces(place, [...goals, ...body]);
    const { args, callee } = call;
    const [result = whole] = args.slice(-1);
    const item = equalTo(search.result);
    const isOther = (place: number) => known.has(place) && !item.has(place);
    const isEach =
      known.has(search.tuple) &&
      !equalTo(search.index).has(search.result) &&
      equalTo(search.index).size === 1 &&
      !known.has(search.index) &&
      [...item, ...equalTo(result)].every((place) => !known.has(place)) &&
      equalTo(result).has(use.item) &&
      args.slice(0, -1).every((place, index) => (index === at ? item.has(place) : isOther(place)));
    if (!isEach) return null;
    const found = this.fresh();
    const given = args.slice(0, -1).map((place, index) => (index === at ? search.tuple : place));
    return all([
      { kind: "call", callee, args: [...given, found], take: { each: at } },
      same(whole, found),
    ]);
  }

  /**
   * `for (x: xs) { x > 0; x }` gives back xs itself if every item passes. The
   * body becomes a helper that gives back its item, which the last goal makes
   * sure of. A loop on the index could only say what holds from there on.
   */
  private testItems(
    goals: readonly Goal[],
    use: Use,
    whole: number,
    own: number,
    known: Known,
  ): Goal | null {
    if (use.kind !== "for") return null;
    const search = searchGivenBack(goals, use.body, use.item, own, this.shared.tests);
    if (search === null || !known.has(search.tuple)) return null;
    const names = goals.filter((goal) => goal !== search);
    const isItem = same(use.item, search.result);
    const body = all([...names, use.body, isItem]);
    const { recursive, tests } = this.shared;
    const recurs = [...callsIn(body)].some(
      (name) => recursive.has(name) && tests.get(name) !== "all",
    );
    if (recurs || this.givesSeveral([body])) return null;
    const inside = new Set(known).add(search.result);
    const { captured, inputs, rename } = this.scopeOf([body], own, inside, []);
    const { inner, to } = rename(inputs + 1);
    const item = captured.indexOf(search.result);
    const tested = inner.sequence(steps(move(all([...names, use.body]), to)), upTo(inputs));
    // The checker has to show that the condition leaves nothing out, and that the
    // body gives back the item. So it doesn't matter if this looked wrongly.
    const surely = (goal: Goal): Goal => ({
      kind: "once",
      mayFail: false,
      own: inner.fresh(),
      goal,
    });
    const first = names.length;
    const [before, after] = [steps(tested).slice(0, first), steps(tested).slice(first)];
    const given = captured.map((place, at) => (at === item ? search.tuple : place));
    const helper = {
      inputs,
      captured: given,
      tuple: null,
      result: "test",
      item,
      parts: null,
      body: all([
        { kind: "once", mayFail: false, own: inputs + 1, goal: all(before) },
        ...after,
        surely(move(isItem, to)),
        same(inputs, item),
      ]),
    } as const;
    const callee = this.add(inner.owner, helper, captured);
    const found = this.fresh();
    return all([
      { kind: "call", callee, args: [...given, found], take: { each: item } },
      same(whole, found),
    ]);
  }

  /**
   * `all { goals }` as a call that takes all answers of a helper. For a `for`,
   * the body is part of the helper, and has to give exactly one answer.
   */
  private collectAnswers(
    goals: readonly Goal[],
    use: Use,
    whole: number,
    own: number,
    known: Known,
  ): Goal {
    const goal: Goal =
      use.kind === "all"
        ? all(goals)
        : all([...goals, { kind: "once", mayFail: false, own: use.item, goal: use.body }]);
    const mentioned = all([goal, same(use.item, use.item)]);
    const { callee, captured } = this.answers(mentioned, [use.item], own, known);
    const list = this.fresh();
    return all([
      { kind: "call", callee, args: [...captured, list], take: "all" },
      same(whole, list),
    ]);
  }
  /** `all { a | b }` with a helper for each of the choices. */
  private collectEach(
    goals: readonly Goal[],
    use: Use,
    whole: number,
    own: number,
    known: Known,
  ): Goal {
    const at = goals.findIndex((goal) => goal.kind === "or");
    const either = goals[at];
    // What is found by a search before a choice comes first.
    if (either?.kind !== "or" || planFor(goals, known).kind === "search")
      return this.collectAnswers(goals, use, whole, own, known);
    const [left, right] = [this.fresh(), this.fresh()];
    const branch = (goal: Goal, part: number) =>
      this.collectEach(replace(goals, at, steps(goal)), use, part, own, known);
    return all([
      branch(either.left, left),
      branch(either.right, right),
      { kind: "arithmetic", operator: "+", left, right, result: whole },
    ]);
  }
  /** A helper with the answers of a goal, which is lowered in there by `inside`. */
  private answers(
    goal: Goal,
    outputs: readonly number[],
    own: number,
    known: Known,
    inside: (
      inner: Lowering,
      goals: readonly Goal[],
      to: (place: number) => number,
      inputs: number,
    ) => Goal = (inner, goals, _, inputs) => inner.sequence(goals, upTo(inputs)),
  ) {
    const scope = this.scopeOf([goal], own, known, outputs);
    const { captured, inputs, rename } = scope;
    const { inner, to } = rename(inputs + 1);
    const moved = inside(inner, steps(move(goal, to)), to, inputs);
    const helper = {
      inputs,
      captured,
      tuple: null,
      result: "answers",
      parts: outputs.length === 1 ? null : outputs.length,
      body: all([moved, joined(inputs, outputs.map(to))]),
    } as const;
    return { callee: this.add(inner.owner, helper, captured), captured };
  }

  /**
   * A search through a tuple that is written out is a choice between its items: the goals for each of
   * them, after what is `ready` before. Null if it isn't written out.
   */
  private listed(
    goals: readonly Goal[],
    { at, item: search }: Extract<Plan, { readonly kind: "search" }>,
    known: Known,
  ) {
    const before = goals.slice(0, at);
    const items = writtenItems(before, search.tuple);
    if (items === null) return null;
    const { inside, waiting, ready } = divide(before, known);
    const rest = [...waiting, ...goals.slice(at)];
    mustBeClear(ready, rest, inside);
    const chosen = (index: number): Goal => ({
      kind: "literal",
      place: search.index,
      value: BigInt(index),
    });
    return {
      ready,
      inside,
      goals: items.map((item, index) =>
        replace(rest, waiting.length, [chosen(index), same(search.result, item)]),
      ),
    };
  }
  /** That these tuples, one after the other, are the whole. */
  private joinedAll(parts: readonly number[], whole: number): readonly Goal[] {
    const [first, ...others] = parts;
    if (first === undefined) return [{ kind: "pack", place: whole, items: [] }];
    const goals: Goal[] = [];
    let left = first;
    for (const right of others) {
      const result = this.fresh();
      goals.push({ kind: "arithmetic", operator: "+", left, right, result });
      left = result;
    }
    return [...goals, same(whole, left)];
  }

  /** The first answer of goals with many ways through their choices, with a helper for each way. */
  private firstOfEach(
    goals: readonly Goal[],
    outputs: readonly number[],
    own: number,
    known: Known,
  ): Goal {
    const at = goals.findIndex((goal) => goal.kind === "or");
    const either = goals[at];
    // What is found by a search before a choice comes first.
    const isSplit = either?.kind === "or" && planFor(goals, known).kind !== "search";
    const ways = (goal: Goal): readonly Goal[] => replace(goals, at, steps(goal));
    const { callee, captured } = isSplit
      ? this.answers(
          { kind: "or", left: all(ways(either.left)), right: all(ways(either.right)) },
          outputs,
          own,
          known,
          (inner, [both], to, inputs) => {
            if (both?.kind !== "or") throw new Error("A choice was taken apart.");
            const branch = (goal: Goal): Goal =>
              inner.firstOfEach(steps(goal), outputs.map(to), inputs + 1, upTo(inputs));
            return { kind: "or", left: branch(both.left), right: branch(both.right) };
          },
        )
      : this.answers(all(goals), outputs, own, known);
    const first = this.fresh();
    return all([
      { kind: "call", callee, args: [...captured, first], take: "first" },
      joined(first, outputs),
    ]);
  }
  /** The goals of a condition, of which only the first answer matters. */
  private condition(written: readonly Goal[], known: Known, own: number, reader: Goal): Goal {
    const goals = whenKnown(written, known, this.shared.orders);
    const plan = planFor(goals, known);
    const read = placesIn(reader);
    const outputsOf = (used: readonly Goal[]) =>
      [...placesIn(all(used))].filter((place) => read.has(place) && !known.has(place));
    if (plan.kind !== "search" && isLookedAtApart(goals, known))
      return this.firstOfEach(goals, outputsOf(goals), own, known);
    if (this.givesSeveral(goals)) {
      const outputs = outputsOf(goals);
      const { callee, captured } = this.answers(all(goals), outputs, own, known);
      const first = this.fresh();
      return all([
        { kind: "call", callee, args: [...captured, first], take: "first" },
        joined(first, outputs),
      ]);
    }
    switch (plan.kind) {
      case "plain":
        return this.sequence(goals, known);
      case "split": {
        const branch = (goal: Goal) =>
          this.condition(replace(goals, plan.at, steps(goal)), known, own, reader);
        return { kind: "or", left: branch(plan.either.left), right: branch(plan.either.right) };
      }
      case "search": {
        const before = goals.slice(0, plan.at);
        const listed = this.listed(goals, plan, known);
        if (listed !== null && listed.goals.length <= mostListed) {
          const { ready, inside } = listed;
          const written = orOf(listed.goals.map(all));
          if (isLookedAtApart([...ready, written], known))
            return this.firstOfEach([...ready, written], outputsOf(goals), own, known);
          const ways = listed.goals.map((each) => this.condition(each, inside, own, reader));
          return all([this.sequence(ready, known), orOf(ways)]);
        }
        if (!before.every(isEquation) || !known.has(plan.item.tuple)) {
          const { inside, waiting, ready } = divide(before, known);
          const rest = [...waiting, ...goals.slice(plan.at)];
          mustBeClear(ready, rest, inside);
          return all([this.sequence(ready, known), this.condition(rest, inside, own, reader)]);
        }
        const outputs = outputsOf(goals);
        const { index } = plan.item;
        const found = this.fresh();
        const search = this.loop(
          "first",
          plan.item,
          goals,
          own,
          known,
          found,
          (inner, to, places) => {
            const moved = goals.map((goal) => move(goal, to));
            const results = joined(places.result, outputs.map(to));
            const condition = [same(to(index), places.index), ...moved];
            return {
              found: {
                kind: "if",
                own: places.own,
                condition: inner.condition(condition, places.known, places.own, results),
                thenGoal: results,
                elseGoal: places.again(places.result),
              },
              past: { kind: "no" },
            };
          },
          outputs,
        );
        return all([search, joined(found, outputs)]);
      }
    }
  }

  /** Run what a search needs first. It has at most one answer. */
  private hoist(
    shared: readonly Goal[],
    at: number,
    first: number,
    known: Known,
    then: (
      rest: readonly Goal[],
      inside: Known,
      bound: number,
      rename: (place: number) => number,
    ) => { thenGoal: Goal; elseGoal: Goal },
  ): Goal {
    // The places from `first` on are local, but keep their values after an `if`,
    // and the same goals may run again beside it. So these get places of their own.
    const own = this.next;
    const apart = (place: number) =>
      place < first || known.has(place) ? place : place - first + own;
    this.next = own + (own - first);
    const goals = shared.map((goal) => move(goal, apart));
    const { inside, waiting, ready } = divide(goals.slice(0, at), known);
    mustBeClear(ready, [...waiting, ...goals.slice(at)], inside);
    // What is left has its own places after those that are now settled.
    const bound = this.next;
    const rename = (place: number) =>
      place < own || inside.has(place) ? place : place - own + bound;
    this.next = bound + (bound - own);
    const rest = [...waiting, ...goals.slice(at)].map((goal) => move(goal, rename));
    const branches = then(rest, inside, bound, (place) => rename(apart(place)));
    return { kind: "if", own, condition: this.sequence(ready, known), ...branches };
  }

  /** What a helper needs from here, and how places here are numbered there. */
  private scopeOf(goals: readonly Goal[], own: number, known: Known, outputs: readonly number[]) {
    const goal = all(goals);
    const mentioned = [...placesIn(goal)];
    if (mentioned.some((place) => place < own && !known.has(place) && !outputs.includes(place)))
      throw new Unsupported("a loop that finds the value of an outer name");
    const captured = mentioned.filter((place) => known.has(place));
    // What a recursion gets smaller by is said of the function's parameters.
    if ([...callsIn(goal)].some((name) => this.shared.recursive.has(name)))
      for (const place of this.parameters)
        if (place !== undefined && known.has(place) && !captured.includes(place))
          captured.push(place);
    /** Put the inputs after `before` places, and locals at `firstLocal`. */
    const rename = (firstLocal: number, before = 0) => {
      const lowest = Math.min(own, ...mentioned.filter((place) => !known.has(place)));
      const highest = Math.max(this.next, ...mentioned);
      const to = (place: number) => {
        const at = captured.indexOf(place);
        return at >= 0 ? at + before : place - lowest + firstLocal;
      };
      const name = `${this.owner}.${this.shared.helpers.length + 1}`;
      const parameters = this.parameters.map((place) =>
        place !== undefined && captured.includes(place) ? to(place) : undefined,
      );
      const inner = new Lowering(name, highest - lowest + firstLocal + 1, parameters, this.shared);
      return { inner, to };
    };
    return { captured, inputs: captured.length, rename };
  }
  private add(
    name: string,
    helper: Omit<Helper, "name" | "caller" | "parameters">,
    captured: readonly number[],
  ): string {
    const before = helper.inputs - captured.length;
    const parameters = this.parameters.map((place) => {
      const at = place === undefined ? -1 : captured.indexOf(place);
      return at < 0 ? undefined : at + before;
    });
    const { origin } = this.shared;
    const body = origin === undefined ? helper.body : marked(helper.body, origin);
    this.shared.helpers.push({ ...helper, body, name, caller: this.owner, parameters });
    return name;
  }

  /** A relation that tries the index, and calls itself with the next one. */
  private loop(
    result: "tuple" | "first",
    { tuple }: Item,
    used: readonly Goal[],
    own: number,
    known: Known,
    target: number,
    make: (
      inner: Lowering,
      to: (place: number) => number,
      places: {
        readonly index: number;
        readonly result: number;
        readonly own: number;
        readonly known: Known;
        again(result: number): Goal;
      },
    ) => { found: Goal; past: Goal },
    outputs: readonly number[] = [target],
  ): Goal {
    const { captured, rename } = this.scopeOf(used, own, known, outputs);
    const inputs = captured.length + 1;
    // Local places keep their order, after the item, the step and the next index.
    const [item, one, next, inside] = [inputs + 1, inputs + 2, inputs + 3, inputs + 4];
    const { inner, to } = rename(inside, 1);
    const name = inner.owner;
    const again = (rest: number): Goal =>
      all([
        { kind: "literal", place: one, value: 1n },
        { kind: "arithmetic", operator: "+", left: 0, right: one, result: next },
        { kind: "call", callee: name, args: [next, ...captured.map((_, at) => at + 1), rest] },
      ]);
    const places = { index: 0, result: inputs, own: inside, known: upTo(inputs), again };
    // Helpers inside this one get their names after it.
    const { found, past } = make(inner, to, places);
    const at = captured.indexOf(tuple) + 1;
    const helper = {
      inputs,
      captured,
      tuple: at,
      result,
      parts: result === "tuple" || outputs.length === 1 ? null : outputs.length,
      body: {
        kind: "if",
        own: item,
        condition: { kind: "item", tuple: at, index: 0, result: item },
        thenGoal: found,
        elseGoal: past,
      },
    } as const;
    this.add(name, helper, captured);
    const from = this.fresh();
    return all([
      { kind: "literal", place: from, value: 0n },
      { kind: "call", callee: name, args: [from, ...captured, target] },
    ]);
  }

  /** `items(k, xs, r)`: r is (i, x) for every item x of xs from index k on. */
  private items(): string {
    const name = `${this.owner}.${this.shared.helpers.length + 1}`;
    const found: Goal = {
      kind: "or",
      left: { kind: "pack", place: 2, items: [0, 3] },
      right: all([
        { kind: "literal", place: 4, value: 1n },
        { kind: "arithmetic", operator: "+", left: 0, right: 4, result: 5 },
        { kind: "call", callee: name, args: [5, 1, 2] },
      ]),
    };
    const helper = {
      inputs: 2,
      captured: [],
      tuple: 1,
      result: "items",
      parts: 2,
      body: {
        kind: "if",
        own: 3,
        condition: { kind: "item", tuple: 1, index: 0, result: 3 },
        thenGoal: found,
        elseGoal: { kind: "no" },
      },
    } as const;
    return this.add(name, helper, []);
  }
}
/** Whether a goal does nothing, such as the check of one answer in `line(xs: list[int]) := xs`. */
function isNothing(goal: Goal): boolean {
  if (goal.kind === "called") return true;
  return goal.kind === "once" && steps(goal.goal).every(isNothing);
}
/**
 * The search of a loop that goes through a whole tuple and only gives back its
 * items, so that the loop gives back the tuple. An inner loop may do the same
 * with the item. The places from `own` on belong to the loop.
 */
function searchGivenBack(
  goals: readonly Goal[],
  body: Goal,
  result: number,
  own: number,
  tests: Tests,
): Item | null {
  const isPlain = (goal: Goal) => goal.kind === "same" || isNothing(goal);
  const [search, ...others] = goals.filter((goal) => !isPlain(goal));
  if (search?.kind !== "item" || others.length > 0) return null;
  const tested = [...goals.filter((goal) => goal !== search), ...steps(body)];
  const isLocal = search.index >= own && search.result >= own && search.index !== search.result;
  if (!isLocal || placesIn(all(tested)).has(search.index)) return null;
  // `x = k` in the condition leaves items out. Only new names are allowed there.
  if (!onlyNames(goals, (place) => place < own || place === search.result)) return null;
  const inner = tested.flatMap((goal): readonly Goal[] => {
    if (goal.kind === "call" && goal.take === undefined) {
      const at = tests.get(goal.callee);
      const answer = goal.args.at(-1);
      if (at === undefined || answer === undefined) return [];
      if (at === "all") return [{ kind: "pack", place: answer, items: goal.args.slice(0, -1) }];
      const given = goal.args[at];
      return given === undefined ? [] : [same(answer, given)];
    }
    if (goal.kind !== "for") return [];
    const found = searchGivenBack(steps(goal.condition), goal.goal, goal.item, goal.own, tests);
    return found === null ? [] : [same(goal.whole, found.tuple)];
  });
  return equalPlaces(search.result, [...tested, ...inner]).has(result) ? search : null;
}
/** Whether no two places with a value of their own are compared, also not through others. */
function onlyNames(goals: readonly Goal[], hasValue: (place: number) => boolean): boolean {
  const places = [...placesIn(all(goals.filter(({ kind }) => kind === "same")))];
  const equations = goals.filter(({ kind }) => kind === "same");
  return places
    .filter(hasValue)
    .every((place) => [...equalPlaces(place, equations)].filter(hasValue).length === 1);
}
/** Tuples in tuples are compared this deep. */
const mostNested = 3;
/** What was found before: a body with many loops is asked about the same places again and again. */
const equalBefore = new WeakMap<readonly Goal[], Map<number, ReadonlySet<number>>>();
/** The places that these goals say are the same as this one. */
export function equalPlaces(place: number, goals: readonly Goal[]): ReadonlySet<number> {
  const answers = equalBefore.get(goals) ?? new Map<number, ReadonlySet<number>>();
  equalBefore.set(goals, answers);
  const before = answers.get(place);
  if (before !== undefined) return before;
  const found = equalToAll([place], goals, mostNested);
  answers.set(place, found);
  return found;
}
/** The same for places that are known to be equal to each other. */
function equalToAll(
  places: Iterable<number>,
  goals: readonly Goal[],
  nested: number,
): ReadonlySet<number> {
  const found = new Set(places);
  const within = (goal: Goal, before: readonly Goal[] = []): ReadonlySet<number> =>
    equalToAll(found, [...before, ...steps(goal)], nested);
  const packs = goals.flatMap((goal) => (goal.kind === "pack" ? goal : []));
  /** Whether two tuples have the same items: then they are the same. */
  const isAlike = (one: readonly number[], other: readonly number[]): boolean =>
    nested > 0 &&
    one.length === other.length &&
    one.every((item, at) => {
      const paired = other[at];
      return paired !== undefined && equalToAll([item], goals, nested - 1).has(paired);
    });
  for (let size = 0; size < found.size;) {
    size = found.size;
    for (const goal of goals)
      if (goal.kind === "same") {
        if (found.has(goal.left) || found.has(goal.right)) found.add(goal.left).add(goal.right);
      } else if (goal.kind === "call" && typeof goal.take === "object") {
        // A test of every item of a tuple gives back that tuple.
        const [tested, result] = [goal.args[goal.take.each], goal.args.at(-1)];
        if (tested === undefined || result === undefined) continue;
        if (found.has(tested) || found.has(result)) found.add(tested).add(result);
      } else if (goal.kind === "once") {
        // What a range says of a result, as in `f(a: int): tuple`, holds after it.
        for (const each of within(goal.goal)) found.add(each);
      } else if (goal.kind === "if" || goal.kind === "or") {
        // What both branches say holds after them. One that fails says nothing.
        const [one, other] =
          goal.kind === "if" ? [goal.thenGoal, goal.elseGoal] : [goal.left, goal.right];
        const first = within(one, goal.kind === "if" ? steps(goal.condition) : []);
        const second = within(other);
        const both = fails(one) ? second : fails(other) ? first : common(first, second);
        for (const each of both) found.add(each);
      } else if (goal.kind === "pack" && !found.has(goal.place)) {
        const same = packs.some((of) => found.has(of.place) && isAlike(of.items, goal.items));
        if (same) found.add(goal.place);
      }
  }
  return found;
}
const common = (one: ReadonlySet<number>, other: ReadonlySet<number>): ReadonlySet<number> =>
  new Set([...one].filter((place) => other.has(place)));
/** How many of the first ones satisfy a test. */
const count = <T>(all: readonly T[], test: (each: T) => boolean): number => {
  const end = all.findIndex((each) => !test(each));
  return end < 0 ? all.length : end;
};
const upTo = (count: number): Known => new Set(Array.from({ length: count }, (_, at) => at));
/** One place that holds several values, or the only one itself. */
export const joined = (place: number, items: readonly number[]): Goal => {
  const [only] = items;
  return items.length === 1 && only !== undefined
    ? same(place, only)
    : { kind: "pack", place, items };
};
const replace = (goals: readonly Goal[], at: number, by: readonly Goal[]) => [
  ...goals.slice(0, at),
  ...by,
  ...goals.slice(at + 1),
];
const renameUse = (use: Use, to: (place: number) => number): Use =>
  use.kind === "all"
    ? { kind: "all", item: to(use.item) }
    : { kind: "for", item: to(use.item), body: move(use.body, to) };

/**
 * The body without searches, and the helpers it calls, each after those that
 * it calls. `several` names the relations with any number of answers, and
 * `recursive` the functions that are defined together with this one.
 */
export function lower(
  name: string,
  body: Goal,
  inputs: number,
  several: ReadonlySet<string>,
  tests: Tests,
  orders: Orders,
  recursive: ReadonlySet<string>,
  backwards: Backwards,
  ahead = false,
): { readonly body: Goal; readonly helpers: readonly Helper[] } {
  const helpers: Helper[] = [];
  const next = Math.max(inputs, ...placesIn(body)) + 1;
  const known = upTo(inputs);
  const lowering = new Lowering(name, next, [...known], {
    helpers,
    origin: undefined,
    several,
    tests,
    orders,
    recursive,
    backwards,
    ahead,
  });
  const lowered = lowering.sequence(steps(body), known);
  // Places of the function itself stay, as its names are known by them.
  const numbered = withoutGaps(name, lowered, next, helpers);
  return helpers.reduce(
    (made, helper, at) => {
      const own = withoutGaps(helper.name, helper.body, helper.inputs + 1, made.helpers);
      const helpers = own.helpers.map((each, other) =>
        other === at ? { ...each, body: own.body } : each,
      );
      return { body: made.body, helpers };
    },
    { body: numbered.body, helpers: numbered.helpers },
  );
}
/**
 * The places from `first` on, numbered one after the other in the same order, here and where helpers say
 * what they are given. Each search within another doubles the numbers, and the checker keeps a list as
 * long as the highest. The order has to stay, as a construct has all places from `own` on for itself.
 */
function withoutGaps(
  name: string,
  body: Goal,
  first: number,
  helpers: readonly Helper[],
): { readonly body: Goal; readonly helpers: readonly Helper[] } {
  const used = new Set<number>();
  move(body, (place) => {
    used.add(place);
    return place;
  });
  for (const { caller, captured } of helpers)
    if (caller === name) for (const place of captured) used.add(place);
  const ordered = [...used].filter((place) => place >= first).sort((a, b) => a - b);
  const numbers = new Map(ordered.map((place, at) => [place, first + at]));
  const to = (place: number): number => numbers.get(place) ?? place;
  return {
    body: move(body, to),
    helpers: helpers.map((helper) =>
      helper.caller === name ? { ...helper, captured: helper.captured.map(to) } : helper,
    ),
  };
}
