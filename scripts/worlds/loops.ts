// Turn searches through a tuple into recursion on the index.
//
// In funl `xs[i]` with an unknown i gives every item of xs in turn. The core
// language waits for the index instead. So `for (x: xs) { e }` becomes a call
// to a helper relation: `loop(k)` is the item for xs[k] joined to `loop(k+1)`,
// and `()` past the end. A helper is a relation like any other, and is proved
// like any other.
import type { Goal } from "./core.ts";
import { Unsupported } from "./unsupported.ts";

export interface Helper {
  readonly kind: "loop";
  readonly name: string;
  /** What calls it: a function, or another helper. */
  readonly caller: string;
  /** How many places are inputs: the index, then the captured places. */
  readonly inputs: number;
  readonly outputs: number;
  /** The caller's place for each input after the index. */
  readonly captured: readonly number[];
  /** The input that is the tuple it goes through. */
  readonly tuple: number;
  /** A tuple of what it finds, the first find, or each item with its index. */
  readonly result: "tuple" | "first" | "items";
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
const steps = (goal: Goal): readonly Goal[] =>
  goal.kind === "and" ? goal.goals.flatMap(steps) : goal.kind === "yes" ? [] : [goal];
const same = (left: number, right: number): Goal => ({ kind: "same", left, right });

/** The same goal on other places. */
function move(goal: Goal, to: (place: number) => number): Goal {
  const inner = (each: Goal) => move(each, to);
  switch (goal.kind) {
    case "yes":
    case "no":
      return goal;
    case "same":
    case "at most":
    case "below":
      return { ...goal, left: to(goal.left), right: to(goal.right) };
    case "literal":
    case "number":
      return { ...goal, place: to(goal.place) };
    case "pack":
      return { ...goal, place: to(goal.place), items: goal.items.map(to) };
    case "arithmetic":
      return { ...goal, left: to(goal.left), right: to(goal.right), result: to(goal.result) };
    case "item":
      return { ...goal, tuple: to(goal.tuple), index: to(goal.index), result: to(goal.result) };
    case "or":
      return { ...goal, left: inner(goal.left), right: inner(goal.right) };
    case "and":
      return { ...goal, goals: goal.goals.map(inner) };
    case "call":
      return { ...goal, args: goal.args.map(to) };
    case "if":
      return {
        kind: "if",
        own: to(goal.own),
        condition: inner(goal.condition),
        thenGoal: inner(goal.thenGoal),
        elseGoal: inner(goal.elseGoal),
      };
    case "once":
      return { ...goal, own: to(goal.own), goal: inner(goal.goal) };
    case "all":
      return {
        kind: "all",
        own: to(goal.own),
        goal: inner(goal.goal),
        item: to(goal.item),
        whole: to(goal.whole),
      };
    case "for":
      return {
        kind: "for",
        own: to(goal.own),
        condition: inner(goal.condition),
        goal: inner(goal.goal),
        item: to(goal.item),
        whole: to(goal.whole),
      };
  }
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
function callsIn(goal: Goal): ReadonlySet<string> {
  const names = new Set<string>();
  const visit = (each: Goal): void => {
    if (each.kind === "call") names.add(each.callee);
    else if (each.kind === "and") each.goals.forEach(visit);
    else if (each.kind === "or") [each.left, each.right].forEach(visit);
    else if (each.kind === "if") [each.condition, each.thenGoal, each.elseGoal].forEach(visit);
    else if (each.kind === "once" || each.kind === "all") visit(each.goal);
    else if (each.kind === "for") [each.condition, each.goal].forEach(visit);
  };
  visit(goal);
  return names;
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
        return learn(goal.place);
      case "pack":
        return (has(goal.place) || goal.items.every(has)) && learn(goal.place, ...goal.items);
      case "arithmetic":
        return has(goal.left) && has(goal.right) && learn(goal.result);
      case "at most":
      case "below":
        return has(goal.left) && has(goal.right);
      case "number":
        return has(goal.place);
      case "item":
        return has(goal.tuple) && has(goal.index) && learn(goal.result);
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
        const inside = flow(steps(goal.condition), known).known;
        const yes = flow(steps(goal.thenGoal), inside).known;
        const no = flow(steps(goal.elseGoal), known).known;
        if (fails(goal.elseGoal)) return learn(...yes);
        if (fails(goal.thenGoal)) return learn(...no);
        return learn(...[...yes].filter((place) => no.has(place)));
      }
      case "once":
        return learn(...flow(steps(goal.goal), known).known);
      case "all":
      case "for":
        return learn(goal.whole);
      case "and":
        return goal.goals.every(runs);
      case "yes":
      case "no":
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
const fails = (goal: Goal): boolean => steps(goal).some(({ kind }) => kind === "no");

type Plan =
  | { readonly kind: "plain" }
  | { readonly kind: "search"; readonly at: number; readonly item: Item }
  | { readonly kind: "split"; readonly at: number; readonly either: Either };
/** Where the first search through a tuple is, or a choice that leads to one. */
function planFor(goals: readonly Goal[], known: Known): Plan {
  const { waiting } = flow(goals, known);
  for (const [at, goal] of goals.entries()) {
    if (goal.kind === "item" && waiting.includes(goal)) {
      const before = flow(goals.slice(0, at), known).known;
      if (before.has(goal.tuple)) return { kind: "search", at, item: goal };
    }
    if (goal.kind === "or") {
      const branches = [goal.left, goal.right].map((branch) =>
        planFor([...goals.slice(0, at), ...steps(branch), ...goals.slice(at + 1)], known),
      );
      if (branches.some(({ kind }) => kind !== "plain")) return { kind: "split", at, either: goal };
    }
  }
  return { kind: "plain" };
}

/** What collects or uses the answers of a condition. */
type Use =
  | { readonly kind: "all"; readonly item: number }
  | { readonly kind: "for"; readonly item: number; readonly body: Goal };

/** Rewrites the goals of one relation. */
class Lowering {
  private next: number;
  private readonly owner: string;
  private readonly helpers: Helper[];
  /** Relations that may give several answers. */
  private readonly several: ReadonlySet<string>;
  private readonly recursive: string;
  constructor(
    owner: string,
    next: number,
    shared: { helpers: Helper[]; several: ReadonlySet<string>; recursive: string },
  ) {
    this.owner = owner;
    this.next = next;
    this.shared = shared;
    this.helpers = shared.helpers;
    this.several = shared.several;
    this.recursive = shared.recursive;
  }
  private readonly shared: {
    helpers: Helper[];
    several: ReadonlySet<string>;
    recursive: string;
  };

  private fresh(): number {
    return this.next++;
  }

  /** Goals outside any construct that counts answers. */
  sequence(goals: readonly Goal[], known: Known): Goal {
    const { waiting } = flow(goals, known);
    let before = known;
    const done: Goal[] = [];
    goals.forEach((goal, at) => {
      done.push(this.single(goal, before, waiting.includes(goal)));
      before = flow(goals.slice(0, at + 1), known).known;
    });
    return all(done);
  }
  private single(goal: Goal, known: Known, waits: boolean): Goal {
    switch (goal.kind) {
      case "item": {
        if (!waits || !known.has(goal.tuple)) return goal;
        const [from, index, item] = [this.fresh(), this.fresh(), this.fresh()];
        return all([
          { kind: "literal", place: from, value: 0n },
          { kind: "call", callee: this.items(), args: [from, goal.tuple, index, item] },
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
        const inside = flow(steps(goal.condition), known).known;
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
    goals: readonly Goal[],
    use: Use,
    whole: number,
    own: number,
    known: Known,
  ): Goal {
    const plan = planFor(goals, known);
    switch (plan.kind) {
      case "plain": {
        const goal = this.sequence(goals, known);
        if (use.kind === "all") return { kind: "all", own, goal, item: use.item, whole };
        const body = this.sequence(steps(use.body), flow(goals, known).known);
        return { kind: "for", own, condition: goal, goal: body, item: use.item, whole };
      }
      case "split": {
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
        if (!known.has(plan.item.tuple))
          return this.hoist(goals, plan.at, own, known, (rest, inside, bound, rename) => ({
            thenGoal: this.collect(rest, renameUse(use, rename), whole, bound, inside),
            elseGoal: { kind: "pack", place: whole, items: [] },
          }));
        const used = use.kind === "all" ? goals : [...goals, use.body];
        const { index } = plan.item;
        return this.helper("tuple", plan.item, used, own, known, [whole], (inner, to, places) => {
          const [part, rest, result] = [inner.fresh(), inner.fresh(), places.outputs[0] ?? 0];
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
              places.again([rest]),
              { kind: "arithmetic", operator: "+", left: part, right: rest, result },
            ]),
            past: { kind: "pack", place: result, items: [] },
          };
        });
      }
    }
  }

  /** The goals of a condition, of which only the first answer matters. */
  private condition(goals: readonly Goal[], known: Known, own: number, reader: Goal): Goal {
    const plan = planFor(goals, known);
    switch (plan.kind) {
      case "plain":
        return this.sequence(goals, known);
      case "split": {
        const branch = (goal: Goal) =>
          this.condition(replace(goals, plan.at, steps(goal)), known, own, reader);
        return { kind: "or", left: branch(plan.either.left), right: branch(plan.either.right) };
      }
      case "search": {
        const read = placesIn(reader);
        if (!known.has(plan.item.tuple)) {
          this.oneAnswer(goals.slice(0, plan.at));
          const { known: inside, waiting } = flow(goals.slice(0, plan.at), known);
          const before = goals.slice(0, plan.at).filter((goal) => !waiting.includes(goal));
          return all([
            this.sequence(before, known),
            this.condition([...waiting, ...goals.slice(plan.at)], inside, own, reader),
          ]);
        }
        const outputs = [...placesIn(all(goals))].filter(
          (place) => read.has(place) && !known.has(place),
        );
        const { index } = plan.item;
        return this.helper("first", plan.item, goals, own, known, outputs, (inner, to, places) => {
          const moved = goals.map((goal) => move(goal, to));
          const results = outputs.map((place, at) => same(places.outputs[at] ?? 0, to(place)));
          const condition = [same(to(index), places.index), ...moved];
          return {
            found: {
              kind: "if",
              own: places.own,
              condition: inner.condition(condition, places.known, places.own, all(results)),
              thenGoal: all(results),
              elseGoal: places.again(places.outputs),
            },
            past: { kind: "no" },
          };
        });
      }
    }
  }

  /** Run what a search needs first. It has at most one answer. */
  private hoist(
    goals: readonly Goal[],
    at: number,
    own: number,
    known: Known,
    then: (
      rest: readonly Goal[],
      inside: Known,
      bound: number,
      rename: (place: number) => number,
    ) => { thenGoal: Goal; elseGoal: Goal },
  ): Goal {
    this.oneAnswer(goals.slice(0, at));
    const { known: inside, waiting } = flow(goals.slice(0, at), known);
    const before = goals.slice(0, at).filter((goal) => !waiting.includes(goal));
    // What is left has its own places after those that are now settled.
    const bound = this.next;
    const rename = (place: number) =>
      place < own || inside.has(place) ? place : place - own + bound;
    this.next = bound + (bound - own);
    const rest = [...waiting, ...goals.slice(at)].map((goal) => move(goal, rename));
    const branches = then(rest, inside, bound, rename);
    return { kind: "if", own, condition: this.sequence(before, known), ...branches };
  }
  private oneAnswer(goals: readonly Goal[]): void {
    const callees = [...callsIn(all(goals))];
    if (callees.some((name) => this.several.has(name)))
      throw new Unsupported("a search after a call with several answers");
  }

  /** A relation that tries the index, and calls itself with the next one. */
  private helper(
    result: "tuple" | "first",
    { tuple }: Item,
    used: readonly Goal[],
    own: number,
    known: Known,
    outputs: readonly number[],
    make: (
      inner: Lowering,
      to: (place: number) => number,
      places: {
        readonly index: number;
        readonly outputs: readonly number[];
        readonly own: number;
        readonly known: Known;
        again(results: readonly number[]): Goal;
      },
    ) => { found: Goal; past: Goal },
  ): Goal {
    const goal = all(used);
    if (callsIn(goal).has(this.recursive))
      throw new Unsupported("a loop whose body calls the function itself");
    const mentioned = [...placesIn(goal)];
    const captured = mentioned.filter((place) => known.has(place));
    if (mentioned.some((place) => place < own && !known.has(place) && !outputs.includes(place)))
      throw new Unsupported("a loop that finds the value of an outer name");
    const inputs = captured.length + 1;
    const results = outputs.map((_, at) => inputs + at);
    const firstLocal = inputs + outputs.length;
    // Local places keep their order, after the item, the step and the next index.
    const [item, one, next, inside] = [firstLocal, firstLocal + 1, firstLocal + 2, firstLocal + 3];
    const lowest = Math.min(own, ...mentioned.filter((place) => !known.has(place)));
    const to = (place: number) => {
      const at = captured.indexOf(place);
      return at >= 0 ? at + 1 : place - lowest + inside;
    };
    const highest = Math.max(this.next, ...mentioned);
    const name = `${this.owner}.${result}${this.helpers.length + 1}`;
    const inner = new Lowering(name, highest - lowest + inside + 1, this.shared);
    const again = (rest: readonly number[]): Goal =>
      all([
        { kind: "literal", place: one, value: 1n },
        { kind: "arithmetic", operator: "+", left: 0, right: one, result: next },
        { kind: "call", callee: name, args: [next, ...captured.map((_, at) => at + 1), ...rest] },
      ]);
    const inputPlaces = new Set(Array.from({ length: inputs }, (_, at) => at));
    const { found, past } = make(inner, to, {
      index: 0,
      outputs: results,
      own: inside,
      known: inputPlaces,
      again,
    });
    const at = captured.indexOf(tuple) + 1;
    this.helpers.push({
      kind: "loop",
      name,
      caller: this.owner,
      inputs,
      outputs: outputs.length,
      captured,
      tuple: at,
      result,
      body: {
        kind: "if",
        own: item,
        condition: { kind: "item", tuple: at, index: 0, result: item },
        thenGoal: found,
        elseGoal: past,
      },
    });
    const from = this.fresh();
    return all([
      { kind: "literal", place: from, value: 0n },
      { kind: "call", callee: name, args: [from, ...captured, ...outputs] },
    ]);
  }

  /** `items(k, xs, i, x)`: every item x of xs from index k on, with its index i. */
  private items(): string {
    const name = `${this.owner}.items${this.helpers.length + 1}`;
    const found: Goal = {
      kind: "or",
      left: all([same(2, 0), same(3, 4)]),
      right: all([
        { kind: "literal", place: 5, value: 1n },
        { kind: "arithmetic", operator: "+", left: 0, right: 5, result: 6 },
        { kind: "call", callee: name, args: [6, 1, 2, 3] },
      ]),
    };
    this.helpers.push({
      kind: "loop",
      name,
      caller: this.owner,
      inputs: 2,
      outputs: 2,
      captured: [],
      tuple: 1,
      result: "items",
      body: {
        kind: "if",
        own: 4,
        condition: { kind: "item", tuple: 1, index: 0, result: 4 },
        thenGoal: found,
        elseGoal: { kind: "no" },
      },
    });
    return name;
  }
}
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
 * it calls itself. `several` names the relations with any number of answers.
 */
export function lower(
  name: string,
  body: Goal,
  inputs: number,
  several: ReadonlySet<string>,
): { readonly body: Goal; readonly helpers: readonly Helper[] } {
  const helpers: Helper[] = [];
  const next = Math.max(inputs, ...placesIn(body)) + 1;
  const lowering = new Lowering(name, next, { helpers, several, recursive: name });
  const known = new Set(Array.from({ length: inputs }, (_, place) => place));
  return { body: lowering.sequence(steps(body), known), helpers };
}
