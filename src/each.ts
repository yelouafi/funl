/*
 * A for over a tuple of unknown length, inside a verification, checked once
 * per item kind (docs/verify.md, "A for over a tuple of unknown length").
 *
 * `for (c: x) { e }` runs e once per item of x, in this branch, and fails if
 * any round fails. Where x is a skolem tuple of unknown length, there is no
 * item to start a round with. So the for runs e once on an item of each
 * kind x's items may be (int, char, tuple, function, reference), each round
 * in a branch of its own of an `each` search, the item a fresh skolem of
 * exactly that kind. A round may read the world, but may ask nothing of its
 * item beyond its kind (such a question abandons the world: requestOfWorld
 * in src/machine.ts), bind nothing outside the for and use no heap. It may
 * choose: its alternatives are the round's branches, and the search waits
 * and holds later choices back as a choice does (stepBranch). Then the
 * round of a kind says what the body does on every item of that kind
 * (classOf), and the for ends as its most severe item (eachInto): the world
 * is asked whether every item is of a kind whose round succeeded, as
 * `string` asks whether every item is a character.
 *
 * This goes beyond Essential Verse, whose rewriter takes a for over a skolem
 * tuple as one optimistic round (VSkolApply on x[i]); recorded in
 * docs/departures.md.
 */
import { expressionMayChoose, mayChoose } from "./evaluator.ts";
import { freeVariables, unreachable } from "./ast.ts";
import type { Expression } from "./ast.ts";
import type { Branch, Round, SearchState, Task } from "./machine.state.ts";
import type {
  Environment,
  Operation,
  SearchInput,
  SearchRequest,
  SkolemId,
  Transition,
  Value,
} from "./runtime.ts";
import { dereference, formatValue, resolveValue } from "./store.ts";
import type { Store } from "./store.ts";
import { everyInCells } from "./tuples.ts";
import { cellIntervals, cellText, wholeLine } from "./cells.ts";
import type { Cell, Condition, Interval, Intervals } from "./cells.ts";
import { difference } from "./solver.ts";
import type { Comparison, Term } from "./solver.ts";
import { waitingWork } from "./verify.worlds.ts";
import type { Waiting } from "./verify.worlds.ts";
import { everyKind, kindText, kindsOf, partName, skolemText } from "./world.state.ts";
import type { Kind, Question, World } from "./world.state.ts";
import { forgetItem } from "./world.cells.ts";
import {
  boundedTuple,
  kindItem,
  sameLengthTuple,
  sameValueTuple,
  skolemFor,
  tupleModel,
} from "./world.tuples.ts";
import { ask } from "./world.ts";

type EachRequest = Extract<SearchRequest, { readonly kind: "each" }>;

/**
 * The names in `for (c: x)` as the parser writes its condition, `exists c
 * { exists c' { c = x[c'] } }` (x[c'] a type check, so it fails rather
 * than call); null for any other condition, such as one with a filter.
 */
function itemOf(condition: Expression): { readonly item: string; readonly tuple: string } | null {
  if (condition.kind !== "exists" || condition.body.kind !== "exists") return null;
  const item = condition.name;
  const index = condition.body.name;
  const equation = condition.body.body;
  if (equation.kind !== "equal" || equation.operand === true) return null;
  const { left, right } = equation;
  if (left.kind !== "variable" || left.name !== item) return null;
  if (right.kind !== "apply" || right.typeCheck !== true) return null;
  const { callee, argument } = right;
  if (argument.kind !== "variable" || argument.name !== index) return null;
  if (callee.kind !== "variable" || callee.name === item || callee.name === index) return null;
  return { item, tuple: callee.name };
}

/**
 * A for's condition as one generator and what follows it: `exists c {
 * exists c' { c = x[c']; rest } }`, rest the filter (null where there is
 * none). Null for any other condition, or one whose rest reads the index.
 */
function generatorOf(
  condition: Expression,
): { readonly item: string; readonly tuple: string; readonly rest: Expression | null } | null {
  const whole = itemOf(condition);
  if (whole !== null) return { ...whole, rest: null };
  if (condition.kind !== "exists" || condition.body.kind !== "exists") return null;
  // The statements in order, however the sequence nests them: the
  // generator first (the parser nests `all{ c: x; filter; e }` leftwards).
  const statements: Expression[] = [];
  const flatten = (expression: Expression): void => {
    if (expression.kind !== "sequence") {
      statements.push(expression);
      return;
    }
    flatten(expression.first);
    flatten(expression.second);
  };
  flatten(condition.body.body);
  const [generator, ...after] = statements;
  if (generator === undefined || after.length === 0) return null;
  const names = itemOf({
    kind: "exists",
    name: condition.name,
    body: { kind: "exists", name: condition.body.name, body: generator },
  });
  const rest = after.reduceRight((second, first) => ({ kind: "sequence", first, second }));
  if (names === null || freeVariables(rest).has(condition.body.name)) return null;
  return { ...names, rest };
}

/**
 * How many skolems of the sorts an ascription or a call to an unknown type
 * adds. A call taken by declaration is followed (its result, and whether
 * it returns, are cases of its round).
 */
function escapes(world: World): number {
  return world.ascribed.size + world.typeResults.size;
}

/**
 * Where `for (c: x) { e }` starts inside a verification, on x a skolem
 * tuple of unknown length: the each search that
 * checks it per item kind, after a split on whether x is a tuple where the
 * world does not say. Null where the for runs as it does elsewhere.
 */
export function eachOver(
  store: Store,
  operation: Operation,
  collect: Extract<Transition, { readonly kind: "collect" }>,
): Transition | null {
  if (operation.kind !== "evaluate") return null;
  const { expression, environment, destination } = operation;
  if (expression.kind !== "for" || collect.search.kind !== "for") return null;
  // A matched for (MFor) brings its input, resolved where the for starts.
  const input = collect.search.input;
  const names = generatorOf(expression.condition);
  if (names === null) return null;
  // With a filter, a round runs the filter and the body as a for of its
  // own, which gives the round's segment of the result.
  const round: Expression =
    names.rest === null
      ? expression.body
      : { kind: "for", condition: names.rest, body: expression.body };
  return eachSearch(store, names, {
    body: round,
    filtered: names.rest !== null,
    chooses: expressionMayChoose(expression.body),
    input,
    environment,
    destination,
  });
}

/**
 * The each search over the tuple a name holds, a skolem tuple of unknown
 * length, running this body per round; after a split on whether it is a
 * tuple where the world does not say. Null where it is not one.
 */
function eachSearch(
  store: Store,
  names: { readonly item: string; readonly tuple: string },
  run: {
    readonly body: Expression;
    readonly filtered: boolean;
    readonly chooses: boolean;
    readonly input: SearchInput | undefined;
    readonly environment: Environment;
    readonly destination: Value;
  },
): Transition | null {
  const holder = store.world;
  if (holder === null) return null;
  const variable = run.environment.get(names.tuple);
  if (variable === undefined) return null;
  const tuple = dereference(store, { kind: "variable", id: variable });
  if (tuple.kind !== "skolem" || tuple.offset !== 0n) return null;
  const isTuple = ask(holder.current, { kind: "is", skolem: tuple.id, is: "tuple" });
  if (isTuple === "unknown") {
    return { kind: "assume", question: { kind: "is", skolem: tuple.id, is: "tuple" } };
  }
  if (isTuple === "false") return null;
  const model = tupleModel(holder.current, tuple.id);
  if (model.kind !== "unknown") return null;
  const base = holder.current.next;
  let world = holder.current;
  const rounds: { kind: Kind; item: number }[] = [];
  for (const kind of everyKind) {
    if (!model.every.has(kind)) continue;
    const [made, item] = kindItem(world, partName(names.item) ?? "item", kind);
    world = made;
    rounds.push({ kind, item });
  }
  holder.current = world;
  return {
    kind: "collect",
    search: {
      kind: "each",
      body: run.body,
      item: names.item,
      ...(run.input === undefined ? {} : { input: run.input }),
      tuple: tuple.id,
      shown: formatValue(store, tuple),
      rounds,
      base,
      before: escapes(world),
      chooses: run.chooses,
      filtered: run.filtered,
    },
    environment: run.environment,
    destination: run.destination,
  };
}

/**
 * The names in `all{ c = x[c']; n }`, under `exists c { exists c' { … } }`:
 * how the parser writes a for in a function's tail whose body is a name
 * (MAll, `forMatch` in src/parser.ts), and how `all{ c: x; n }` is written.
 */
function allItemsOf(
  body: Expression,
): { readonly item: string; readonly tuple: string; readonly tail: string } | null {
  if (body.kind !== "exists" || body.body.kind !== "exists") return null;
  const sequence = body.body.body;
  if (sequence.kind !== "sequence" || sequence.second.kind !== "variable") return null;
  const names = itemOf({
    kind: "exists",
    name: body.name,
    body: { kind: "exists", name: body.body.name, body: sequence.first },
  });
  if (names === null || sequence.second.name === body.body.name) return null;
  return { ...names, tail: sequence.second.name };
}

/**
 * Where `all{ c = x[c']; n }` starts inside a verification, on x a skolem
 * tuple (MAll: a tail `for (c: x) { n }`, or `all{ c: x; n }`): its result
 * at once, with no search. With n the item, it is x itself, its items in
 * order. With n a value known before the all that holds no unknown, it is a
 * tuple as long as x every item of which is that value (sameValueTuple).
 * The world first splits on whether x is a tuple; not one, or anything
 * else, the all runs as it does elsewhere (null).
 */
export function allOver(store: Store, operation: Operation): Transition | null {
  const holder = store.world;
  if (holder === null || operation.kind !== "evaluate") return null;
  const { expression, environment, destination } = operation;
  if (expression.kind !== "all") return null;
  const names = allItemsOf(expression.body);
  if (names === null) {
    // `all{ c: x; filter; e }`: a round per item runs `all{ filter; e }`,
    // which gives the item's segment of the result, as a filtering for's
    // rounds do.
    const filtered = generatorOf(expression.body);
    if (filtered === null || filtered.rest === null) return null;
    return eachSearch(store, filtered, {
      body: { kind: "all", body: filtered.rest },
      filtered: true,
      chooses: false,
      input: undefined,
      environment,
      destination,
    });
  }
  const variable = environment.get(names.tuple);
  if (variable === undefined) return null;
  const tuple = dereference(store, { kind: "variable", id: variable });
  if (tuple.kind !== "skolem" || tuple.offset !== 0n) return null;
  const isTuple = ask(holder.current, { kind: "is", skolem: tuple.id, is: "tuple" });
  if (isTuple === "unknown") {
    return { kind: "assume", question: { kind: "is", skolem: tuple.id, is: "tuple" } };
  }
  if (isTuple === "false") return null;
  const shown = formatValue(store, tuple);
  if (names.tail === names.item) {
    return {
      kind: "progress",
      message: `all over ${shown}, a tuple: its items in order are ${shown} itself.`,
      operations: [{ kind: "unify", left: destination, right: tuple }],
    };
  }
  const tailVariable = environment.get(names.tail);
  if (tailVariable === undefined || tupleModel(holder.current, tuple.id).kind !== "unknown") {
    return null;
  }
  const value = resolveValue(store, { kind: "variable", id: tailVariable });
  const made = sameValueTuple(holder.current, tuple.id, `all(${shown})`, value, (part) =>
    dereference(store, part),
  );
  if (made === null) return null;
  if (made === "unsat") return unmodelled(`Verify cannot give ${shown} a length the facts allow.`);
  const [world, result] = made;
  holder.current = world;
  return {
    kind: "progress",
    message: `all over ${shown}, a tuple: one ${formatValue(store, value)} per item, a tuple as long as ${shown}.`,
    operations: [
      { kind: "unify", left: destination, right: { kind: "skolem", id: result, offset: 0n } },
    ],
  };
}

function unmodelled(message: string): Extract<Transition, { readonly kind: "unmodelled" }> {
  return { kind: "unmodelled", message };
}

/** The round a branch of an each search runs: its kind, item and cell. */
function roundOf(state: SearchState, branch: Branch): Round {
  const round = state.each?.rounds[branch.choices[0]?.alternative ?? -1];
  if (round === undefined) throw new Error("Each branch of an each search runs one round.");
  return round;
}

/** The most cells the rounds of one kind are split in, before verify gives up. */
export const CELLS_PER_KIND = 16;

/**
 * A question a round asks of its item that splits its cell (src/cells.ts):
 * a comparison between a constant and a term the facts tie to the round's
 * item at a fixed distance (the item, `ord(c)`, `c + 1`), as a condition on
 * the item. Null for any other question, which a round may not ask (it
 * asks about a value made inside the for, and abandons the world): one
 * against an outer value (`c > n`) is no condition on the item alone, nor
 * is one not at a fixed distance (`c * c > 9`).
 */
export function roundCondition(
  state: SearchState,
  branch: Branch,
  question: Question,
): { readonly round: number; readonly condition: Condition } | null {
  const holder = branch.store.world;
  const index = branch.choices[0]?.alternative;
  const round = index === undefined ? undefined : state.each?.rounds[index];
  if (holder === null || index === undefined || round === undefined || round.cell === null) {
    return null;
  }
  if (question.kind !== "compare") return null;
  const { left, relation, right } = question.comparison;
  // One side a term of the facts, the other a constant.
  const [term, value, flipped] =
    left.variable !== null && right.variable === null
      ? [left, right.offset, false]
      : left.variable === null && right.variable !== null
        ? [right, left.offset, true]
        : [null, 0n, false];
  if (term === null || term.variable === null) return null;
  const item: Term = { variable: round.item, offset: 0n };
  const { min, max } = difference(holder.current.facts, term, item);
  if (min === null || min !== max) return null;
  // term = item + min, so `term rel value` is `item rel value - min`.
  const shifted = value - min;
  const mirrored: Record<Comparison["relation"], Condition["relation"]> = {
    "<": ">",
    "<=": ">=",
    "=": "=",
    "!=": "!=",
  };
  return {
    round: index,
    condition: { relation: flipped ? mirrored[relation] : relation, value: shifted },
  };
}

/** `an integer or a character`, for kinds in the order everyKind lists them. */
function kindsText(kinds: readonly Kind[]): string {
  const texts = kinds.map((kind) => kindText[kind]);
  const last = texts.at(-1) ?? "nothing";
  return texts.length <= 1 ? last : `${texts.slice(0, -1).join(", ")} or ${last}`;
}

/**
 * What a round's result says of the for's items: "itself" where it is the
 * round's item, so the for's tuple is x; otherwise the kinds the result may
 * be, for a value that holds no unknown and whose kind a skolem can stand
 * for; null for anything else (an unknown, a function value, a reference).
 */
function resultKinds(world: World, value: Value, item: number): "itself" | Set<Kind> | null {
  const ground = (part: Value): boolean => {
    switch (part.kind) {
      case "integer":
      case "char":
      case "skolem":
        return true;
      case "tuple":
        return part.items.every(ground);
      default:
        return false;
    }
  };
  switch (value.kind) {
    case "skolem":
      if (value.id === item && value.offset === 0n) return "itself";
      return value.offset === 0n ? new Set(kindsOf(world, value.id)) : new Set<Kind>(["int"]);
    case "integer":
      return new Set<Kind>(["int"]);
    case "char":
      return new Set<Kind>(["char"]);
    case "tuple":
      return ground(value) ? new Set<Kind>(["tuple"]) : null;
    default:
      return null;
  }
}

/**
 * For a matched for (MFor): how the round left its own input, where that
 * is not the value its body gives (an unknown left unbound, or another
 * value); null where the two are the same. A run's round gives its body's
 * value as the for's item and its input as the argument's, so where they
 * are the same the for's tuple is the argument's too.
 */
function unmatchedInput(
  state: SearchState,
  request: EachRequest,
  branch: Branch,
  value: Value,
): string | null {
  if (request.input === undefined) return null;
  const id = state.declared.get(request.input.item);
  if (id === undefined) throw new Error("A matched each search declares its round's input.");
  const input = resolveValue(branch.store, { kind: "variable", id });
  return sameValue(input, value) ? null : formatValue(branch.store, input);
}

/**
 * For a matched for (MFor) whose filter drops a round's item: how the round
 * left its own input, where it is not left unbound (no item of the
 * argument stands for a dropped one); null where it is.
 */
function droppedInput(state: SearchState, request: EachRequest, branch: Branch): string | null {
  if (request.input === undefined) return null;
  const id = state.declared.get(request.input.item);
  if (id === undefined) throw new Error("A matched each search declares its round's input.");
  const input = resolveValue(branch.store, { kind: "variable", id });
  return input.kind === "variable" ? null : formatValue(branch.store, input);
}

/**
 * The tuple of a filtering for whose filter drops some items: `()` where it
 * keeps none; otherwise a tuple of a length of its own, at most the for's
 * tuple's (boundedTuple in src/world.tuples.ts), every item the one value
 * kept where each kept round gives the same one made before the for, else
 * of the kinds the kept rounds' results may be, and for a kind whose kept
 * rounds give their item, among those rounds' cells. A summary: the world is
 * marked summarised.
 */
function filteredResult(
  state: SearchState,
  store: Store,
  request: EachRequest,
  destination: Value,
  kept: readonly Branch[],
  segments: ReadonlyMap<Branch, readonly Value[]>,
): Exclude<Transition, { readonly kind: "collect" }> {
  const holder = store.world;
  if (holder === null) throw new Error("An each search runs inside a verification.");
  const shown = request.shown;
  const done = (value: Value, what: string): Exclude<Transition, { readonly kind: "collect" }> => ({
    kind: "progress",
    message: `for over ${shown}: its filter ${what}${matchedText(store, request)}.`,
    operations: [
      ...matchedArgument(request, value),
      { kind: "unify", left: destination, right: value },
    ],
  });
  if (kept.length === 0)
    return done({ kind: "tuple", items: [] }, "drops every item, so the for gives ()");
  const values = kept.map((branch) => {
    const [only] = segments.get(branch) ?? [];
    if (only === undefined) throw new Error("A kept round keeps one result.");
    return only;
  });
  for (const [position, branch] of kept.entries()) {
    const value = values[position];
    if (value === undefined) continue;
    const unmatched = unmatchedInput(state, request, branch, value);
    if (unmatched !== null) {
      return unmodelled(
        `Verify does not model this for over ${shown}, a tuple of unknown length: its body leaves its item ${unmatched}, where it gives ${formatValue(branch.store, value)}.`,
      );
    }
  }
  const name = `for(${shown})`;
  const [first] = values;
  let made: ReturnType<typeof boundedTuple>;
  if (
    first !== undefined &&
    values.every((value) => sameValue(value, first)) &&
    !madeInside(first, request.base)
  ) {
    const item = skolemFor(holder.current, first, (value) => dereference(store, value));
    if (item === null || item === "unsat") {
      return unmodelled(
        `Verify does not model this for over ${shown}: its kept value has no skolem.`,
      );
    }
    made = boundedTuple(item[0], request.tuple, name, { same: item[1] });
  } else {
    const kinds = new Set<Kind>();
    // For a kind whose kept rounds each give their item: those rounds' cells.
    const itself = new Map<Kind, Interval[] | null>();
    for (const [position, branch] of kept.entries()) {
      const round = roundOf(state, branch);
      const value = values[position];
      if (value === undefined) continue;
      const found = resultKinds(holder.current, value, round.item);
      if (found === null) {
        return unmodelled(
          `Verify does not model this for over ${shown}, a tuple of unknown length: its body gives ${formatValue(branch.store, value)}, which a summary of the for's tuple does not describe.`,
        );
      }
      if (found === "itself") {
        kinds.add(round.kind);
        const so = itself.get(round.kind);
        if (so !== null) {
          itself.set(round.kind, [...(so ?? []), ...cellIntervals(round.cell ?? wholeLine)]);
        }
      } else {
        for (const kind of found) {
          kinds.add(kind);
          itself.set(kind, null);
        }
      }
    }
    const allowed = new Map<Kind, Intervals>();
    for (const [kind, parts] of itself) {
      if (parts !== null && (kind === "int" || kind === "char")) {
        allowed.set(
          kind,
          [...parts].sort((a, b) =>
            a.low === null ? -1 : b.low === null ? 1 : a.low < b.low ? -1 : a.low > b.low ? 1 : 0,
          ),
        );
      }
    }
    made = boundedTuple(holder.current, request.tuple, name, {
      kinds,
      allowed: allowed.size === 0 ? null : allowed,
    });
  }
  if (made === "unsat") return unmodelled(`Verify cannot give ${shown} a length the facts allow.`);
  const [world, result] = made;
  holder.current = { ...world, summarised: true };
  return done(
    { kind: "skolem", id: result, offset: 0n },
    `keeps some items and drops others, so the for gives a tuple of at most as many items as ${shown}`,
  );
}

/** Whether a value holds a skolem the search made: its items, or what its bodies made. */
function madeInside(value: Value, base: SkolemId): boolean {
  switch (value.kind) {
    case "skolem":
      return value.id >= base;
    case "tuple":
      return value.items.some((item) => madeInside(item, base));
    default:
      return false;
  }
}

/** Whether two resolved values are the same ground value. */
function sameValue(left: Value, right: Value): boolean {
  switch (left.kind) {
    case "integer":
      return right.kind === "integer" && right.value === left.value;
    case "char":
      return right.kind === "char" && right.value === left.value;
    case "skolem":
      return right.kind === "skolem" && right.id === left.id && right.offset === left.offset;
    case "tuple":
      return (
        right.kind === "tuple" &&
        right.items.length === left.items.length &&
        left.items.every((item, index) => {
          const other = right.items[index];
          return other !== undefined && sameValue(item, other);
        })
      );
    default:
      // An unknown, a function or a reference: not known to be the same.
      return false;
  }
}

/** For a matched for: the argument must be the for's tuple, as iterateInto requires it at the end. */
function matchedArgument(request: EachRequest, tuple: Value): Operation[] {
  return request.input === undefined
    ? []
    : [{ kind: "unify", left: request.input.argument, right: tuple }];
}

function matchedText(store: Store, request: EachRequest): string {
  return request.input === undefined
    ? ""
    : `, which ${formatValue(store, request.input.argument)} must match`;
}

/** A question for the world, as it comes from everyItem: never a search. */
function asked(transition: Transition): Exclude<Transition, { readonly kind: "collect" }> {
  if (transition.kind === "collect") throw new Error("An every-item question starts no search.");
  return transition;
}

/**
 * A for stuck for good on an item of a kind whose round is (K), as a run
 * is. As the stuck rounds are: a check broken in each, with the same words,
 * is that broken check, as a run on such an item shows it
 * (src/verify.examples.ts reads a broken check by its message); otherwise
 * stuck for good, in the round's own words where one kind is.
 */
function stuckFor(
  shown: string,
  stuckKinds: readonly Kind[],
  rounds: readonly Extract<RoundClass, { kind: "K" }>[],
): Extract<Transition, { readonly kind: "blocked" }> {
  const [first] = rounds;
  const broken =
    first !== undefined &&
    rounds.every((round) => round.reason === "broken" && round.message === first.message);
  const message = rounds.length === 1 ? first?.message : undefined;
  return {
    kind: "blocked",
    blocker:
      broken && first !== undefined
        ? { reason: "broken", variables: [], message: first.message }
        : {
            reason: "unsupported",
            variables: [],
            message: `for is stuck: some item of ${shown} is ${kindsText(stuckKinds)}, on which its body is stuck${message === undefined ? "" : ` (${message})`}.`,
          },
  };
}

/**
 * Whether a task runs a for checked per item kind whose body may choose,
 * and its rounds may still fork where a run's rounds fork this branch, so
 * later choices wait for it, as for any work that may still choose: until
 * the for ends, and after it is stuck for good (K), while a stuck round's
 * leftover work may still choose (in a run that work is the branch's own:
 * `c + 'a'` stuck lets a later choice fire, a `one{…}` waiting does not).
 */
export function eachMayChoose(branch: Branch, task: Task): boolean {
  const entry = branch.searches.get(task.id);
  if (entry?.request.kind !== "each" || !entry.request.chooses || entry.decidedAt !== null) {
    return false;
  }
  const ended = task.waiting?.blocker.reason;
  if (ended !== "unsupported" && ended !== "broken") return true;
  // Stuck for good: its K cases agree here, or the for waits instead (eachInto).
  return stuckCases(cellEndings(entry.state)).some((found) => found.holds);
}

/** Whether an alternative's work that waits may still choose, as a run's leftover work would. */
function leftoverMayChoose(round: Branch): boolean {
  return round.work.some(
    (task) =>
      task.waiting !== null &&
      (mayChoose(task.operation, round.store) || eachMayChoose(round, task)),
  );
}

/**
 * How the round of one kind ended: what the body does on every item of that
 * kind. A round's body may choose, so the round may hold several
 * alternatives (its branches); the failed ones are gone, as in a run.
 *
 * - F: no alternative left: the body fails on such an item.
 * - S: exactly one, with its result: one result per such item.
 * - K: exactly one, stuck for good (a check broken, `c + 1` on a
 *   character), whatever else it waits on: stuck on such an item, as a
 *   run is (what comes may only fail it, and the round runs again then).
 * - M: several left, whatever they are (two results, or a result beside a
 *   stuck alternative, where a one{…} around the for would take the
 *   result): not modelled.
 * - W: an alternative waits only on what the program may still bind.
 *
 * K, M and W also say whether the round holds: whether an alternative left
 * stuck has work that may still choose (a `one{…}` waiting, not `c + 'a'`
 * stuck). In a run that work is the for's branch's own, before the rounds
 * of later items, whose choices then wait behind it, as do the choices
 * after the for.
 */
type RoundClass =
  | { readonly kind: "S"; readonly branch: Branch }
  | {
      readonly kind: "K";
      readonly branch: Branch;
      readonly reason: "unsupported" | "broken";
      readonly message: string;
      readonly holds: boolean;
    }
  | { readonly kind: "M" | "W"; readonly holds: boolean }
  | { readonly kind: "F" };

/**
 * How a for over items of several kinds ends, from its rounds' classes: as
 * its most severe item, along S < K < M < F (a failure fails the for's
 * branch whatever else is stuck or gives several results; one stuck for
 * good leaves it stuck whatever the others give), with W making the for
 * wait. Except where a holding round meets a failing one: the failure may
 * never come, behind the holding work, so the for's ending is unknown
 * (verify's own wait, for-waits). And once the for ends stuck for good (K),
 * later choices wait for it only if its K kinds hold; where they disagree
 * the ending is unknown too.
 *
 * | the other items' rounds | no item's round fails | some item's round fails  |
 * | ----------------------- | --------------------- | ------------------------ |
 * | one waits (W)           | the for waits         | fails; unknown if one holds |
 * | none waits              | the max of S, K and M | fails; unknown if one holds |
 *
 * Where it ends K, it is stuck; later choices wait for it if its K kinds
 * hold, and its ending is unknown if they disagree.
 *
 * (An M round holds too where a stuck alternative of it does: the failure
 * may never come behind it.)
 */
const severity = { S: 0, K: 1, M: 2, F: 3 } as const;
type Ending = keyof typeof severity;

function classOf(alternatives: readonly Branch[]): RoundClass {
  const live = alternatives.filter((branch) => branch.status !== "failed");
  const [only] = live;
  if (only === undefined) return { kind: "F" };
  const holds = live.some((branch) => branch.status === "stuck" && leftoverMayChoose(branch));
  /**
   * What a stuck alternative waits on for good, or null where all it waits
   * on may still come. One step stuck for good is enough: the alternative
   * gives no result whatever comes, and what comes can only fail it (the
   * round is retried then, as the program binds what it waits on).
   */
  const forGood = (branch: Branch): Waiting | null =>
    waitingWork(branch).find((work) => work.reason === "unsupported" || work.reason === "broken") ??
    null;
  if (live.some((branch) => branch.status === "stuck" && forGood(branch) === null)) {
    return { kind: "W", holds };
  }
  if (live.length > 1) return { kind: "M", holds };
  if (only.status === "succeeded") return { kind: "S", branch: only };
  const stuck = forGood(only);
  if (stuck === null) return { kind: "W", holds };
  return {
    kind: "K",
    branch: only,
    reason: stuck.reason === "broken" ? "broken" : "unsupported",
    message: stuck.message,
    holds,
  };
}

/** "No item lands in a failing case of its round", with the names of the calls its cases split on. */
function noFailingCase(world: World, state: SearchState, request: EachRequest): Question {
  const calls = new Set(
    state.branches.flatMap((branch) => [
      ...(branch.store.round ?? new Map<SkolemId, boolean>()).keys(),
    ]),
  );
  const names = [...calls]
    .filter((id) => id >= request.base)
    .map((id) => skolemText(world, id, 0n));
  return {
    kind: "noFailingCase",
    skolem: request.tuple,
    base: request.base,
    callees: [...new Set(names)],
  };
}

/**
 * How one kind's round ends, over its cases. A call taken by its <decides>
 * declaration in a round splits it in two cases (src/machine.ts): one goes
 * on with the call's result, the other fails there. Each case is classed
 * (classOf); the kind ends as its most severe case but F, and straddles
 * where some case is F: whether its round fails on an item then depends on
 * how the calls go on it (the "noFailingCase" question, eachInto). It waits
 * where a case waits, and holds where a case holds.
 */
type KindEnding =
  | { readonly kind: "W"; readonly holds: boolean }
  | { readonly kind: "F" }
  | {
      readonly kind: "S" | "K" | "M";
      /** Its cases but the failing ones. */
      readonly cases: readonly RoundClass[];
      readonly straddles: boolean;
      readonly holds: boolean;
    };

/**
 * The most calls taken by <decides> declaration one round of a for splits
 * its cases on (splitRound in src/machine.ts, which abandons the world
 * past it): casesOf enumerates 2 ** calls cases. A call is counted by its
 * result, so one written once but reached in two alternatives of a round
 * (`(d[c]; 1) | (d[c]; 2)`, after the fork) counts twice; so do the calls an
 * enclosing round split on, which a nested for's rounds inherit.
 */
export const ROUND_CALLS = 6;

/**
 * The cases of one round: for each way its calls may go (each call
 * returning or failing), the alternatives that go that way. A branch is in
 * every case its own answers (Store.round) do not contradict: one that has
 * not made a call yet is in the cases of both answers to it.
 */
function casesOf(round: readonly Branch[]): Branch[][] {
  const answers = (branch: Branch): ReadonlyMap<SkolemId, boolean> =>
    branch.store.round ?? new Map<SkolemId, boolean>();
  // A call answered alike in every branch (one an enclosing round split
  // on) is no case of this round.
  const calls = [...new Set(round.flatMap((branch) => [...answers(branch).keys()]))].filter(
    (call) => new Set(round.map((branch) => answers(branch).get(call))).size > 1,
  );
  if (calls.length > ROUND_CALLS) throw new Error("A round splits on at most ROUND_CALLS calls.");
  const cases: Branch[][] = [];
  for (let assignment = 0; assignment < 2 ** calls.length; assignment++) {
    const answer = (index: number): boolean => (assignment & (1 << index)) === 0;
    cases.push(
      round.filter((branch) =>
        calls.every((call, index) => {
          const taken = branch.store.round?.get(call);
          return taken === undefined || taken === answer(index);
        }),
      ),
    );
  }
  return cases;
}

/** Each live round (a kind, and a cell of it), over its cases (KindEnding), by its number. */
function cellEndings(state: SearchState): Map<number, KindEnding> {
  const endings = new Map<number, KindEnding>();
  for (const [index, round] of (state.each?.rounds ?? []).entries()) {
    if (!round.live) continue;
    const alternatives = state.branches.filter(
      (branch) => branch.choices[0]?.alternative === index,
    );
    const cases = casesOf(alternatives).map(classOf);
    const holds = cases.some((found) => found.kind !== "S" && found.kind !== "F" && found.holds);
    if (cases.some((found) => found.kind === "W")) {
      endings.set(index, { kind: "W", holds });
      continue;
    }
    const rest = cases.filter((found) => found.kind !== "F");
    const most = rest.reduce<"S" | "K" | "M" | null>((worst, found) => {
      if (found.kind === "W") return worst;
      return worst === null || severity[found.kind] > severity[worst] ? found.kind : worst;
    }, null);
    endings.set(
      index,
      most === null
        ? { kind: "F" }
        : { kind: most, cases: rest, straddles: rest.length < cases.length, holds },
    );
  }
  return endings;
}

/** The K cases of the cells that end K. */
function stuckCases(
  endings: ReadonlyMap<number, KindEnding>,
): Extract<RoundClass, { kind: "K" }>[] {
  return [...endings.values()].flatMap((ending) =>
    ending.kind === "K" ? ending.cases.flatMap((found) => (found.kind === "K" ? [found] : [])) : [],
  );
}

/**
 * The end of a for checked per item kind, once every round has ended. A
 * round that bound (waited to bind) a variable from outside the for, or
 * that took a call by declaration, is not modelled. Otherwise each kind's
 * round has a class (classOf), and the for ends as its most severe item
 * (severity). Where a round waits, so does the for, unless an item's round
 * fails, which fails it all the same. Else the world is asked, from the
 * most severe class down, whether every item is of a kind no more severe
 * than the next class (each known item first, then the every-item
 * question): no, and the for ends as that class does: F fails it, M is not
 * modelled, K is stuck for good, as a run is. A threshold no kind sits just
 * above is not asked. Every item of an S kind: the for's tuple, x itself
 * where each round gives its item, the value where each gives the same one
 * made before the for, else a tuple as long as x of the kinds they may be
 * (a summary: World.summarised).
 *
 * A matched for (MFor) also needs each round's input to end as its body's
 * value (unmatchedInput), and matches its argument against the tuple. A
 * body stuck for good is not modelled there: a matched for matches its
 * argument once its condition is done, even while a body is stuck.
 */
export function eachInto(
  state: SearchState,
  store: Store,
  request: EachRequest,
  destination: Value,
): Exclude<Transition, { readonly kind: "collect" }> {
  const holder = store.world;
  if (holder === null) throw new Error("An each search runs inside a verification.");
  const shown = request.shown;
  const notModelled = (why: string) =>
    unmodelled(`Verify does not model this for over ${shown}, a tuple of unknown length: ${why}.`);
  for (const branch of state.branches) {
    const on = `on an item of ${shown} that is ${kindText[roundOf(state, branch).kind]}`;
    if (branch.rigidWaits.length > 0) {
      return notModelled("its body binds a variable from outside the for");
    }
    if (branch.status === "error" || branch.status === "pruned" || branch.status === "running") {
      return notModelled(`its body ends ${on} with ${branch.diagnostic ?? "an error"}`);
    }
  }
  const endings = cellEndings(state);
  const rounds = state.each?.rounds ?? [];
  const roundAt = (index: number): Round => {
    const round = rounds[index];
    if (round === undefined) throw new Error("A cell is a round of the search.");
    return round;
  };
  for (const [index, ending] of endings) {
    // A matched for matches its argument once its condition is done, even
    // while a body is stuck: what a run then does is not read here.
    const [stuck] = ending.kind === "K" ? stuckCases(new Map([[index, ending]])) : [];
    if (stuck !== undefined && request.input !== undefined) {
      return notModelled(
        `its body is stuck on an item of ${shown} that is ${kindText[roundAt(index).kind]} (${stuck.message}), and the for is matched against a value`,
      );
    }
  }
  const cellsWhere = (matches: (ending: KindEnding) => boolean): number[] =>
    [...endings].flatMap(([index, ending]) => (matches(ending) ? [index] : []));
  /** The kinds of some cells, in the order everyKind lists them. */
  const kindsOf = (cells: readonly number[]): Kind[] =>
    [...everyKind].filter((kind) => cells.some((index) => roundAt(index).kind === kind));
  /**
   * The world's answer to "every item of x lies in one of these cells", or
   * the split: by kind, and for a kind some of whose cells are left out,
   * whether some item lies in each of those (everyInCells).
   */
  const everyIn = (cells: readonly number[]) => {
    const permitted = new Map<Kind, Cell[]>();
    for (const kind of kindsOf(cells)) {
      const excluded = [...endings.keys()].flatMap((index) => {
        const round = roundAt(index);
        return round.kind === kind && !cells.includes(index) && round.cell !== null
          ? [round.cell]
          : [];
      });
      permitted.set(kind, excluded);
    }
    return everyInCells(store, request.tuple, permitted);
  };
  const failure = (
    holding: readonly number[],
  ): Exclude<Transition, { readonly kind: "collect" }> => ({
    kind: "failure",
    message:
      holding.length === 0
        ? `for fails: ${shown} has an item, and the body fails on every item.`
        : `for fails: some item of ${shown} is not ${cellsText(holding)}, and the body fails on an item of its kind.`,
  });
  const cellsText = (cells: readonly number[]): string =>
    kindsText(kindsOf(cells)) +
    (cells.some((index) => roundAt(index).cell !== null && roundAt(index).cell !== wholeLine)
      ? ` in ${cells
          .flatMap((index) => {
            const { cell } = roundAt(index);
            return cell === null || cell === wholeLine ? [] : [cellText(cell)];
          })
          .join(", ")}`
      : "");
  const waitsFor = (why: string): Extract<Transition, { kind: "blocked" }> => ({
    kind: "blocked",
    blocker: { reason: "search", variables: [], message: `for waits: ${why}.` },
  });
  const straddles = (ending: KindEnding): boolean =>
    ending.kind !== "W" && ending.kind !== "F" && ending.straddles;
  const waiting = cellsWhere((ending) => ending.kind === "W").length > 0;
  // In a filtering for, a round stuck or waiting is unknown beside one that
  // may fail, as one that holds is: its filter may be what is stuck, which
  // holds back the items after it (conservative where the body is).
  const holdingBack = cellsWhere(
    (ending) =>
      (ending.kind !== "F" && ending.holds) ||
      (request.filtered && (ending.kind === "K" || ending.kind === "W")),
  );
  const notFailing = cellsWhere((ending) => ending.kind !== "F");
  const sure = cellsWhere((ending) => ending.kind !== "F" && !straddles(ending));
  if (waiting || holdingBack.length > 0) {
    // An item whose round fails fails the for, wherever another waits or is
    // stuck; but not where a round left stuck may still choose: that work
    // is the run's, before a later item's round, whose own choices then
    // wait behind it, so the failure may never come. Nor where an item's
    // round fails only in some cases, beside one that holds.
    if (notFailing.length < endings.size) {
      const every = everyIn(notFailing);
      if (every.kind === "ask") return asked(every.transition);
      if (!every.value.holds) {
        if (holdingBack.length === 0) return failure(notFailing);
        return waitsFor(
          `its body fails on some items of ${shown}, and is stuck on others where it may still choose`,
        );
      }
    }
    if (holdingBack.length > 0 && sure.length < notFailing.length) {
      const every = everyIn(sure);
      if (every.kind === "ask") return asked(every.transition);
      if (!every.value.holds) {
        return waitsFor(
          `its body may fail on some items of ${shown}, and is stuck on others where it may still choose`,
        );
      }
    }
  }
  if (waiting) return waitsFor(`its body waits on an item of ${shown}`);
  if (escapes(holder.current) !== request.before) {
    return notModelled("its body forgets an ascription's value or calls an unknown type");
  }
  const severityOf = (ending: KindEnding): number => {
    if (ending.kind === "W") throw new Error("A waiting round ends nothing: the for waits.");
    return severity[ending.kind];
  };
  // F: an item in a cell whose round always fails fails the for; then, where
  // some cell's round fails only in some cases, whether an item lands in one.
  if (notFailing.length < endings.size) {
    const every = everyIn(notFailing);
    if (every.kind === "ask") return asked(every.transition);
    if (!every.value.holds) return failure(notFailing);
  }
  if (sure.length < notFailing.length) {
    const calls = noFailingCase(holder.current, state, request);
    const answer = ask(holder.current, calls);
    if (answer === "unknown") return { kind: "assume", question: calls };
    if (answer === "false") {
      // Some item lands in a failing case: one in a cell whose round has one.
      const every = everyIn(sure);
      if (every.kind === "ask") return asked(every.transition);
      if (every.value.holds) {
        return {
          kind: "discharge",
          message: `no item of ${shown} lies in a cell whose round has a failing case, so none lands in one.`,
        };
      }
      return {
        kind: "failure",
        message: `for fails: the calls its body takes by declaration fail it on some item of ${shown}.`,
      };
    }
  }
  const above: readonly (readonly [Ending, "M" | "K"])[] = [
    ["K", "M"],
    ["S", "K"],
  ];
  for (const [threshold, next] of above) {
    if (cellsWhere((ending) => ending.kind === next).length === 0) continue;
    const within = cellsWhere((ending) => severityOf(ending) <= severity[threshold]);
    const every = everyIn(within);
    if (every.kind === "ask") return asked(every.transition);
    if (every.value.holds) continue;
    switch (next) {
      case "M":
        return notModelled(
          `its body gives several results, or a result beside a stuck alternative, on an item of ${shown} that is ${cellsText(cellsWhere((ending) => ending.kind === "M"))}`,
        );
      case "K": {
        // Later choices wait for the for while a stuck round's leftover
        // work may still choose (eachMayChoose). Rounds that differ there
        // leave the run's order to the kinds present: verify's own wait.
        const leftovers = stuckCases(endings).map((found) => found.holds);
        if (leftovers.some((choose) => choose) && !leftovers.every((choose) => choose)) {
          return waitsFor(
            `its body is stuck on some items of ${shown}, where it may still choose on some kinds and not on others`,
          );
        }
        return stuckFor(
          shown,
          kindsOf(cellsWhere((ending) => ending.kind === "K")),
          stuckCases(endings),
        );
      }
      default:
        return unreachable(next);
    }
  }
  const holdingCells = cellsWhere((ending) => ending.kind === "S");
  const holding = kindsOf(holdingCells);
  const succeeded = [...endings.values()].flatMap((ending) =>
    ending.kind === "S"
      ? ending.cases.flatMap((found) => (found.kind === "S" ? [found.branch] : []))
      : [],
  );
  // The rounds are done: their items no longer take places in the solver.
  for (const round of rounds) holder.current = forgetItem(holder.current, round.item);
  // A filtering for's rounds each give a segment, the results kept for the
  // item: none where the filter drops it, one where it keeps it.
  const segments = new Map<Branch, readonly Value[]>();
  if (request.filtered) {
    for (const branch of succeeded) {
      const segment = resolveValue(branch.store, branch.output);
      if (segment.kind !== "tuple" || segment.items.length > 1) {
        return notModelled(
          `its filter keeps an item ${segment.kind === "tuple" ? `${segment.items.length} times` : "otherwise than once or not at all"}`,
        );
      }
      segments.set(branch, segment.items);
    }
    const kept = succeeded.filter((branch) => segments.get(branch)?.length === 1);
    if (kept.length < succeeded.length) {
      for (const branch of succeeded) {
        if (kept.includes(branch)) continue;
        const unmatched = droppedInput(state, request, branch);
        if (unmatched !== null) {
          return notModelled(`its body leaves its item ${unmatched}, where the filter drops it`);
        }
      }
      return filteredResult(state, store, request, destination, kept, segments);
    }
  }
  /** What a round gives for its item: its result, or the one its filter keeps. */
  const valueOf = (branch: Branch): Value => {
    const [only] = segments.get(branch) ?? [];
    return only ?? resolveValue(branch.store, branch.output);
  };
  // Every item is of a kind whose round succeeded: the for's tuple.
  let itself = true;
  const resultKindsAll = new Set<Kind>();
  const results: Value[] = [];
  for (const branch of succeeded) {
    const value = valueOf(branch);
    results.push(value);
    const unmatched = unmatchedInput(state, request, branch, value);
    if (unmatched !== null) {
      return unmodelled(
        `Verify does not model this for over ${shown}, a tuple of unknown length: its body leaves its item ${unmatched}, where it gives ${formatValue(branch.store, value)}.`,
      );
    }
    const found = resultKinds(holder.current, value, roundOf(state, branch).item);
    if (found === null) {
      return unmodelled(
        `Verify does not model this for over ${shown}, a tuple of unknown length: its body gives ${formatValue(branch.store, value)}, which a summary of the for's tuple does not describe.`,
      );
    }
    if (found === "itself") {
      resultKindsAll.add(roundOf(state, branch).kind);
    } else {
      itself = false;
      for (const kind of found) resultKindsAll.add(kind);
    }
  }
  const tuple: Value = { kind: "skolem", id: request.tuple, offset: 0n };
  if (itself) {
    return {
      kind: "progress",
      message: `for over ${shown}: every item is ${kindsText(holding)}, on which the body holds and gives the item, so the for gives ${shown}${matchedText(store, request)}.`,
      operations: [
        ...matchedArgument(request, tuple),
        { kind: "unify", left: destination, right: tuple },
      ],
    };
  }
  // Every round gives one known value, the same, made before the for: each
  // item of the for's tuple is that value, exactly.
  const [first] = results;
  if (
    first !== undefined &&
    results.every((value) => sameValue(value, first)) &&
    !madeInside(first, request.base)
  ) {
    const same = sameValueTuple(holder.current, request.tuple, `for(${shown})`, first, (value) =>
      dereference(store, value),
    );
    if (same === "unsat")
      return unmodelled(`Verify cannot give ${shown} a length the facts allow.`);
    if (same !== null) {
      const [world, result] = same;
      holder.current = world;
      const value: Value = { kind: "skolem", id: result, offset: 0n };
      return {
        kind: "progress",
        message: `for over ${shown}: every item is ${kindsText(holding)}, on which the body holds and gives ${formatValue(store, first)}, so the for gives a tuple as long as ${shown}, each item ${formatValue(store, first)}${matchedText(store, request)}.`,
        operations: [
          ...matchedArgument(request, value),
          { kind: "unify", left: destination, right: value },
        ],
      };
    }
  }
  const made = sameLengthTuple(holder.current, request.tuple, `for(${shown})`, resultKindsAll);
  if (made === "unsat") {
    return unmodelled(`Verify cannot give ${shown} a length the facts allow.`);
  }
  const [world, result] = made;
  holder.current = { ...world, summarised: true };
  const value: Value = { kind: "skolem", id: result, offset: 0n };
  return {
    kind: "progress",
    message: `for over ${shown}: every item is ${kindsText(holding)}, on which the body holds, so the for gives a tuple as long as ${shown} of ${kindsText([...everyKind].filter((kind) => resultKindsAll.has(kind)))}${matchedText(store, request)}.`,
    operations: [
      ...matchedArgument(request, value),
      { kind: "unify", left: destination, right: value },
    ],
  };
}
