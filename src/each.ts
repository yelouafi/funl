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
 * in src/machine.ts), bind nothing outside the for, use no heap and make no
 * choice. Then the round of a kind says what the body does on every item of
 * that kind, and the for holds exactly when every item of x is of a kind
 * whose round succeeded: the world is asked that, as `string` asks whether
 * every item is a character.
 *
 * This goes beyond Essential Verse, whose rewriter takes a for over a skolem
 * tuple as one optimistic round (VSkolApply on x[i]); recorded in
 * docs/departures.md.
 */
import { expressionMayChoose } from "./evaluator.ts";
import type { Expression } from "./ast.ts";
import type { Branch, SearchState } from "./machine.state.ts";
import type { Operation, SearchRequest, SkolemId, Transition, Value } from "./runtime.ts";
import { dereference, formatValue, resolveValue } from "./store.ts";
import type { Store } from "./store.ts";
import { everyItem } from "./tuples.ts";
import { waitingWork } from "./verify.worlds.ts";
import {
  ask,
  everyKind,
  kindItem,
  kindText,
  kindsOf,
  partName,
  sameLengthTuple,
  sameValueTuple,
  tupleModel,
} from "./world.ts";
import type { Kind, World } from "./world.ts";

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

/** How many skolems of the sorts a call taken by declaration or an ascription adds. */
function escapes(world: World): number {
  return world.relies.size + world.results.size + world.ascribed.size + world.typeResults.size;
}

/**
 * Where `for (c: x) { e }` starts inside a verification, on x a skolem
 * tuple of unknown length and e making no choice: the each search that
 * checks it per item kind, after a split on whether x is a tuple where the
 * world does not say. Null where the for runs as it does elsewhere.
 */
export function eachOver(
  store: Store,
  operation: Operation,
  collect: Extract<Transition, { readonly kind: "collect" }>,
): Transition | null {
  const holder = store.world;
  if (holder === null || operation.kind !== "evaluate") return null;
  const { expression, environment, destination } = operation;
  if (expression.kind !== "for" || collect.search.kind !== "for") return null;
  // A matched for (MFor) brings its input, resolved where the for starts.
  const input = collect.search.input;
  const names = itemOf(expression.condition);
  // A choice in the body would make the rounds' counts multiply.
  if (names === null || expressionMayChoose(expression.body)) return null;
  const variable = environment.get(names.tuple);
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
      body: expression.body,
      item: names.item,
      ...(input === undefined ? {} : { input }),
      tuple: tuple.id,
      shown: formatValue(store, tuple),
      rounds,
      base,
      before: escapes(world),
    },
    environment,
    destination,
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
  if (names === null) return null;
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

/** The round a branch of an each search runs: its kind and item. */
function roundOf(request: EachRequest, branch: Branch): EachRequest["rounds"][number] {
  const round = request.rounds[branch.choices[0]?.alternative ?? -1];
  if (round === undefined) throw new Error("Each branch of an each search runs one round.");
  return round;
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

/**
 * The end of a for checked per item kind, once every round has ended:
 *
 * - a round that waits on what the program may still bind: the for waits;
 * - a round that bound (waited to bind) a variable from outside the for,
 *   or took a call by declaration: not modelled;
 * - otherwise, with S, F and K the kinds whose round succeeded, failed and
 *   is stuck for good (a check broken, `c + 1` on a character): where F
 *   and K are both there, the world is first asked whether every item is
 *   of a kind in S or K (no: an item's round fails, and so does the for,
 *   as a failure fails a branch whatever else is stuck); then whether every
 *   item is of a kind in S (each known item first, then the every-item
 *   question). Yes: the for gives the tuple of the rounds' results, x
 *   itself where each is its item, else a tuple as long as x of the kinds
 *   they may be (a summary: World.summarised). No: some item is of a kind
 *   whose round failed, and so does the for; or, F having none, of one
 *   whose round is stuck, and the for is blocked for good, as a run is.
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
  // The kinds whose round is stuck for good, each with why: the for is stuck
  // on an item of one, as a run is (below).
  const stuckOn = new Map<
    Kind,
    { readonly reason: "unsupported" | "broken"; readonly message: string }
  >();
  for (const branch of state.branches) {
    const { kind } = roundOf(request, branch);
    const on = `on an item of ${shown} that is ${kindText[kind]}`;
    if (branch.rigidWaits.length > 0) {
      return unmodelled(
        `Verify does not model this for over ${shown}, a tuple of unknown length: its body binds a variable from outside the for.`,
      );
    }
    if (branch.status === "error" || branch.status === "pruned" || branch.status === "running") {
      return unmodelled(
        `Verify does not model this for over ${shown}, a tuple of unknown length: its body ends ${on} with ${branch.diagnostic ?? "an error"}.`,
      );
    }
    if (branch.status !== "stuck") continue;
    const waits = waitingWork(branch);
    const forGood = waits.find((work) => work.reason === "unsupported" || work.reason === "broken");
    if (forGood === undefined) continue;
    // A matched for (MFor) matches its argument once the condition is done,
    // even while a body is stuck: what a run then does is not read here.
    if (request.input !== undefined) {
      return unmodelled(
        `Verify does not model this for over ${shown}, a tuple of unknown length: its body is stuck ${on} (${forGood.message}), and the for is matched against a value.`,
      );
    }
    stuckOn.set(kind, {
      reason: forGood.reason === "broken" ? "broken" : "unsupported",
      message: forGood.message,
    });
  }
  const waiting = state.branches.some(
    (branch) => branch.status === "stuck" && !stuckOn.has(roundOf(request, branch).kind),
  );
  if (waiting) {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: `for waits: its body waits on an item of ${shown}.`,
      },
    };
  }
  if (escapes(holder.current) !== request.before) {
    return unmodelled(
      `Verify does not model this for over ${shown}, a tuple of unknown length: its body takes a call by its declaration or forgets an ascription's value.`,
    );
  }
  const succeeded = state.branches.filter((branch) => branch.status === "succeeded");
  const holding = [...everyKind].filter((kind) =>
    succeeded.some((branch) => roundOf(request, branch).kind === kind),
  );
  const failing = state.branches.some((branch) => branch.status === "failed");
  // A run fails on an item whose round fails, wherever another is stuck; so
  // where some rounds fail and some are stuck, the first question is
  // whether every item is of a kind whose round holds or is stuck.
  const stuckKinds = [...everyKind].filter((kind) => stuckOn.has(kind));
  const every = everyItem(
    store,
    request.tuple,
    failing && stuckKinds.length > 0
      ? [...everyKind].filter((kind) => holding.includes(kind) || stuckOn.has(kind))
      : holding,
  );
  if (every.kind === "ask") {
    const asking = every.transition;
    if (asking.kind === "collect") throw new Error("An every-item question starts no search.");
    return asking;
  }
  if (!every.value.holds && failing) {
    const which =
      every.value.item === null
        ? `some item of ${shown} is not ${kindsText(holding)}`
        : `${formatValue(store, { kind: "skolem", id: every.value.item, offset: 0n })} is not ${kindsText(holding)}`;
    return {
      kind: "failure",
      message:
        holding.length === 0
          ? `for fails: ${shown} has an item, and the body fails on every item.`
          : `for fails: ${which}, and the body fails on an item of its kind.`,
    };
  }
  if (!every.value.holds || (failing && stuckKinds.length > 0)) {
    // No item is of a kind whose round fails. Then whether every item is of
    // one whose round holds: no, some item's round is stuck, and so is the for.
    const held = every.value.holds ? everyItem(store, request.tuple, holding) : every;
    if (held.kind === "ask") {
      const asking = held.transition;
      if (asking.kind === "collect") throw new Error("An every-item question starts no search.");
      return asking;
    }
    if (!held.value.holds) {
      // As the stuck rounds are: a check broken in each, with the same
      // words, is that broken check, as a run on such an item shows it
      // (src/verify.examples.ts reads a broken check by its message);
      // otherwise stuck for good, in the round's own words where one kind is.
      const rounds = [...stuckOn.values()];
      const [first] = rounds;
      const broken =
        first !== undefined &&
        rounds.every((round) => round.reason === "broken" && round.message === first.message);
      const message = stuckOn.size === 1 ? first?.message : undefined;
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
  }
  // Every item is of a kind whose round succeeded: the for's tuple.
  let itself = true;
  const resultKindsAll = new Set<Kind>();
  const results: Value[] = [];
  for (const branch of succeeded) {
    const value = resolveValue(branch.store, branch.output);
    results.push(value);
    const unmatched = unmatchedInput(state, request, branch, value);
    if (unmatched !== null) {
      return unmodelled(
        `Verify does not model this for over ${shown}, a tuple of unknown length: its body leaves its item ${unmatched}, where it gives ${formatValue(branch.store, value)}.`,
      );
    }
    const found = resultKinds(holder.current, value, roundOf(request, branch).item);
    if (found === null) {
      return unmodelled(
        `Verify does not model this for over ${shown}, a tuple of unknown length: its body gives ${formatValue(branch.store, value)}, which a summary of the for's tuple does not describe.`,
      );
    }
    if (found === "itself") {
      resultKindsAll.add(roundOf(request, branch).kind);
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
