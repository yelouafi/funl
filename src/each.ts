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
 * (classOf, in src/each.classes.ts), and the for ends as its most severe
 * item (eachInto): the world is asked whether every item is of a kind whose
 * round succeeded, as `string` asks whether every item is a character, and
 * the for's tuple is made of the rounds' results (src/each.results.ts).
 * This module recognises the shapes a for or an all over such a tuple
 * takes, and combines the rounds' classes.
 *
 * This goes beyond Essential Verse, whose rewriter takes a for over a skolem
 * tuple as one optimistic round (VSkolApply on x[i]); recorded in
 * docs/departures.md.
 */
import { expressionMayChoose, expressionMayUseReferences } from "./evaluator.ts";
import { freeVariables, unreachable } from "./ast.ts";
import type { Expression } from "./ast.ts";
import type { Branch, Round, SearchState } from "./machine.state.ts";
import type {
  Environment,
  Operation,
  SearchInput,
  SkolemId,
  Transition,
  Value,
} from "./runtime.ts";
import { dereference, formatValue, resolveValue } from "./store.ts";
import type { Store } from "./store.ts";
import { everyInCells } from "./tuples.ts";
import { cellText, wholeLine } from "./cells.ts";
import type { Cell, Condition } from "./cells.ts";
import { difference } from "./solver.ts";
import type { Comparison, Term } from "./solver.ts";
import { everyKind, kindText, partName, skolemText } from "./world.state.ts";
import type { Kind, Question, World } from "./world.state.ts";
import { forgetItem } from "./world.cells.ts";
import { kindItem, sameValueTuple, tupleModel } from "./world.tuples.ts";
import { ask } from "./world.ts";
import { pendingIn } from "./verify.worlds.ts";
import { cellEndings, goesOn, roundOf, severity, stuckCases } from "./each.classes.ts";
import type { EachRequest, Ending, KindEnding, RoundClass } from "./each.classes.ts";
import { forTuple, kindsText, unmodelled } from "./each.results.ts";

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
  references: boolean,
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
    references,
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
    /** Whether the program has references (SearchState.references). */
    readonly references: boolean;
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
  if (run.references && expressionMayUseReferences(run.body)) {
    // A run's rounds run in the for's own branch, where one that may still
    // use references (an unknown call, a var) holds a later one's reference
    // operations back, as a choice holds later choices: rounds checked
    // apart do not keep that order.
    return unmodelled(
      `Verify does not model this for over ${formatValue(store, tuple)}, a tuple of unknown length: its body may use references, which a run orders across its rounds.`,
    );
  }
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
export function allOver(
  store: Store,
  operation: Operation,
  references: boolean,
): Transition | null {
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
      references,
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
  const each = state.each;
  if (each !== null) each.ended = null;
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
  const others = (cells: readonly number[]): number[] =>
    [...endings.keys()].filter((cell) => !cells.includes(cell));
  // What the for's ending passes on: a round that ended with, or waits on,
  // one of verify's own approximations, in a cell the world does not say,
  // without asking, that no item lies in (EachState.taint).
  if (each !== null) {
    each.taint = [...endings.keys()].some((cell) => {
      const tainted = state.branches.some(
        (branch) =>
          branch.choices[0]?.alternative === cell &&
          (branch.tainted ||
            ((branch.status === "stuck" || branch.status === "running") && pendingIn(branch))),
      );
      if (!tainted) return false;
      const elsewhere = everyIn(others([cell]));
      return elsewhere.kind === "ask" || !elsewhere.value.holds;
    });
  }
  /**
   * Whether a run may get past this for, stuck for good (K) here: whether
   * an item may be of a kind a run gets past (goesOn: a case that gives a
   * result, or one stuck beside work of verify's own, which may fail or go
   * on in a run). Not where the world says, without asking, that no item is
   * of such a kind. Nor where it says that some item is of a kind stuck in
   * every case, and the kinds a run gets past only give a result there:
   * every other item then gives a result or is stuck, so no run gets past.
   */
  const mayGetPast = (): boolean => {
    const passable = cellsWhere(goesOn);
    if (passable.length === 0) return false;
    const elsewhere = everyIn(others(passable));
    if (elsewhere.kind !== "ask" && elsewhere.value.holds) return false;
    if (stuckCases(endings).some((found) => found.goesOn)) return true;
    const stuckForGood = cellsWhere((ending) => ending.kind === "K" && !goesOn(ending));
    if (stuckForGood.length === 0) return true;
    const outside = everyIn(others(stuckForGood));
    return outside.kind === "ask" || outside.value.holds;
  };
  const waitsFor = (why: string): Extract<Transition, { kind: "blocked" }> => ({
    kind: "blocked",
    blocker: { reason: "search", variables: [], message: `for waits: ${why}.` },
  });
  const straddles = (ending: KindEnding): boolean =>
    ending.kind !== "W" && ending.kind !== "F" && ending.straddles;
  const waiting = cellsWhere((ending) => ending.kind === "W").length > 0;
  // In a filtering for, a round stuck, waiting or with several alternatives
  // is unknown beside one that may fail, as one that holds is: its filter
  // may be what is stuck, in its only alternative or in one beside others
  // (`1 | (c = 1; () + 1)` gives a result and is stuck), which holds back
  // the items after it (conservative where the body is).
  const holdingBack = cellsWhere(
    (ending) =>
      (ending.kind !== "F" && ending.holds) ||
      (request.filtered && (ending.kind === "K" || ending.kind === "W" || ending.kind === "M")),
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
        if (each !== null) each.ended = mayGetPast() ? "may" : "stuck";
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
  return forTuple(state, store, request, destination, succeeded, holding);
}
