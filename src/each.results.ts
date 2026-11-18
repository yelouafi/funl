/*
 * The tuple a for checked per item kind gives, once every item is of a
 * cell whose round succeeded (docs/verify.md, "The for's tuple", "A for
 * with a filter"): x itself, one value per item, a summary as long as x,
 * or, for a filtering for that drops some items, a tuple of a length of its
 * own; and, for a for matched against a value, the check of each round's
 * input against what it gives.
 */
import type { Branch, SearchState } from "./machine.state.ts";
import type { Operation, SkolemId, Transition, Value } from "./runtime.ts";
import { dereference, formatValue, resolveValue } from "./store.ts";
import type { Store } from "./store.ts";
import { cellIntervals, wholeLine } from "./cells.ts";
import type { Interval, Intervals } from "./cells.ts";
import { everyKind, kindText, kindsOf } from "./world.state.ts";
import type { Kind, World } from "./world.state.ts";
import { boundedTuple, sameLengthTuple, sameValueTuple, skolemFor } from "./world.tuples.ts";
import { roundOf } from "./each.classes.ts";
import type { EachRequest } from "./each.classes.ts";

export function unmodelled(message: string): Extract<Transition, { readonly kind: "unmodelled" }> {
  return { kind: "unmodelled", message };
}

/** `an integer or a character`, for kinds in the order everyKind lists them. */
export function kindsText(kinds: readonly Kind[]): string {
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
        `Verify does not model this for over ${shown}, a tuple of unknown length: its body keeps ${formatValue(kept[0]?.store ?? store, first)}, which a summary of the for's tuple does not describe.`,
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
          // Kept cells of one kind are disjoint, so at most one has no low end.
          [...parts].sort((a, b) =>
            a.low === b.low ? 0 : a.low === null ? -1 : b.low === null ? 1 : a.low < b.low ? -1 : 1,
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

/**
 * The for's tuple, once every item is of a cell whose round succeeded:
 * from the succeeding rounds' results (their segments, for a filtering
 * for), x itself where each gives its item, one value per item where each
 * gives the same one made before the for, else a summary as long as x of
 * the kinds they may be (World.summarised); for a filtering for that drops
 * some items, filteredResult. holding names the kinds of the cells that
 * succeeded, for the trace.
 */
export function forTuple(
  state: SearchState,
  store: Store,
  request: EachRequest,
  destination: Value,
  succeeded: readonly Branch[],
  holding: readonly Kind[],
): Exclude<Transition, { readonly kind: "collect" }> {
  const holder = store.world;
  if (holder === null) throw new Error("An each search runs inside a verification.");
  const shown = request.shown;
  const notModelled = (why: string) =>
    unmodelled(`Verify does not model this for over ${shown}, a tuple of unknown length: ${why}.`);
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
