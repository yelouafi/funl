// Compare a proved function with the Machine. The theorem speaks of the core
// program, so the translation into it has to be tested.
import { freeVariables } from "../../src/ast.ts";
import { Machine } from "../../src/index.ts";
import { charText, stringText } from "../../src/lexer.ts";
import { DEPTH_LIMIT_MESSAGE } from "../../src/machine.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { parse } from "../../src/index.ts";
import { acceptedCalls } from "./asserted.ts";
import { withoutTests } from "./erase.ts";
import { moduleOf, runAsJavaScript } from "./javascript.ts";
import type { Entry } from "./javascript.ts";
import { definitionsIn, withoutVars } from "./vars.ts";
import { equal, integer, length, moveClaim, part, place, same, upTo } from "./claims.ts";
import { hasLetters, isLetter, isTimeOver, itemsOf, run } from "./core.ts";
import type { Claim, Count, Relation, Term, Value } from "./core.ts";
import { alone } from "./groups.ts";
import type { Layout } from "./groups.ts";
import { bind, isMadeType, namesIn, scopeOf, scopes, without } from "./meaning.ts";
import type { Conditions, Definition, Scope } from "./meaning.ts";
import { callsIn } from "./loops.ts";
import { mainName } from "./translate.ts";
import { notConfirmed, tooLong } from "./prove.ts";
import type { Proof } from "./prove.ts";

const atom = (value: Value): Atom => {
  if (typeof value === "bigint") return { kind: "integer", value };
  return isLetter(value)
    ? { kind: "char", value: value.letter }
    : { kind: "tuple", items: value.map(atom) };
};
export const valueText = (value: Value): string => {
  if (typeof value === "bigint") return String(value);
  if (isLetter(value)) return charText(value.letter);
  const letters = value.flatMap((item) => (isLetter(item) ? item.letter : []));
  if (value.length > 0 && letters.length === value.length) return stringText(letters);
  const [only] = value;
  return value.length === 1 && only !== undefined
    ? `(${valueText(only)},)`
    : `(${value.map(valueText).join(", ")})`;
};

/** Only the program's definitions, with another main expression after them. */
function withMain(program: Expression, main: Expression, defined: Scope): Expression {
  if (program.kind === "exists") return { ...program, body: withMain(program.body, main, defined) };
  // A program may end with a definition.
  if (program.kind === "equal")
    return withMain({ kind: "sequence", first: program, second: program.left }, main, defined);
  if (program.kind !== "sequence") return main;
  const { first, second } = program;
  if (first.kind !== "equal" || first.left.kind !== "variable" || !defined.has(first.left.name))
    return withMain(second, main, defined);
  // Only the first match of a name defines it.
  return { ...program, second: withMain(second, main, without(defined, first.left.name)) };
}
/**
 * Whether this needs a name that gets its value in a part of the program that `withMain` leaves out:
 * `limit` in `limit := double(5); f(n: int): int := n + limit`, or what is defined after a `var`. Then
 * a run without that part gets stuck, and says nothing about the program.
 */
function needsMore(program: Expression, main: Expression, defined: Scope): boolean {
  const names = new Set<string>();
  const values = new Map<string, Expression>();
  let rest = program;
  for (;;) {
    if (rest.kind === "exists") {
      names.add(rest.name);
      rest = rest.body;
      continue;
    }
    const first = rest.kind === "sequence" ? rest.first : rest;
    if (first.kind === "equal" && first.left.kind === "variable") {
      const { name } = first.left;
      if (defined.has(name) && !values.has(name)) values.set(name, first.right);
    }
    if (rest.kind !== "sequence") break;
    rest = rest.second;
  }
  const reached = new Set(freeVariables(main));
  for (const name of reached) {
    const value = values.get(name);
    if (value === undefined && names.has(name)) return true;
    if (value !== undefined) for (const each of freeVariables(value)) reached.add(each);
  }
  return false;
}
/** The program as it is written, or without its vars where only that has the functions that are called. */
function programWith(program: Expression, main: Expression): Expression {
  const functions = definitionsIn(program);
  const isThere = [...freeVariables(main)].every((name) => functions.has(name));
  const isHidden = hasVar(program);
  return isThere && !isHidden ? program : withoutVars(program);
}
/** Whether the program itself declares a var, and not only a function. */
function hasVar(program: Expression): boolean {
  if (program.kind === "exists") return hasVar(program.body);
  return program.kind === "var" || (program.kind === "sequence" && hasVar(program.second));
}
/** A run of this instead of the program's own main expression. */
function runInstead(
  source: string,
  main: Expression,
  defined: Scope,
  steps: number,
  time: number,
): Run & Counted {
  const program = programWith(parse(source), main);
  return needsMore(program, main, defined)
    ? { stopped: needsTheRest, steps: 0 }
    : runInTime(withMain(program, main, defined), steps, time);
}
type Counted = { readonly steps: number };
export type Run = { readonly answers: readonly string[] } | { readonly stopped: string };
const packed = (atoms: readonly Atom[]): Atom => {
  const [only] = atoms;
  return atoms.length === 1 && only !== undefined ? only : { kind: "tuple", items: atoms };
};
const applied = (callee: Atom, atoms: readonly Atom[]): Expression => ({
  kind: "apply",
  callee,
  argument: packed(atoms),
});
/** `name[args]`, or for a function run backwards `exists a { r = name[a]; a }`. */
function callOf({ name, backwards }: Called, args: readonly Value[]): Expression {
  const apply = (callee: string, atoms: readonly Atom[]) =>
    applied({ kind: "variable", name: callee }, atoms);
  const given = args.map(atom);
  if (backwards === undefined) return apply(name, given);
  const unknown: Atom[] = [];
  const names: string[] = [];
  let next = 0;
  const places = backwards.known.map((known, at): Atom => {
    const value = known ? given[next++] : undefined;
    if (value !== undefined) return value;
    const variable: Atom = { kind: "variable", name: `'u${at}` };
    unknown.push(variable);
    names.push(variable.name);
    return variable;
  });
  const result = places.at(-1) ?? packed([]);
  const call: Expression = {
    kind: "sequence",
    first: { kind: "equal", left: result, right: apply(backwards.of, places.slice(0, -1)) },
    second: packed(unknown),
  };
  return names.reduceRight<Expression>(
    (body, each) => ({ kind: "exists", name: each, body }),
    call,
  );
}
type Called = Pick<Definition, "name" | "lambda" | "backwards">;
const slice = 100;
const mostTime = 2_000;
/** A program is run once, so it may take longer than a call that is only tried. */
export const timeOfProgram = 20_000;
/** What the Machine gives for a call on these values, if it ends in time. */
export function machineRun(
  source: string,
  definition: Called,
  args: readonly Value[],
  steps = 10_000,
  time = definition.name === mainName ? timeOfProgram : mostTime,
): Run & Counted {
  return definition.name === mainName
    ? runInTime(parse(source), steps, time)
    : runInstead(source, callOf(definition, args), scopeWith(definition), steps, time);
}
/** The Machine can't go deeper, which says nothing about the program. */
export const nestedTooDeep = "nested too deep";
/** A call can't be run on its own, which says nothing about it either. */
export const needsTheRest = "a name gets its value in the rest of the program";
/** Whether a run was given up, so that it doesn't show how the call comes out. */
export const isGivenUp = (run: Run): boolean =>
  "stopped" in run && ["limited", nestedTooDeep, needsTheRest].includes(run.stopped);
function runInTime(main: Expression, steps: number, time: number): Run & Counted {
  const machine = new Machine(main);
  const began = performance.now();
  for (let done = 0; ;) {
    const { status, answers, events, snapshot } = machine.run(Math.min(slice, steps - done));
    done += events.length;
    if (status === "complete")
      return { answers: answers.map((answer) => answer.text), steps: done };
    if (snapshot.branches.some(({ diagnostic }) => diagnostic === DEPTH_LIMIT_MESSAGE))
      return { stopped: nestedTooDeep, steps: done };
    // A few steps can take very long: values may double in size at each call.
    const isOver = done >= steps || performance.now() - began > time;
    if (status !== "limited" || isOver) return { stopped: status, steps: done };
  }
}
/**
 * What contradicts that the program is proved: run as it is written, it gets stuck, or the run without
 * tests has other answers. The proof is of a translated program, and the translation isn't proved. A
 * run that is given up says nothing.
 */
export function contradictionIn(source: string, fast?: Run): string | null {
  const { steps: _, ...written } = runInTime(parse(source), 20_000, mostTime);
  if ("stopped" in written)
    return isGivenUp(written) ? null : "the program gets stuck on the Machine";
  if (fast === undefined || "stopped" in fast) return null;
  const textOf = (answers: readonly string[]) =>
    answers.join(" | ").replaceAll(/<function [^>]*>/g, "<function>");
  const [expected, found] = [textOf(written.answers), textOf(fast.answers)];
  return expected === found
    ? null
    : `the Machine gives ${expected || "no answer"}, and not ${found}`;
}
/**
 * Whether the types of the parameters may reject these values: the Machine finds that they do, or
 * doesn't get to an end. Only a call that the types are known to accept can be called wrong.
 */
export function mayBeRejected(
  source: string,
  definition: Definition,
  args: readonly Value[],
  steps = 10_000,
  time = mostTime,
): boolean {
  if (definition.types === undefined) return false;
  const { lambda } = definition.types;
  const call = applied(lambda, args.map(atom));
  const run = runInstead(source, call, scopeOf(lambda), steps, time);
  return "answers" in run ? run.answers.length === 0 : isGivenUp(run);
}
/** The definitions that a call needs: the function's own, and itself. */
const scopeWith = ({ lambda, backwards }: Called): Scope => {
  const scope = scopeOf(lambda);
  return backwards === undefined || scope.has(backwards.of)
    ? scope
    : bind(scope, backwards.of, { kind: "closure", lambda, scope });
};
/** What the core evaluator gives for the same call. */
export function coreRun(
  { code, layout }: Pick<Proof, "code" | "layout">,
  args: readonly Value[],
  budget = 200,
): Run & { readonly results: readonly Value[] } {
  if (layout === undefined) return { stopped: "without code", results: [] };
  const result = run(budget, code, rowFor(layout, args));
  if ("stopped" in result) return { ...result, results: [] };
  const results = result.rows.map((each) => each.at(-1) ?? 0n);
  return { answers: results.map(valueText), results };
}

/** The same for a relation that is one of the program's types. */
function relationRun(code: readonly Relation[], name: string, args: readonly Value[]): Run {
  const at = code.findIndex(({ tests }) => tests?.has(name) === true);
  const layout = code[at]?.tests?.get(name);
  if (layout === undefined) throw new Error(`${name} is not a type here.`);
  const result = run(200, code.slice(at), rowFor(layout, args));
  if ("stopped" in result) return result;
  return { answers: result.rows.map((row) => valueText(row.at(-1) ?? 0n)) };
}
function rowFor({ tag, inputs, width }: Layout, args: readonly Value[]): readonly (Value | null)[] {
  const padding = Array.from({ length: width - inputs }, () => 0n);
  return [...(tag === null ? [] : [BigInt(tag)]), ...args, ...padding, null];
}

const integerOf = (value: Value): bigint => (typeof value === "bigint" ? value : 0n);
const sizeOf = (value: Value): bigint =>
  itemsOf(value).reduce<bigint>((sum, each) => sum + sizeOf(each), 1n);
/** The meaning of a promise's term, as `eval` in Facts.v. */
function evaluate(term: Term, places: readonly Value[]): Value {
  switch (term.kind) {
    case "place":
      return places[term.place] ?? 0n;
    case "constant":
      return term.value;
    case "letter":
      return term.letter;
    case "tuple":
      return term.items.map((item) => evaluate(item, places));
    case "part": {
      const items = itemsOf(evaluate(term.tuple, places));
      const index = integerOf(evaluate(term.index, places));
      return items[Number(index)] ?? 0n;
    }
    case "length":
      return BigInt(itemsOf(evaluate(term.of, places)).length);
    case "join": {
      const sides = [evaluate(term.left, places), evaluate(term.right, places)];
      return sides.flatMap(itemsOf);
    }
    case "size":
      return sizeOf(evaluate(term.of, places));
    case "rest":
      return itemsOf(evaluate(term.of, places)).slice(1);
    case "arithmetic": {
      const left = integerOf(evaluate(term.left, places));
      const right = integerOf(evaluate(term.right, places));
      if (term.operator === "+") return left + right;
      return term.operator === "-" ? left - right : left * right;
    }
    case "result":
      throw new Error("A promise cannot speak of a call.");
  }
}
type Accepted = (by: string, args: readonly Value[]) => boolean;
/** The definition of a type. One that is made while another function runs has no scope in the program. */
const definitionOf = ({ lambda }: Definition, by: string) => {
  const type = scopes.get(lambda)?.get(by);
  return typeof type === "object" && type.kind === "definition" ? type : undefined;
};
/**
 * Whether `acceptedIn` can run what a claim mentions. A type without a name of its own has to be proved for
 * that. If it isn't, only the Machine can tell what it accepts, as part of the types of a whole call.
 */
export const canTell = (definition: Definition, code: readonly Relation[], claim: Claim): boolean =>
  [...namesIn([claim])].every(
    (by) =>
      definitionOf(definition, by) !== undefined ||
      code.some(({ tests }) => tests?.has(by) === true),
  );
/**
 * What the program's own types accept, by running them on the Machine. One
 * without a name, such as `list[int]`, can only run as a relation of `code`.
 * With `quickly`, all of them run in that way.
 */
export function acceptedIn(
  source: string,
  definition: Definition,
  code: readonly Relation[],
  quickly = false,
): Accepted {
  const known = new Map<string, boolean>();
  return (by, args) => {
    const call = `${by}[${args.map(valueText).join(", ")}]`;
    const before = known.get(call);
    if (before !== undefined) return before;
    const type = definitionOf(definition, by);
    const isRelation = quickly && code.some(({ tests }) => tests?.has(by) === true);
    const isNamed = !isRelation && type !== undefined;
    const run = isNamed ? machineRun(source, type, args) : relationRun(code, by, args);
    const accepts = "answers" in run && run.answers.length > 0;
    known.set(call, accepts);
    return accepts;
  };
}
export function holds(claim: Claim, places: readonly Value[], accepted: Accepted): boolean {
  switch (claim.kind) {
    case "integer":
      return (typeof evaluate(claim.of, places) === "bigint") === claim.truth;
    case "character":
      return isLetter(evaluate(claim.of, places)) === claim.truth;
    case "at most":
      return (
        integerOf(evaluate(claim.left, places)) <= integerOf(evaluate(claim.right, places)) ===
        claim.truth
      );
    case "equal":
      return (
        (valueText(evaluate(claim.left, places)) === valueText(evaluate(claim.right, places))) ===
        claim.truth
      );
    case "each": {
      const items = itemsOf(evaluate(claim.of, places));
      return items.every((item) => holds(claim.item, [item, ...places], accepted)) === claim.truth;
    }
    case "accepted":
      return (
        accepted(
          claim.by,
          claim.args.map((arg) => evaluate(arg, places)),
        ) === claim.truth
      );
    case "answers":
      throw new Error("A promise cannot speak of a call.");
  }
}

/** Small values, integers first. */
const samples: readonly Value[] = [
  0n,
  1n,
  -1n,
  2n,
  3n,
  5n,
  -4n,
  [],
  [1n],
  [1n, []],
  [1n, [2n, []]],
  [3n, 4n],
  [[], 7n],
  [1n, 2n, 3n],
  [5n, 0n, 2n],
  // What a loop over lists goes through.
  [[1n, []]],
  [[1n, [2n, []]], []],
];
const [a, b] = [{ letter: "a" }, { letter: "b" }];
/** More of them where there are characters. */
const lettered: readonly Value[] = [a, [a], [a, b], [b, a, a], [[a, b], 1n], [a, 1n], ...samples];
const samplesNow = (): readonly Value[] => (hasLetters() ? lettered : samples);
const few: readonly Value[] = [0n, 1n, 2n, 3n];
/** What a type accepts is known for its layout, whatever is added to it. */
const accepted = new WeakMap<Layout, readonly Value[]>();
const layouts = new WeakMap<Relation, Layout>();
/** The layout of a function that is proved to give back what it is given, as a type does. */
function typeLayout(relation: Relation): Layout | null {
  const { name, promises } = relation;
  const [first] = promises;
  if (first === undefined || /[.+]/.test(name)) return null;
  const inputs = first.inputs.length - 1;
  const asked = place(isMadeType(name) ? 0 : inputs - 1);
  const givesBack = promises.some(
    ({ count, gives }) =>
      count === "decides" && gives.some((claim) => same(claim, equal(place(inputs), asked))),
  );
  if (inputs === 0 || !givesBack) return null;
  const layout = layouts.get(relation) ?? alone({ name, inputs, body: relation.body });
  layouts.set(relation, layout);
  return layout;
}
const mostAccepted = 12;
/** How many times a type is run to find them. */
const mostTries = 3_000;
/** Fewer in each round, so that some have others inside them. */
const mostInRound = 5;
/**
 * Values that a type of the program accepts. They are grown from small ones,
 * since the parts of such a value are often accepted too. `inner` are values of
 * the types before it, as a record may hold a list of other records.
 */
function acceptedBy(
  code: readonly Relation[],
  layout: Layout,
  isMade: boolean,
  inner: readonly Value[],
): readonly Value[] {
  let triesLeft = mostTries;
  /**
   * With any small integers before it, as in `sorted_from[low, xs]`, or after
   * it for a type that is made, such as `vec<n, int>`.
   */
  const isAccepted = (value: Value): boolean => {
    for (const row of rowsOf(few, layout.inputs - 1)) {
      if (triesLeft-- <= 0) return false;
      const args = isMade ? [value, ...row] : [...row, value];
      const result = run(100, code, rowFor(layout, args));
      if ("rows" in result && result.rows.length > 0) return true;
    }
    return false;
  };
  const found: Value[] = [];
  let parts: readonly Value[] = [
    0n,
    ...inner,
    ...(hasLetters() ? [a, b] : []),
    1n,
    2n,
    [],
    [0n, 1n],
    [1n, 0n],
  ];
  let lengths: readonly number[] = [1, 2, 3];
  const tried = new Set<string>();
  for (let round = 0; round < 3 && found.length < mostAccepted; round++) {
    triesLeft = mostTries;
    const candidates = [...parts, ...lengths.flatMap((length) => [...rowsOf(parts, length)])];
    const next: Value[] = [];
    for (const value of candidates) {
      if (next.length >= mostInRound || found.length + next.length >= mostAccepted) break;
      const text = valueText(value);
      if (tried.has(text)) continue;
      tried.add(text);
      if (layout.inputs <= 3 && isAccepted(value)) next.push(value);
    }
    found.push(...next);
    // A list of children is not accepted itself, but a node with it may be.
    const newest = next.slice(-3);
    // The next ones are likely to have the same length.
    const seen = newest.flatMap((value) => itemsOf(value).length);
    lengths = [...new Set([...seen.filter((length) => length > 0), 1, 2, 3])];
    parts = [...newest.reverse(), newest.slice(0, 1), newest.slice(0, 2), ...parts];
  }
  return found;
}
/** How many of the types before it a type may have inside. */
const mostInner = 3;
/** The first and the last tuple that was found and isn't empty. */
function shortAndLong(values: readonly Value[]): readonly Value[] {
  const tuples = values.filter((value) => itemsOf(value).length > 0);
  return [...new Set([...tuples.slice(0, 1), ...tuples.slice(-1)])];
}
/** Small values, and some that each of the program's own types accepts. */
export function samplesFor(code: readonly Relation[]): readonly Value[] {
  const typesOf = (relation: Relation): readonly (readonly [string, Layout])[] => {
    if (relation.tests !== undefined) return [...relation.tests];
    const layout = typeLayout(relation);
    return layout === null ? [] : [[relation.name, layout]];
  };
  const typed: (readonly Value[])[] = [];
  // The newest type comes first here, but is looked at last.
  for (const [at, relation] of [...code.entries()].reverse()) {
    const inner = typed.slice(0, mostInner).flatMap(shortAndLong);
    const found = typesOf(relation)
      .filter(([name]) => !name.includes("."))
      .map(([name, layout]) => {
        const values =
          accepted.get(layout) ?? acceptedBy(code.slice(at), layout, isMadeType(name), inner);
        // Values that were not asked about for want of time may be accepted later.
        if (!isTimeOver()) accepted.set(layout, values);
        return values;
      });
    typed.unshift(...found);
  }
  // One of each in turn, so that no type has to wait for another.
  const mixed = Array.from({ length: mostAccepted }, (_, at) => [
    ...typed.flatMap((values) => {
      const [value] = [...values].reverse().slice(at, at + 1);
      // A tuple of them too, as that is what a loop goes through.
      return value === undefined ? [] : at < 3 ? [value, [value]] : [value];
    }),
    ...samplesNow().slice(at, at + 1),
  ]).flat();
  const seen = new Set<string>();
  return [...mixed, ...samplesNow()].filter((value) => {
    const text = valueText(value);
    return !seen.has(text) && seen.add(text);
  });
}
/** Every row with a value of each list, those made of early values first. */
export function* rowsFrom(lists: readonly (readonly Value[])[]): Generator<readonly Value[]> {
  /** Rows whose positions add up to `total`. */
  function* rows(from: number, total: number): Generator<readonly Value[]> {
    const values = lists[from];
    if (values === undefined) {
      if (total === 0) yield [];
      return;
    }
    for (const [at, first] of values.entries())
      if (at <= total) for (const rest of rows(from + 1, total - at)) yield [first, ...rest];
  }
  const most = lists.reduce((sum, values) => sum + values.length - 1, 0);
  for (let total = 0; total <= most; total++) yield* rows(0, total);
}
export const rowsOf = (values: readonly Value[], length: number): Generator<readonly Value[]> =>
  rowsFrom(Array.from({ length }, () => values));
/** How many values are made for one argument, before its types reject some. */
const mostShaped = 300;
const longestShaped = 10;
const firstRows = (lists: readonly (readonly Value[])[]): readonly (readonly Value[])[] => {
  const found: (readonly Value[])[] = [];
  for (const row of rowsFrom(lists)) {
    if (found.length >= mostShaped) break;
    found.push(row);
  }
  return found;
};
/** Small integers, and those at the limits that the claims give, or null if it may be no integer. */
function numbersIn(of: Term, needs: Conditions): readonly bigint[] | null {
  const limits = needs.flatMap((claim) => {
    if (claim.kind !== "at most" || !claim.truth) return [];
    const { left, right } = claim;
    if (right.kind === "constant" && same(left, of)) return [{ value: right.value, isMost: true }];
    if (left.kind === "constant" && same(right, of)) return [{ value: left.value, isMost: false }];
    return [];
  });
  if (limits.length === 0 && !needs.some((claim) => same(claim, integer(of)))) return null;
  const near = limits.flatMap(({ value, isMost }) => [value, value + (isMost ? -1n : 1n)]);
  return [...new Set([0n, 1n, ...near, 2n, -1n, 3n])].filter((number) =>
    limits.every(({ value, isMost }) => (isMost ? number <= value : value <= number)),
  );
}
/**
 * Values of the form that the claims give a term: a number in a range, a tuple of a
 * known length, or a short list of items of one form. It is null if they give none.
 */
function shaped(of: Term, needs: Conditions): readonly Value[] | null {
  const numbers = numbersIn(of, needs);
  if (numbers !== null) return numbers;
  const lengths = needs.flatMap((claim) =>
    claim.kind === "equal" &&
    claim.truth &&
    same(claim.left, length(of)) &&
    claim.right.kind === "constant"
      ? [Number(claim.right.value)]
      : [],
  );
  const [size] = lengths;
  if (size !== undefined && size > 0 && size <= longestShaped)
    return firstRows(upTo(size).map((at) => shaped(part(of, at), needs) ?? samples.slice(0, 7)));
  const ofItems = needs.flatMap((claim) =>
    claim.kind === "each" && claim.truth && same(claim.of, of) ? [claim.item] : [],
  );
  const items = ofItems.length === 0 ? null : shaped(place(0), ofItems);
  return items === null ? null : [[], ...firstRows([items]), ...firstRows([items, items])];
}
/** The value of a term, if the claims say all of it: `t[0] = 1`, `length of t = 1`. */
function spelledOut(of: Term, claims: Conditions): Value | null {
  const constantFor = (term: Term): bigint | null => {
    for (const claim of claims) {
      if (claim.kind !== "equal" || !claim.truth) continue;
      const { left, right } = claim;
      if (right.kind === "constant" && same(left, term)) return right.value;
      if (left.kind === "constant" && same(right, term)) return left.value;
    }
    return null;
  };
  const number = constantFor(of);
  if (number !== null) return number;
  const size = constantFor(length(of));
  if (size === null || size > longestShaped) return null;
  const items = upTo(Number(size)).flatMap((at) => {
    const item = spelledOut(part(of, at), claims);
    return item === null ? [] : [item];
  });
  return items.length === Number(size) ? items : null;
}
const mostSmallest = 4;
/** One of each list in turn, and each value once. */
function inTurn(some: readonly Value[], others: readonly Value[]): readonly Value[] {
  const seen = new Set<string>();
  return upTo(Math.max(some.length, others.length))
    .flatMap((at) => [...some.slice(at, at + 1), ...others.slice(at, at + 1)])
    .filter((value) => !seen.has(valueText(value)) && seen.add(valueText(value)));
}
/**
 * Values for each argument. One that its type rejects, whatever the others are,
 * would only be in the way. First comes one that `near` spells out.
 */
export function samplesForEach(
  { arity, accepts }: Definition,
  code: readonly Relation[],
  accepted: Accepted,
  near: Conditions = [],
): readonly (readonly Value[])[] {
  const values = samplesFor(code);
  return Array.from({ length: arity }, (_, at) => {
    const own = accepts.map((needs) =>
      needs.flatMap((claim) => moveClaim(claim, (to) => (to === at ? place(0) : null)) ?? []),
    );
    const made = own.flatMap((needs) => shaped(place(0), needs) ?? []);
    const isAccepted = (value: Value) =>
      own.some((needs) => needs.every((claim) => holds(claim, [value], accepted)));
    const likely = spelledOut(place(at), near);
    const all = inTurn(values.filter(isAccepted), made.filter(isAccepted));
    // Much goes wrong for the smallest already, such as (), and then that is the call to show.
    const lengthOf = (value: Value): number => valueText(value).length;
    const smallest = [...all].sort((one, other) => lengthOf(one) - lengthOf(other));
    const others = inTurn(smallest.slice(0, mostSmallest), all);
    return likely === null || !isAccepted(likely) ? others : inTurn([likely], others);
  });
}

/** What came out of running a proved function. */
export interface Comparison {
  readonly runs: number;
  readonly problems: readonly string[];
  /** Calls that the Machine did not finish, though they are proved to end. */
  readonly unfinished: readonly string[];
  /** The calls that ran as JavaScript too. */
  readonly compiled?: number;
}
function isCount(answers: number, count: Count): boolean {
  switch (count) {
    case "never":
      return answers === 0;
    case "succeeds":
      return answers === 1;
    case "decides":
      return answers <= 1;
    case "iterates":
      return true;
  }
}
/** How many rows of arguments to look at for each that is wanted. */
const rowsForEach = 20;
/** Run a proved function on small arguments, and say what differs. */
export function compare(source: string, proof: Proof, most = 200): Comparison {
  const problems: string[] = [];
  const unfinished: string[] = [];
  let runs = 0;
  let tried = 0;
  const { outcome, name, definition } = proof;
  if (outcome.kind === "unsupported" && outcome.what === notConfirmed)
    problems.push(`${name}: ${notConfirmed}`);
  if (outcome.kind !== "proved" || definition === undefined) return { runs, problems, unfinished };
  // A function argument cannot be sampled as data.
  if (definition.assumed.length > 0 || definition.special !== undefined)
    return { runs, problems, unfinished };
  const accepted = acceptedIn(source, definition, proof.code);
  for (const args of rowsOf(samplesFor(proof.code), definition.arity)) {
    if (runs >= (name === mainName ? 1 : most) || tried++ >= most * rowsForEach) break;
    const fitting = outcome.cases.filter(({ needs }) =>
      needs.every((claim) => holds(claim, args, accepted)),
    );
    const fits = fitting.length > 0;
    const isEnough = outcome.enough.some(({ needs }) =>
      needs.every((claim) => holds(claim, args, accepted)),
    );
    const call = `${name}[${args.map(valueText).join(", ")}]`;
    if (!fits && !mayBeRejected(source, definition, args))
      problems.push(`${call}: accepted, though its types were not read so`);
    runs++;
    const { steps: _, ...machine } = machineRun(source, definition, args);
    if (isGivenUp(machine)) {
      // It may just be slow, so this is not a difference yet.
      unfinished.push(call);
      if (unfinished.length === 3) break;
      continue;
    }
    const { results, ...core } = coreRun(proof, args);
    // The core can run out of stack where the Machine doesn't.
    if ("stopped" in core && core.stopped === "TooDeep") {
      unfinished.push(call);
      if (unfinished.length === 3) break;
      continue;
    }
    if (JSON.stringify(machine) !== JSON.stringify(core))
      problems.push(`${call}: Machine ${JSON.stringify(machine)}, core ${JSON.stringify(core)}`);
    if (!("answers" in machine)) {
      problems.push(`${call}: the Machine is ${machine.stopped}`);
      continue;
    }
    const found = machine.answers.length;
    // Each case that the call fits says something of it.
    const wrong = (fits ? fitting.map(({ count }) => count) : (["never"] as const)).filter(
      (count) => !isCount(found, count),
    );
    if (isEnough && found === 0) problems.push(`${call}: no answer, though one is promised`);
    for (const count of wrong) problems.push(`${call}: ${found} answers, promised ${count}`);
    for (const each of results) {
      const places = [...args, each];
      const all = fitting.flatMap(({ gives, found }) => [...gives, ...found]);
      if (!all.every((claim) => holds(claim, places, accepted)))
        problems.push(`${call}: a promised fact fails for ${valueText(each)}`);
    }
  }
  return { runs, problems, unfinished };
}

/**
 * Where the core has answers for a call and the Machine has others, or is stuck. It is asked of what isn't
 * proved too, as it is the translation that is wrong then, and a proof would be false. What calls a function
 * that isn't covered is left out, as another body stands for that one.
 */
export function mistranslated(source: string, proof: Proof, most = 30): readonly string[] {
  const { name, definition, code, layout, outcome } = proof;
  if (definition === undefined || layout === undefined) return [];
  if (outcome.kind === "unsupported" && outcome.what !== tooLong) return [];
  const reached = new Set(code.slice(0, 1).map((relation) => relation.name));
  for (const each of reached) {
    const relation = code.find((other) => other.name === each);
    if (relation === undefined) return [];
    if (relation.body.kind === "no" && relation.promises.length === 0) return [];
    for (const callee of callsIn(relation.body)) reached.add(callee);
  }
  if (definition.assumed.length > 0 || definition.special !== undefined) return [];
  const problems: string[] = [];
  let calls = name === mainName ? 1 : most;
  for (const args of rowsOf(samplesFor(code), definition.arity)) {
    if (calls-- <= 0) break;
    const core = coreRun(proof, args);
    if ("stopped" in core) continue;
    const { steps: _, ...machine } = machineRun(source, definition, args);
    if (isGivenUp(machine)) continue;
    const expected = "answers" in machine ? machine.answers.join(" | ") : machine.stopped;
    if (expected !== core.answers.join(" | ") || !("answers" in machine))
      problems.push(
        `${name}[${args.map(valueText).join(", ")}]: Machine ${expected}, core ${core.answers.join(" | ")}`,
      );
  }
  return problems;
}

/** The names of the functions that are proved as they are written, for every call. */
const provedIn = (proofs: readonly Proof[]): ReadonlySet<string> =>
  new Set(
    proofs
      .filter(
        ({ outcome, definition }) => outcome.kind === "proved" && definition?.special === undefined,
      )
      .map(({ name }) => name),
  );
/**
 * A proved program without the tests that the proofs make needless. With `isThorough` it is first
 * proved once more, to find out which calls `f[x]` need no tests either.
 * Each function in `entries` is there in the version that tests its parameters.
 */
function untestedProgram(
  source: string,
  proofs: readonly Proof[],
  isThorough: boolean,
  entries: readonly string[] = [],
): { readonly program: Expression; readonly proved: ReadonlySet<string> } {
  const program = withoutVars(parse(source));
  const accepted = isThorough ? acceptedCalls(program) : undefined;
  const proved = provedIn(proofs);
  return { program: withoutTests(program, proved, accepted, entries), proved };
}
/** The answers of a proved program, by a run without needless tests on the Machine. */
export function runUntested(
  source: string,
  proofs: readonly Proof[],
  seconds: number,
  isThorough: boolean,
): Run & Counted {
  const { program } = untestedProgram(source, proofs, isThorough);
  return runInTime(program, Infinity, seconds * 1000);
}
/** The same as JavaScript, if that can be made, or else on the Machine. */
export function runFast(
  source: string,
  proofs: readonly Proof[],
  seconds: number,
  isThorough: boolean,
): Run & { readonly how: string } {
  const { program, proved } = untestedProgram(source, proofs, isThorough);
  const began = performance.now();
  const asCode = runAsJavaScript(program, proved, seconds * 1000);
  const took = Math.round(performance.now() - began);
  if (!("uncompiled" in asCode)) return { ...asCode, how: `as JavaScript, in ${took} ms` };
  const { steps, ...run } = runInTime(program, Infinity, seconds * 1000);
  return { ...run, how: `in ${steps} steps, as there is no JavaScript for ${asCode.uncompiled}` };
}
/** A module with the proved functions of a proved program, but for those that take functions. */
export function moduleFor(source: string, proofs: readonly Proof[], isThorough: boolean): string {
  const isOwn = ({ name }: Proof): boolean => /^[A-Za-z_]\w*$/.test(name);
  const entries = proofs.flatMap((proof): readonly Entry[] => {
    const { name, outcome, definition } = proof;
    const isLeftOut =
      !isOwn(proof) ||
      outcome.kind !== "proved" ||
      definition === undefined ||
      definition.special !== undefined ||
      definition.assumed.length > 0;
    if (isLeftOut) return [];
    const isSingle = definition.count !== "iterates";
    return [{ name, version: `${name}'asked`, arity: definition.arity, isSingle }];
  });
  const names = entries.map(({ name }) => name);
  const { program, proved } = untestedProgram(source, proofs, isThorough, names);
  return moduleOf(program, proved, entries);
}
/**
 * Run the proved functions on small arguments once more without the tests that their proofs make
 * needless, as `f[x]` and, where that has one answer, as `f(x)`. Say where an answer differs.
 * With `isThorough`, also without those of the calls `f[x]` that always give f what it accepts.
 */
export function compareUntested(
  source: string,
  proofs: readonly Proof[],
  most = 30,
  isThorough = false,
): Comparison {
  const problems: string[] = [];
  const unfinished: string[] = [];
  let runs = 0;
  let compiledRuns = 0;
  const written = proofs.filter(({ definition }) => definition?.special === undefined);
  const proved = provedIn(proofs);
  const program = parse(source);
  const varless = withoutVars(program);
  const isAllProved = proofs.every(({ outcome }) => outcome.kind === "proved");
  const needless = isThorough && isAllProved ? acceptedCalls(varless) : undefined;
  for (const proof of written) {
    const { name, definition } = proof;
    if (!proved.has(name) || definition === undefined || definition.assumed.length > 0) continue;
    const programFor = (
      args: readonly Value[],
      isSure: boolean,
      program: Expression,
    ): Expression => {
      if (name === mainName) return program;
      const call = callOf(definition, args);
      const main: Expression = isSure ? { kind: "check", effect: "succeeds", body: call } : call;
      return withMain(program, main, scopeWith(definition));
    };
    const accepted = acceptedIn(source, definition, proof.code, true);
    let tried = 0;
    let own = 0;
    for (const args of rowsFrom(samplesForEach(definition, proof.code, accepted))) {
      if (own >= (name === mainName ? 1 : most) || tried++ >= most * rowsForEach) break;
      const { steps: _, ...before } = runInTime(programFor(args, false, program), 10_000, mostTime);
      if (isGivenUp(before)) continue;
      own++;
      runs++;
      // A rejected argument fails, so only a call with an answer says something of `f(x)`.
      const ways = "answers" in before && before.answers.length === 1 ? [false, true] : [false];
      for (const isSure of ways) {
        const untested = withoutTests(programFor(args, isSure, varless), proved, needless);
        const { steps: __, ...after } = runInTime(untested, 10_000, mostTime);
        const call = `${name}${isSure ? "(" : "["}${args.map(valueText).join(", ")}${isSure ? ")" : "]"}`;
        if (isGivenUp(after)) unfinished.push(call);
        else if (JSON.stringify(before) !== JSON.stringify(after))
          problems.push(
            `${call}: ${JSON.stringify(before)}, but ${JSON.stringify(after)} without its tests`,
          );
        const asCode = runAsJavaScript(untested, proved, 10 * mostTime);
        if ("uncompiled" in asCode) continue;
        compiledRuns++;
        const withoutNames = JSON.stringify(before).replaceAll(/<function [^>]*>/g, "<function>");
        if (withoutNames !== JSON.stringify(asCode))
          problems.push(
            `${call}: ${JSON.stringify(before)}, but ${JSON.stringify(asCode)} as JavaScript`,
          );
      }
    }
  }
  return { runs, problems, unfinished, compiled: compiledRuns };
}
