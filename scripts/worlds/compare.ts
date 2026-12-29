// Compare a proved function with the Machine. The theorem speaks of the core
// program, so the translation into it has to be tested.
import { Machine } from "../../src/index.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { parse } from "../../src/index.ts";
import { run } from "./core.ts";
import type { Claim, Term, Value } from "./core.ts";
import { bind, scopeOf, without } from "./meaning.ts";
import type { Definition, Scope } from "./meaning.ts";
import { mainName } from "./translate.ts";
import type { Proof } from "./prove.ts";

const atom = (value: Value): Atom =>
  typeof value === "bigint"
    ? { kind: "integer", value }
    : { kind: "tuple", items: value.map(atom) };
export const valueText = (value: Value): string => {
  if (typeof value === "bigint") return String(value);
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
type Counted = { readonly steps: number };
export type Run = { readonly answers: readonly string[] } | { readonly stopped: string };
/** `name[args]`, or for a function run backwards `exists a { r = name[a]; a }`. */
function callOf({ name, backwards }: Called, args: readonly Value[]): Expression {
  const packed = (atoms: readonly Atom[]): Atom => {
    const [only] = atoms;
    return atoms.length === 1 && only !== undefined ? only : { kind: "tuple", items: atoms };
  };
  const apply = (callee: string, atoms: readonly Atom[]): Expression => ({
    kind: "apply",
    callee: { kind: "variable", name: callee },
    argument: packed(atoms),
  });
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
/** What the Machine gives for a call on these values, if it ends in time. */
export function machineRun(
  source: string,
  definition: Called,
  args: readonly Value[],
  steps = 10_000,
): Run & Counted {
  const program = parse(source);
  const main =
    definition.name === mainName
      ? program
      : withMain(program, callOf(definition, args), scopeWith(definition));
  const machine = new Machine(main);
  const began = performance.now();
  for (let done = 0; ;) {
    const { status, answers, events } = machine.run(Math.min(slice, steps - done));
    done += events.length;
    if (status === "complete")
      return { answers: answers.map((answer) => answer.text), steps: done };
    // A few steps can take very long: values may double in size at each call.
    const isOver = done >= steps || performance.now() - began > mostTime;
    if (status !== "limited" || isOver) return { stopped: status, steps: done };
  }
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
  { code, layout }: Proof,
  args: readonly Value[],
  budget = 200,
): Run & { readonly results: readonly Value[] } {
  if (layout === undefined) return { stopped: "without code", results: [] };
  const { tag, inputs, width } = layout;
  const padding = Array.from({ length: width - inputs }, () => 0n);
  const row = [...(tag === null ? [] : [BigInt(tag)]), ...args, ...padding, null];
  const result = run(budget, code, row);
  if ("stopped" in result) return { ...result, results: [] };
  const results = result.rows.map((each) => each.at(-1) ?? 0n);
  return { answers: results.map(valueText), results };
}

const integerOf = (value: Value): bigint => (typeof value === "bigint" ? value : 0n);
const sizeOf = (value: Value): bigint =>
  typeof value === "bigint" ? 1n : value.reduce<bigint>((sum, each) => sum + sizeOf(each), 1n);
/** The meaning of a promise's term, as `eval` in Facts.v. */
function evaluate(term: Term, places: readonly Value[]): Value {
  switch (term.kind) {
    case "place":
      return places[term.place] ?? 0n;
    case "constant":
      return term.value;
    case "tuple":
      return term.items.map((item) => evaluate(item, places));
    case "part": {
      const tuple = evaluate(term.tuple, places);
      const index = integerOf(evaluate(term.index, places));
      return typeof tuple === "bigint" ? 0n : (tuple[Number(index)] ?? 0n);
    }
    case "length": {
      const of = evaluate(term.of, places);
      return typeof of === "bigint" ? 0n : BigInt(of.length);
    }
    case "join": {
      const sides = [evaluate(term.left, places), evaluate(term.right, places)];
      return sides.flatMap((side) => (typeof side === "bigint" ? [] : side));
    }
    case "size":
      return sizeOf(evaluate(term.of, places));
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
export function holds(claim: Claim, places: readonly Value[]): boolean {
  switch (claim.kind) {
    case "integer":
      return (typeof evaluate(claim.of, places) === "bigint") === claim.truth;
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
      const of = evaluate(claim.of, places);
      const items = typeof of === "bigint" ? [] : of;
      return items.every((item) => holds(claim.item, [item, ...places])) === claim.truth;
    }
    case "answers":
      throw new Error("A promise cannot speak of a call.");
  }
}

/** Small values, integers first. */
export const samples: readonly Value[] = [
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
];
/** Every row of samples, those made of early samples first. */
export function* argumentsOf(count: number): Generator<readonly Value[]> {
  /** Rows of samples whose positions add up to `total`. */
  function* rows(length: number, total: number): Generator<readonly Value[]> {
    if (length === 0) {
      if (total === 0) yield [];
      return;
    }
    for (const [at, first] of samples.entries())
      if (at <= total) for (const rest of rows(length - 1, total - at)) yield [first, ...rest];
  }
  for (let total = 0; total <= count * (samples.length - 1); total++) yield* rows(count, total);
}

/** What came out of running a proved function. */
export interface Comparison {
  readonly runs: number;
  readonly problems: readonly string[];
  /** Calls that the Machine did not finish, though they are proved to end. */
  readonly unfinished: readonly string[];
}
/** Run a proved function on small arguments, and say what differs. */
export function compare(source: string, proof: Proof, most = 200): Comparison {
  const problems: string[] = [];
  const unfinished: string[] = [];
  let runs = 0;
  const { outcome, name, definition } = proof;
  if (outcome.kind !== "proved" || definition === undefined) return { runs, problems, unfinished };
  // A function argument cannot be sampled as data.
  if (definition.assumed.length > 0 || definition.special !== undefined)
    return { runs, problems, unfinished };
  const { count } = definition;
  for (const args of argumentsOf(definition.arity)) {
    if (runs >= (name === mainName ? 1 : most)) break;
    const fitting = outcome.cases.filter(({ needs }) => needs.every((claim) => holds(claim, args)));
    const fits = fitting.length > 0;
    if (!fits && !outcome.rejectsOthers) continue;
    runs++;
    const call = `${name}[${args.map(valueText).join(", ")}]`;
    const { steps: _, ...machine } = machineRun(source, definition, args);
    if ("stopped" in machine && machine.stopped === "limited") {
      // It may just be slow, so this is not a difference yet.
      unfinished.push(call);
      if (unfinished.length === 3) break;
      continue;
    }
    const { results, ...core } = coreRun(proof, args);
    if (JSON.stringify(machine) !== JSON.stringify(core))
      problems.push(`${call}: Machine ${JSON.stringify(machine)}, core ${JSON.stringify(core)}`);
    if (!("answers" in machine)) {
      problems.push(`${call}: the Machine is ${machine.stopped}`);
      continue;
    }
    const found = machine.answers.length;
    const wanted = !fits
      ? found === 0
      : count === "succeeds"
        ? found === 1
        : count === "decides"
          ? found <= 1
          : count === "never"
            ? found === 0
            : true;
    if (!wanted) problems.push(`${call}: ${found} answers, promised ${fits ? count : "none"}`);
    for (const each of results) {
      const places = [...args, each];
      const all = fitting.flatMap(({ gives, found }) => [...gives, ...found]);
      if (!all.every((claim) => holds(claim, places)))
        problems.push(`${call}: a promised fact fails for ${valueText(each)}`);
    }
  }
  return { runs, problems, unfinished };
}
