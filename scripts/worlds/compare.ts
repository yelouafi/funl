// Compare a proved function with the Machine. The theorem speaks of the core
// program, so the translation into it has to be tested.
import { Machine } from "../../src/index.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { parse } from "../../src/index.ts";
import { run } from "./core.ts";
import type { Claim, Relation, Term, Value } from "./core.ts";
import { scopeOf, without } from "./meaning.ts";
import type { Lambda, Scope } from "./meaning.ts";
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
  if (program.kind !== "sequence") return main;
  const { first, second } = program;
  if (first.kind !== "equal" || first.left.kind !== "variable" || !defined.has(first.left.name))
    return withMain(second, main, defined);
  // Only the first match of a name defines it.
  return { ...program, second: withMain(second, main, without(defined, first.left.name)) };
}
export type Run = { readonly answers: readonly string[] } | { readonly stopped: string };
/** What the Machine gives for `name[args]`. */
export function machineRun(
  source: string,
  { name, lambda }: { readonly name: string; readonly lambda: Lambda },
  args: readonly Value[],
  steps = 100_000,
): Run {
  const [only] = args;
  const argument = atom(args.length === 1 && only !== undefined ? only : args);
  const callee: Atom = { kind: "variable", name };
  const program = parse(source);
  const main =
    name === mainName
      ? program
      : withMain(program, { kind: "apply", callee, argument }, scopeOf(lambda));
  const result = new Machine(main).run(steps);
  return result.status === "complete"
    ? { answers: result.answers.map((answer) => answer.text) }
    : { stopped: result.status };
}
/** What the core evaluator gives for the same call. */
export function coreRun(code: readonly Relation[], args: readonly Value[], budget = 200): Run {
  const result = run(budget, code, [...args, null]);
  if ("stopped" in result) return result;
  return {
    answers: result.rows.map((row) => {
      const last = row.at(-1);
      return last === undefined || last === null ? "?" : valueText(last);
    }),
  };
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
      return items.every((item) => holds(claim.item, [item])) === claim.truth;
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
];
function* choices(count: number): Generator<readonly Value[]> {
  if (count === 0) {
    yield [];
    return;
  }
  for (const first of samples) for (const rest of choices(count - 1)) yield [first, ...rest];
}

/** Run a proved function on small arguments, and say what differs. */
export function compare(source: string, proof: Proof, most = 200) {
  const { code } = proof;
  const problems: string[] = [];
  let runs = 0;
  const { outcome, name, definition } = proof;
  if (outcome.kind !== "proved" || definition === undefined) return { runs, problems };
  // A function argument cannot be sampled as data.
  if (definition.assumed.length > 0) return { runs, problems };
  const { count } = definition;
  for (const args of choices(definition.arity)) {
    if (runs >= (name === mainName ? 1 : most)) break;
    const fitting = outcome.promises.filter(({ needs }) =>
      needs.every((claim) => holds(claim, args)),
    );
    const fits = fitting.length > 0;
    if (!fits && !outcome.rejectsOthers) continue;
    runs++;
    const call = `${name}[${args.map(valueText).join(", ")}]`;
    const machine = machineRun(source, definition, args);
    const core = coreRun(code, args);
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
    const rows = run(200, code, [...args, null]);
    if ("rows" in rows)
      for (const row of rows.rows) {
        const places = row.map((value) => value ?? 0n);
        if (!fitting.every(({ gives }) => gives.every((claim) => holds(claim, places))))
          problems.push(`${call}: a promised fact fails for ${places.map(valueText).join(", ")}`);
      }
  }
  return { runs, problems };
}
