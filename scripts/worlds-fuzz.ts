// Random funl programs. Whatever is proved of them has to be true on the
// Machine: that a call ends, how many answers it has and which.
// node scripts/worlds-fuzz.ts [seed] [programs] [--types | --values | --tests | --letters | --ordinary | --misread | --loops] [--hurried]
import { parse } from "../src/index.ts";
import { compare, compareUntested } from "./worlds/compare.ts";
import {
  dependent,
  dependentUnseen,
  madeByOthers,
  ordinary,
  typed,
  typedUnseen,
  unseen,
} from "./worlds/examples.ts";
import { randomMisread } from "./worlds/misread.ts";
import { explain, findCall } from "./worlds/explain.ts";
import { limitSearch } from "./worlds/core.ts";
import { proveProgram, unprovedCallee } from "./worlds/prove.ts";
import { loopProgram } from "./worlds/randomLoops.ts";
import { ordinaryProgram } from "./worlds/randomOrdinary.ts";
import { testProgram } from "./worlds/randomTests.ts";
import { typedProgram } from "./worlds/randomTypes.ts";
import { valueProgram } from "./worlds/randomValues.ts";

const seed = Number(process.argv[2] ?? 1);
const wanted = Number(process.argv[3] ?? 300);
/** Only programs over recursive types of their own. */
const withTypes = process.argv.includes("--types");
/** Only programs over types that depend on values. */
const withValues = process.argv.includes("--values");
/** Only types that are tests, and functions that take them. */
const withTests = process.argv.includes("--tests");
/** The same with characters among the values. */
const withLetters = process.argv.includes("--letters");
/** Only programs as people write them, which are right: what isn't proved is a gap. */
const thatAreRight = process.argv.includes("--ordinary");
/** Only loops that are, or nearly are, all items but the first. */
const withLoops = process.argv.includes("--loops");
/** What tells such loops apart are tuples with some items, which come late. */
const callsToCompare = withLoops ? 300 : 30;
/** Programs from the examples too, with types that are read wrongly on purpose. */
const withMisreading = process.argv.includes("--misread");

/** Look for calls that go wrong as if there was no time for proofs. What is proved has none. */
const isHurried = process.argv.includes("--hurried");
/** Whether calls `f[x]` that are proved to give f what it accepts run without tests too. */
const isThorough = process.argv.includes("--thorough");

let state = seed * 7919;
/** Mulberry32, so that a seed names a run. */
function random(): number {
  state = (state + 0x6d2b79f5) | 0;
  let mixed = Math.imul(state ^ (state >>> 15), 1 | state);
  mixed = (mixed + Math.imul(mixed ^ (mixed >>> 7), 61 | mixed)) ^ mixed;
  return ((mixed ^ (mixed >>> 14)) >>> 0) / 4294967296;
}
function one<T>(choices: readonly T[]): T {
  const chosen = choices[Math.floor(random() * choices.length)];
  if (chosen === undefined) throw new Error("No choices");
  return chosen;
}
function shuffled<T>(items: readonly T[]): readonly T[] {
  const left = [...items];
  const taken: T[] = [];
  while (left.length > 0) taken.push(...left.splice(Math.floor(random() * left.length), 1));
  return taken;
}
const chance = (of: number): boolean => random() < of;

/** What the generator believes of a name, right or wrong most of the time. */
type Kind = "int" | "tuple" | "any";
interface Known {
  readonly name: string;
  readonly kind: Kind;
}
interface Callable {
  readonly name: string;
  readonly parameters: readonly Kind[];
  readonly result: Kind;
  /** In its own body: a call should get closer to the end. */
  readonly own: boolean;
}
interface Scope {
  readonly names: readonly Known[];
  readonly functions: readonly Callable[];
}
let made = 0;
const fresh = (): string => `v${made++}`;
const withName = (scope: Scope, name: string, kind: Kind): Scope => ({
  ...scope,
  names: [...scope.names, { name, kind }],
});

function named(kind: Kind, scope: Scope): string | null {
  const fitting = scope.names.filter((each) => each.kind === kind || kind === "any");
  if (chance(0.03) && scope.names.length > 0) return one(scope.names).name;
  return fitting.length === 0 ? null : one(fitting).name;
}
function simple(kind: Kind, scope: Scope): string {
  const name = named(kind, scope);
  if (name !== null && chance(0.8)) return name;
  if (kind === "tuple") return one(["()", "(1,)", "(1, 2)", "(3, (), 1)"]);
  return one(["0", "1", "2", "3", "-1"]);
}
/** An argument for a recursive call: smaller, if the generator is lucky. */
function smaller(kind: Kind, scope: Scope): string {
  const name = named(kind, scope) ?? simple(kind, scope);
  if (kind === "int") return chance(0.85) ? `${name} - 1` : `${name} + 1`;
  const item = fresh();
  return one([
    `${name}[0]`,
    `for (${item}i: int; ${item} := ${name}[${item}i]; ${item}i > 0) { ${item} }`,
    `all { ${item} := (:${name}); ${item} }`,
  ]);
}
function call(kind: Kind, scope: Scope, depth: number): string | null {
  const fitting = scope.functions.filter(({ result }) => result === kind || kind === "any");
  if (fitting.length === 0) return null;
  const { name, parameters, own } = one(fitting);
  const which = Math.floor(random() * parameters.length);
  const args = parameters.map((parameter, at) =>
    own && at === which ? smaller(parameter, scope) : value(parameter, scope, depth - 1),
  );
  return `${name}[${args.join(", ")}]`;
}
/**
 * Statements in any order about an index that is unknown at first. What an
 * item means depends on where the index gets its value.
 */
function searching(kind: Kind, scope: Scope): string {
  const [index, item] = [fresh(), fresh()];
  const number = () => simple("int", scope);
  const others: readonly (() => string)[] = [
    () => `${index} = (${number()} | ${number()})`,
    () => `${index} = ${number()}`,
    () => `${index} >= ${number()}`,
    () => `(1 | 2)`,
    () => `if (${index} = ${number()}) then { 1 } else { 2 }`,
    () => `if (${number()} = ${number()}) then { ${index} = 0 } else { 1 }`,
    () => `if (${number()} = ${number()}) then { (1 | 2) } else { 1 }`,
    () => `${number()} = ${simple("tuple", scope)}[${index}]`,
  ];
  const before = chance(0.6) ? [one(others)()] : [];
  const after = chance(0.6) ? [one(others)()] : [];
  const search = `${item} := ${simple("tuple", scope)}[${index}]`;
  const result = one([index, item, `(${index}, ${item})`]);
  const body = `exists ${index} { ${[...before, search, ...after, result].join("; ")} }`;
  const count = `all { ${body} }`;
  if (kind === "int") return `(if (${body}) then { 1 } else { 0 })`;
  return kind === "any" ? one([count, `one { ${body} }`]) : count;
}
/** A call with an unknown argument and a known result. */
function backwards(scope: Scope, item: string): readonly string[] {
  if (chance(0.4)) {
    // What is known of the result, in any order and said in several ways.
    const [known, number] = [simple("tuple", scope), simple("int", scope)];
    const [result, middle] = [`${item}r`, `${item}m`];
    const statements = shuffled([
      `${result} = ${one([`app[${item}, ${item}b]`, `ident[app[${item}, ${item}b]]`, `app[ident[${item}], ${item}b]`])}`,
      `${result} = ${one([middle, `ident[${middle}]`, `(${middle}, ())`, `(${middle}, 1)[0]`])}`,
      `${middle} = ${one([known, known, `ident[${known}]`, `${number} + 1`])}`,
      ...(chance(0.3) ? [`${number} <= ${simple("int", scope)}`] : []),
    ]);
    const names = [item, `${item}b`, result, middle].join(", ");
    // Mostly inside all{}, as a function with several answers is often refused
    // for that, and then never compared.
    const body = `exists ${names} { ${statements.join("; ")}; ${item} }`;
    return [chance(0.8) ? `all { ${body} }` : `(${body})`];
  }
  if (chance(0.2)) {
    const known = simple("tuple", scope);
    return [`(exists ${item}, ${item}b { ${known} = app[${item}, ${item}b]; ${item} })`];
  }
  const fitting = scope.functions.filter(({ own }) => !own);
  if (fitting.length === 0) return [];
  const { name, parameters, result } = one(fitting);
  const which = Math.floor(random() * parameters.length);
  const args = parameters.map((kind, at) => (at === which ? item : simple(kind, scope)));
  return [`(exists ${item} { ${simple(result, scope)} = ${name}[${args.join(", ")}]; ${item} })`];
}
/** An expression that should have a value of this kind. */
function value(kind: Kind, scope: Scope, depth: number): string {
  if (depth <= 0) return simple(kind, scope);
  const inner = (of: Kind, within = scope) => value(of, within, depth - 1);
  const item = fresh();
  const common = [
    () => simple(kind, scope),
    () => call(kind, scope, depth) ?? simple(kind, scope),
    () => call(kind, scope, depth) ?? simple(kind, scope),
    () => {
      const [test, inside] = condition(scope, depth - 1);
      return `(if (${test}) then { ${inner(kind, inside)} } else { ${inner(kind)} })`;
    },
    () => `(${inner(kind)} | ${inner(kind)})`,
    () => `(${item} := ${inner(kind)}; ${inner(kind, withName(scope, item, kind))})`,
    () => `(${condition(scope, depth - 1)[0]}; ${inner(kind)})`,
    () => `one { ${inner(kind)} }`,
    // A lambda that may mention names here, for a recursive function.
    () => {
      const body = inner("any", withName(scope, item, "any"));
      const lambda = `((${item}: any)<decides> => { ${body} })`;
      return kind === "int"
        ? `int[iter[${lambda}, ${inner("any")}, ${simple("int", scope)}]]`
        : `mapFrom[${lambda}, ${simple("tuple", scope)}, 0]`;
    },
    () => searching(kind, scope),
    () => {
      const [found] = backwards(scope, item);
      return found ?? simple(kind, scope);
    },
  ];
  if (kind === "int")
    return one([
      ...common,
      () => `(${inner("int")} ${one(["+", "-", "*"])} ${inner("int")})`,
      () => `(${inner("int")} ${one(["+", "-"])} ${simple("int", scope)})`,
      () => `int[${simple("tuple", scope)}[${simple("int", scope)}]]`,
      () => `int[${inner("any")}]`,
    ])();
  if (kind === "tuple")
    return one([
      ...common,
      () => `(${inner("any")}, ${inner("any")})`,
      () => `(${inner("tuple")} + ${inner("tuple")})`,
      () =>
        `for (${item}: ${simple("tuple", scope)}) { ${inner("any", withName(scope, item, "any"))} }`,
      () => {
        const from = simple("tuple", scope);
        const inside = withName(withName(scope, item, "any"), `${item}i`, "int");
        const test = condition(inside, depth - 1)[0];
        return `for (${item}i: int; ${item} := ${from}[${item}i]; ${test}) { ${inner("any", inside)} }`;
      },
      () => `all { ${inner("any")} }`,
      // A loop that gives back its items, but maybe not all of them.
      () => {
        const known = simple(one(["int", "any"]), scope);
        const test = one([
          `${item} = ${known}`,
          `${item}k := ${known}; ${item} = ${item}k`,
          `int[${item}]`,
        ]);
        return `for (${item}: ${simple("tuple", scope)}; ${test}) { ${item} }`;
      },
      () => {
        const inside = withName(scope, item, "any");
        return `all { ${item} := (:${simple("tuple", scope)}); ${inner("any", inside)} }`;
      },
    ])();
  return one([...common, () => inner("int"), () => inner("tuple")])();
}
/** A test, and what is known after it. */
function condition(scope: Scope, depth: number): [string, Scope] {
  const item = fresh();
  const compare = () =>
    `${value("int", scope, depth - 1)} ${one(["<", "<=", ">", ">=", "=", "="])} ${simple("int", scope)}`;
  return one<() => [string, Scope]>([
    () => [compare(), scope],
    () => [compare(), scope],
    () => [`${simple("tuple", scope)} = ()`, scope],
    () => [
      `${item} := ${simple("tuple", scope)}[${simple("int", scope)}]`,
      withName(scope, item, "any"),
    ],
    () => {
      const inside = withName(withName(scope, item, "any"), `${item}t`, "any");
      const tuple = simple("tuple", scope);
      return [`exists ${item}, ${item}t { ${tuple} = (${item}, ${item}t) }`, inside];
    },
    () => [`${item} := int[${simple("any", scope)}]`, withName(scope, item, "int")],
  ])();
}

const kinds = ["int", "int", "tuple", "tuple", "any"] as const;
const typesOf: Readonly<Record<Kind, readonly string[]>> = {
  int: ["int", "int", "nat"],
  tuple: ["tuple", "tuple", "ints", "ints"],
  any: ["any"],
};
function definition(name: string, functions: readonly Callable[]): [string, Callable] {
  const parameters = Array.from({ length: one([1, 1, 2, 2, 3]) }, () => one(kinds));
  const result = one(kinds);
  const own: Callable = { name, parameters, result, own: true };
  const names = parameters.map((kind, at): Known => ({ name: `p${at}`, kind }));
  const scope: Scope = { names, functions: chance(0.6) ? [...functions, own] : functions };
  const typed = names.map((each) => `${each.name}: ${one(typesOf[each.kind])}`).join(", ");
  const effect = one(["", "", "<decides>", "<decides>", "<iterates>"]);
  const range = chance(0.8) ? `: ${one(typesOf[result])}` : "";
  // A test first, so that a recursive call has a chance to end.
  const [test, inside] = condition(scope, 1);
  const body = chance(0.7)
    ? `if (${test}) then { ${value(result, inside, 2)} } else { ${value(result, scope, 2)} }`
    : value(result, scope, 3);
  return [`${name}(${typed})${effect}${range} := { ${body} }`, { ...own, own: false }];
}
const prelude = `nat(x: int)<decides> := { x >= 0; x };
ints(xs: tuple)<decides> := for (x: xs) { int[x] };
map(f: type{(:any)<decides> => :any}, xs: tuple)<decides> := for (x: xs) { f[x] };
iter(f: type{(:any)<decides> => :any}, x: any, n: int)<decides> := { n >= 0; if (n = 0) then { x } else { iter[f, f[x], n - 1] } };
mapFrom(f: type{(:any)<decides> => :any}, xs: tuple, i: int)<decides>: tuple := if (x := xs[i]) then { (f[x],) + mapFrom[f, xs, i + 1] } else { () };
app(xs: any, ys: any)<iterates> := ((xs = (); ys) | (exists h, t { xs = (h, t); (h, app[t, ys]) }));
ident(v: any) := v;`;
const given = ["ident", "nat", "ints", "map", "iter", "mapFrom", "app"];
function program(): string {
  made = 0;
  let functions: readonly Callable[] = [];
  const texts: string[] = [];
  for (const name of ["f", "g", "h"].slice(0, one([1, 2, 2, 3]))) {
    const [text, callable] = definition(name, functions);
    texts.push(text);
    functions = [...functions, callable];
  }
  const main = chance(0.15)
    ? `map[${one(functions).name}, ${value("tuple", { names: [], functions }, 1)}]`
    : value("any", { names: [], functions }, 2);
  return `${prelude}\n${texts.join(";\n")};\n${main}`;
}

const examples = [
  ...ordinary,
  ...unseen,
  ...typed,
  ...typedUnseen,
  ...madeByOthers,
  ...dependent,
  ...dependentUnseen,
];
const totals = { proved: 0, refused: 0, unsupported: 0 };
const totalsInHurry = { functions: 0, wrong: 0 };
const reasons = new Map<string, number>();
let invalid = 0;
let runs = 0;
let untestedRuns = 0;
let unexplained = 0;
let unfinished = 0;
let misreadTypes = 0;
let slowest = 0;
let proving = 0;
const began = performance.now();
const problems: string[] = [];
for (let at = 0; at < wanted; at++) {
  const source = withMisreading
    ? one([
        () => one(examples),
        () => testProgram({ chance, one }),
        () => valueProgram({ chance, one }),
      ])()
    : withLoops
      ? loopProgram({ chance, one })
      : thatAreRight
        ? ordinaryProgram({ chance, one })
        : withTests || withLetters
          ? testProgram({ chance, one }, withLetters)
          : withValues
            ? valueProgram({ chance, one })
            : withTypes
              ? typedProgram({ chance, one })
              : program();
  try {
    parse(source);
  } catch (error) {
    invalid++;
    if (process.env["INVALID"] !== undefined) console.log(String(error), source);
    continue;
  }
  if (process.env["TRACE"] !== undefined) console.log(`${at}:\n${source}`);
  const start = performance.now();
  const { misread, count: misreadings } = randomMisread({ chance, one });
  // Some checks of functions that can't be proved never come to an end.
  limitSearch(60);
  const proofs = withMisreading ? proveProgram(source, misread) : proveProgram(source);
  limitSearch(Infinity);
  misreadTypes += withMisreading ? misreadings() : 0;
  const took = performance.now() - start;
  proving += took;
  if (took > slowest) slowest = took;
  if (process.env["SLOW"] !== undefined && took > Number(process.env["SLOW"]))
    console.log(`SLOW ${Math.round(took)} ms:\n${source}\n`);
  const report = (problem: string): void => {
    problems.push(problem);
    if (problems.length <= 5) console.log(`PROBLEM ${problem}\n`);
  };
  if (isHurried) {
    limitSearch(0.001);
    const hurried = proveProgram(source);
    limitSearch(60);
    for (const { name, outcome } of proofs) {
      const proof = hurried.find((each) => each.name === name);
      if (proof === undefined) continue;
      const text = explain(source, proof, hurried);
      totalsInHurry.functions++;
      if (!text.includes(": WRONG: ")) continue;
      totalsInHurry.wrong++;
      if (outcome.kind === "proved") report(`proved, and yet ${text}\n${source}`);
    }
    limitSearch(Infinity);
  }
  const untested = compareUntested(source, proofs, callsToCompare, isThorough);
  untestedRuns += untested.runs;
  for (const problem of untested.problems.slice(0, 1)) report(`${problem}\n${source}`);
  for (const proof of proofs.filter(({ name }) => !given.includes(name))) {
    const { outcome, definition: defined, name } = proof;
    totals[outcome.kind]++;
    const count = (reason: string) => reasons.set(reason, (reasons.get(reason) ?? 0) + 1);
    if (outcome.kind === "unsupported") count(outcome.what);
    const compared = compare(source, proof, callsToCompare);
    runs += compared.runs;
    // A call that is proved to end may just be slow, so these are for a reader.
    for (const call of compared.unfinished.slice(0, 1))
      console.log(`UNFINISHED ${call}\n${source}\n`);
    unfinished += compared.unfinished.length;
    for (const problem of compared.problems.slice(0, 1)) report(`${name}: ${problem}\n${source}`);
    if (outcome.kind === "refused" && defined !== undefined && !withMisreading) {
      if (unprovedCallee(proof, proofs) !== undefined) continue;
      if (findCall(source, defined, { code: proof.code, most: 60, steps: 1_500 }).finding !== null)
        continue;
      unexplained++;
      count(`refused without a failing call: ${outcome.complaint.reason}`);
      if (["any", outcome.complaint.reason].includes(process.env["REFUSED"] ?? ""))
        console.log(`REFUSED ${name} in ${outcome.member}:\n${source}\n`);
    }
  }
}
console.log(Object.fromEntries([...reasons].sort((a, b) => b[1] - a[1])));
if (withMisreading) console.log({ misreadTypes });
if (isHurried) console.log("without time for proofs", totalsInHurry);
console.log({
  seed,
  ...totals,
  unexplained,
  unfinished,
  invalid,
  runs,
  untestedRuns,
  problems: problems.length,
});
const seconds = (time: number) => (time / 1000).toFixed(1);
console.log(
  `proving ${seconds(proving)} s of ${seconds(performance.now() - began)} s, slowest ${seconds(slowest)} s`,
);
if (problems.length > 0) process.exitCode = 1;
