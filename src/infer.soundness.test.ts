import { describe, expect, it } from "vite-plus/test";
import type { Expression } from "./ast.ts";
import { infer } from "./infer.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import type { Value } from "./runtime.ts";
import { charShape, countText, intShape, shapeText, tupleShape, within } from "./shape.ts";
import type { Shape } from "./shape.ts";
import { replay } from "./testing/replay.oracle.ts";
import { runsOver } from "./testing/grid.oracle.ts";
import { verify } from "./verify.ts";

/*
 * Soundness of the static analysis, checked against the Machine on random
 * programs. Inference is sound when every finished run's answers fall within
 * the inferred shape and count; verify is sound when a function it accepts
 * (complete, no diagnostic) gives, for every argument, a number of results its
 * declared effect allows. Runs that stop early (stuck, limited) say nothing.
 * Seeds are fixed so a failure reproduces; the printed program is the repro.
 */

/** A small deterministic generator, so each seed gives the same programs. */
function generator(seed: number): {
  pick: <T>(items: readonly T[]) => T;
  digit: () => number;
} {
  let state = seed;
  const next = (): number => {
    state = (state * 1103515245 + 12345) % 2147483648;
    return state / 2147483648;
  };
  const pick = <T>(items: readonly T[]): T => {
    const item = items[Math.floor(next() * items.length)];
    if (item === undefined) throw new Error("pick from an empty list");
    return item;
  };
  return { pick, digit: () => Math.floor(next() * 9) };
}

type Random = ReturnType<typeof generator>;
const effects = ["succeeds", "decides", "fails"] as const;
type Effect = (typeof effects)[number];

/** The answer's shape, for answers made of integers, characters and tuples only. */
function answerShape(value: Value): Shape | null {
  if (value.kind === "integer") return intShape;
  if (value.kind === "char") return charShape;
  if (value.kind !== "tuple") return null;
  const items: Shape[] = [];
  for (const item of value.items) {
    const shape = answerShape(item);
    if (shape === null) return null;
    items.push(shape);
  }
  return tupleShape(items);
}

/**
 * Characters and strings for the generators that take literals: a string is
 * a tuple of characters, so it meets tuples, indexing and appending.
 */
const literalAtoms = ["'a'", "'b'", '"ab"', '"a"', '""'];

/** Programs over the whole language: choice, search, functions, references. */
function inferenceProgram(
  random: Random,
  depth: number,
  names: readonly string[],
  literals = false,
): string {
  const { pick } = random;
  const atoms = [
    "0",
    "1",
    "2",
    "(1, 2)",
    "()",
    ...(literals ? literalAtoms : []),
    ...names,
    ...names,
  ];
  if (depth <= 0) return pick(atoms);
  const sub = (scope: readonly string[] = names): string =>
    inferenceProgram(random, depth - 1, scope, literals);
  const name = `v${depth}${random.digit()}`;
  const forms: (() => string)[] = [
    () => pick(atoms),
    () => `${sub()} | ${sub()}`,
    () => `(${sub()}, ${sub()})`,
    () => `{${name} := ${sub()}; ${sub([...names, name])}}`,
    () => `{${pick(atoms)} = ${sub()}; ${sub()}}`,
    () => `${pick(atoms)} + ${pick(atoms)}`,
    () => `(${pick(atoms)} > ${pick(atoms)})`,
    () => `all{${sub()}}`,
    () => `one{${sub()}}`,
    () =>
      `if (${name} := ${sub()}; ${name} > 0) then { ${sub([...names, name])} } else { ${sub()} }`,
    () => `for (${name} := ${sub()}) { ${sub([...names, name])} }`,
    () => `int[${sub()}]`,
    () => `{f${depth}(${name}: any) := ${sub([...names, name])}; f${depth}[${sub()}]}`,
    () => `{f${depth}(${name}: any) := ${sub([...names, name])}; f${depth}(${sub()})}`,
    () => `{t${depth} := ${sub()}; t${depth}[${pick(["0", "1"])}]}`,
    () => `check<decides>{${sub()}}`,
    () => `{exists ${name} { ${name} = ${sub()}; ${name} }}`,
    () => `{var ${name} := ${sub()}; set ${name} = ${sub()}; ${name}}`,
    () => `{r${depth} := alloc[${sub()}]; write[r${depth}, ${sub()}]; read[r${depth}]}`,
    () =>
      `{w${depth}(${name}: any) := ((u: any) => ${sub([...names, name, "u"])}); w${depth}[${sub()}][${sub()}]}`,
    () => `{exists ${name} { (${name}, 1) = (${sub()}, ${pick(atoms)}); (3, 7)[${name}] }}`,
    () => `{exists ${name} { ${sub([...names, name])}; (3, 7)[${name}] }}`,
    () =>
      `{g${depth} := (int | tuple); exists ${name} { g${depth}[${name}]; ${name} = ${sub()}; ${name} }}`,
  ];
  if (literals) {
    forms.push(
      () => `char[${sub()}]`,
      () => `string[${sub()}]`,
      () => `tuple[${sub()}]`,
      () =>
        `{f${depth}(${name}: char) := (${name}, ${sub([...names, name])}); f${depth}[${sub()}]}`,
      () =>
        `{f${depth}(${name}: any) := { ${name} = ${pick(literalAtoms)}; ${sub()} }; (f${depth}[${sub()}], f${depth}[${sub()}])}`,
      () => `${sub()}[${pick(["0", "1"])}]`,
      () => `{exists ${name} { char[${name}]; ${name} = ${sub()}; ${name} }}`,
      () =>
        `{exists ${name} { s${depth} := string[${name} + ${sub()}]; ${name} = ${sub()}; s${depth} }}`,
      () =>
        `{exists ${name}, x${depth} { string[x${depth}]; z${depth} := ${name} + ${sub()}; ${pick([`x${depth} = z${depth}`, `z${depth} = x${depth}`])}; ${name} = ${sub()}; x${depth} }}`,
      () =>
        `{exists ${name}, x${depth} { z${depth} := ${name} + ${sub()}; ${pick(["char", "int", "string"])}[x${depth}]; x${depth} = z${depth}; ${name} = ${sub()}; x${depth} }}`,
    );
  }
  return pick(forms)();
}

/** Function bodies for verify, optionally calling functions behind contracts. */
function verifyBody(
  random: Random,
  depth: number,
  names: readonly string[],
  higherOrder: boolean,
  literals = false,
): string {
  const { pick } = random;
  const atoms = [
    "0",
    "1",
    "2",
    "(1, 2)",
    "()",
    ...(literals ? literalAtoms : []),
    ...names,
    ...names,
    ...names,
  ];
  if (depth <= 0) return pick(atoms);
  const sub = (scope: readonly string[] = names): string =>
    verifyBody(random, depth - 1, scope, higherOrder, literals);
  const name = `v${depth}${random.digit()}`;
  const someName = (fallback: string): string => pick(names.length > 0 ? names : [fallback]);
  const forms: (() => string)[] = [
    () => pick(atoms),
    () => `(${sub()} | ${sub()})`,
    () => `(${sub()}, ${sub()})`,
    () => `{${name} := ${sub()}; ${sub([...names, name])}}`,
    () => `{${pick(atoms)} = ${sub()}; ${sub()}}`,
    () => `${pick(atoms)} + ${pick(atoms)}`,
    () => `(${pick(atoms)} > ${pick(atoms)})`,
    () => `all{${sub()}}`,
    () => `one{${sub()}}`,
    () =>
      `if (${name} := ${sub()}; ${name} > 0) then { ${sub([...names, name])} } else { ${sub()} }`,
    () => `for (${name} := ${sub()}) { ${sub([...names, name])} }`,
    () => `int[${sub()}]`,
    () => `tuple[${sub()}]`,
    () => `{f${depth}(${name}: any) := ${sub([...names, name])}; f${depth}[${sub()}]}`,
    () => `${someName("(1, 2)")}[${pick(["0", "1", ...names])}]`,
    () => `check<${pick(effects)}>{${sub()}}`,
    () => `{exists ${name} { ${name} = ${sub()}; ${name} }}`,
    () => `{exists ${name} { ${sub([...names, name])}; ${name} }}`,
    () => `{var ${name} := ${sub()}; set ${name} = ${sub()}; ${name}}`,
    () => `{r${depth} := alloc[${sub()}]; write[r${depth}, ${sub()}]; read[r${depth}]}`,
    () => `{exists ${name} { ${sub([...names, name])}; (3, 7)[${name}] }}`,
    () =>
      `{g${depth}(${name}: any)<${pick(effects)}> := ${sub([...names, name])}; g${depth}[${sub()}]}`,
  ];
  if (higherOrder) {
    forms.push(
      () =>
        `{h${depth} := type{(:int)<${pick(effects)}> => :${pick(["int", "tuple"])}}[${someName("int")}]; h${depth}[${sub()}]}`,
      () =>
        `{h${depth} := type{(:int)<${pick(["decides", "succeeds"])}> => :int}[${someName("int")}]; ${name} := h${depth}[${pick(["0", "1"])}]; ${sub([...names, name])}}`,
    );
  }
  if (literals) {
    forms.push(
      () => `char[${sub()}]`,
      () => `{${someName("'a'")} = ${pick(literalAtoms)}; ${sub()}}`,
      () => `if (${someName("'a'")} = ${pick(literalAtoms)}) then { ${sub()} } else { ${sub()} }`,
      () => `if (char[${sub()}]) then { ${sub()} } else { ${sub()} }`,
      () => `if (string[${sub()}]) then { ${sub()} } else { ${sub()} }`,
      () => `${pick(literalAtoms)} + ${pick(literalAtoms)}`,
    );
  }
  return pick(forms)();
}

const allowed: Record<Effect, { min: number; max: number }> = {
  succeeds: { min: 1, max: 1 },
  decides: { min: 0, max: 1 },
  fails: { min: 0, max: 0 },
};

/** The program, or null when the generator made one that does not parse. */
function parsed(source: string): Expression | null {
  try {
    return parse(source);
  } catch {
    return null;
  }
}

/** Whether a program's analysis reports nothing: then it vouches for every run. */
function vouches(program: Expression): boolean {
  const inference = infer(program);
  return inference.complete && inference.diagnostics.length === 0;
}

describe("inference soundness against the Machine", () => {
  it.each([1, 2, 3])("keeps every answer within its shape and count (seed %i)", (seed) => {
    const random = generator(seed);
    const unsound: string[] = [];
    let checked = 0;
    for (let i = 0; i < 400; i++) {
      const source = inferenceProgram(random, 3, []);
      const program = parsed(source);
      if (program === null) continue;
      const result = new Machine(program).run(3000);
      if (result.status !== "complete") continue;
      checked++;
      const info = infer(program).info(program);
      for (const answer of result.answers) {
        const shape = answerShape(answer.value);
        if (shape !== null && info !== undefined && !within(shape, info.shape)) {
          unsound.push(`answer ${answer.text} outside ${shapeText(info.shape)}: ${source}`);
        }
      }
      const count = info?.count ?? null;
      const n = result.answers.length;
      const ok = count === null ? n === 0 : count.min <= n && n <= count.max;
      if (!ok) {
        unsound.push(
          `${n} answers, inferred ${count === null ? "no result" : countText(count)}: ${source}`,
        );
      }
    }
    expect(checked).toBeGreaterThan(100);
    expect(unsound).toEqual([]);
  });
});

describe("verify soundness against the Machine", () => {
  const firstOrder = [
    "0",
    "1",
    "(1, 2)",
    "()",
    "((1, 2), 0)",
    "((x: any) => x)",
    "int",
    "(0, ((x: any) => (x | 1)))",
  ];
  const functions = [
    "((n: any) => n)",
    "((n: any) => (n | n + 1))",
    "((n: any) => {n > 0; n})",
    "((n: any) => (n, n))",
    "int",
    "((n: any) => fail)",
    "((n: any) => n + 1)",
  ];

  it.each([
    [1, false],
    [2, false],
    [1, true],
    [2, true],
  ])(
    "accepts only functions whose calls keep the effect (seed %i, higher-order %s)",
    (seed, higherOrder) => {
      const random = generator(seed);
      const missed: string[] = [];
      let checked = 0;
      for (let i = 0; i < 300; i++) {
        const effect = random.pick(effects);
        const definition = `f(p: any)<${effect}> := ${verifyBody(random, 3, ["p"], higherOrder)}; `;
        const alone = parsed(`${definition}0`);
        if (alone === null || !vouches(alone)) continue;
        for (const argument of higherOrder ? functions : firstOrder) {
          const source = `${definition}all{f[${argument}]}`;
          const program = parsed(source);
          if (program === null) continue;
          const result = new Machine(program).run(4000);
          // A check with the wrong count (stuck, named in its branch) must be reported somewhere.
          const broken = result.snapshot.branches.some((branch) =>
            branch.diagnostic?.startsWith("No runnable work remains: "),
          );
          if (result.status === "stuck" && broken) {
            if (vouches(program)) missed.push(`a broken check with no diagnostic: ${source}`);
            continue;
          }
          if (result.status !== "complete") continue;
          checked++;
          const results = result.answers[0]?.value;
          const n = results?.kind === "tuple" ? results.items.length : 0;
          const { min, max } = allowed[effect];
          // A call made here may show its own diagnostic, which then reports it.
          if ((n < min || n > max) && vouches(program)) {
            missed.push(`${n} results, declared ${effect}: ${source}`);
          }
        }
      }
      expect(checked).toBeGreaterThan(50);
      expect(missed).toEqual([]);
    },
  );
});

/**
 * Integer functions full of what facts reason about: comparisons and
 * equations, tests inside branches, values joined from two paths, choices,
 * one and all, vars that are written, and unknowns compared before they are
 * bound. Each accepted function runs on every argument pair in a grid.
 */
function factsBody(random: Random, depth: number, names: readonly string[]): string {
  const { pick } = random;
  const small = (): string => String(random.digit() - 2);
  const atom = (): string => pick([...names, ...names, small()]);
  const operand = (): string =>
    pick([
      atom,
      atom,
      () => `${pick(names)} + ${random.digit() % 3}`,
      () => `${pick(names)} - ${random.digit() % 3}`,
    ])();
  const relation = (): string => pick(["<", "<=", ">", ">=", "="]);
  const simple = (): string => `${atom()} ${relation()} ${atom()}`;
  const test = (): string => `${operand()} ${relation()} ${operand()}`;
  if (depth <= 0) return pick([...names, "0", "1"]);
  const sub = (scope: readonly string[] = names): string => factsBody(random, depth - 1, scope);
  const name = `v${depth}${random.digit()}`;
  const forms: (() => string)[] = [
    () => `if (${simple()}) then { ${simple()}; ${sub()} } else { ${simple()}; ${sub()} }`,
    () => `if (${simple()}) then { ${sub()} } else { ${simple()}; ${sub()} }`,
    () =>
      `{ ${name} := if (${simple()}) then { ${operand()} } else { ${operand()} }; ${name} ${relation()} ${atom()}; ${sub([...names, name])} }`,
    () => `{ ${simple()}; ${simple()}; ${sub()} }`,
    () => `if (${test()}) then { ${sub()} } else { ${sub()} }`,
    () => `if (${simple()}; ${simple()}) then { ${sub()} } else { ${sub()} }`,
    () => `{ ${test()}; ${sub()} }`,
    () => `(${sub()} | ${sub()})`,
    () => `one{ ${sub()} }`,
    () => `{ all{ ${test()} }; ${sub()} }`,
    () => `{ ${name} := ${operand()}; ${sub([...names, name])} }`,
    () =>
      `{ ${name} := ${pick(names)} * ${pick(["2", "-1", ...names])}; ${sub([...names, name])} }`,
    () =>
      `{ ${name} := (${pick(names)}, 7)[${pick(["0", "1", ...names])}]; ${sub([...names, name])} }`,
    () =>
      `{ var ${name} := ${operand()}; if (${name} > ${atom()}) then { set ${name} = ${operand()}; ${name} ${relation()} ${atom()}; ${sub()} } else { ${sub()} } }`,
    () =>
      `exists ${name} { if (${simple()}) then { ${name} = ${operand()} } else { ${name} = ${operand()} }; ${sub([...names, name])} }`,
    () =>
      `exists ${name} { if (${simple()}) then { ${name} > ${atom()}; ${name} = ${operand()}; 0 } else { 0 }; ${sub()} }`,
    () => `check<decides>{ ${sub()} }`,
    // Types and declared functions: facts from domains, and summaries.
    () => `{ h(${operand()}); ${sub()} }`,
    () => `{ ${name} := h[${operand()}]; ${sub([...names, name])} }`,
    () => `{ ${name} := r(${operand()}); ${sub([...names, name])} }`,
    () => `{ ${name} := q(${operand()}); ${sub([...names, name])} }`,
    () => `{ ${name}: nat; ${name} = ${operand()}; ${sub([...names, name])} }`,
    () => `{ ${name} := g[${operand()}]; ${sub([...names, name])} }`,
    // Declared ranges: what a call's result satisfies.
    () => `{ ${name} := rn[${operand()}]; ${sub([...names, name])} }`,
    () => `{ ${name} := dn(${operand()}); ${sub([...names, name])} }`,
    () => `{ ${name} := up(${operand()}); ${sub([...names, name])} }`,
    () => `{ ${name} := sh(${operand()}); ${sub([...names, name])} }`,
  ];
  return pick(forms)();
}

/** The helpers factsBody calls: a type, and declared functions verify proves. */
const factsPrelude =
  "nat(n: int)<decides> := { n >= 0; n }; h(m: nat)<succeeds> := m + 1; " +
  "r(k: nat)<succeeds> := if (k < 1) then { 0 } else { r(k - 1) }; " +
  "q(k: nat)<decides> := if (k = 0) then { 0 } else { q[k - 2] }; " +
  "g(a: int)<decides> := { a > 2; a }; " +
  "rn(k: int)<decides>: nat := { k >= 0; k }; dn(k: nat)<succeeds>: int := if (k = 0) then { 0 } else { dn(k - 1) }; " +
  "up(k: int)<succeeds>: ((u: int)<decides> => { u > k; u }) := k + 1; " +
  "sh(k: int)<succeeds>: ((u: int)<decides> => { u > 2; u - 3 }) := if (k > 2) then { k } else { 3 }; ";

describe("verify soundness on facts against the Machine", () => {
  const grid = [-2, -1, 0, 1, 2, 3, 4, 5, 6];
  it.each([1, 2, 3, 4])(
    "accepts only functions that keep their effect on every argument (seed %i)",
    (seed) => {
      const random = generator(seed);
      const missed: string[] = [];
      let accepted = 0;
      for (let i = 0; i < 120; i++) {
        const effect = random.pick(["succeeds", "decides"] as const);
        const definition = `${factsPrelude}f(x: int, y: int)<${effect}> := ${factsBody(random, 3, ["x", "y"])}; `;
        const alone = parsed(`${definition}0`);
        if (alone === null || !vouches(alone)) continue;
        accepted++;
        const { min, max } = allowed[effect];
        for (const x of grid) {
          for (const y of grid) {
            const source = `${definition}all{f[${x}, ${y}]}`;
            const result = new Machine(parse(source)).run(20_000);
            // A check with the wrong count is stuck, and its branch names it.
            const broken = result.snapshot.branches.some((branch) =>
              branch.diagnostic?.startsWith("No runnable work remains: "),
            );
            if (result.status === "stuck" && broken) {
              missed.push(`a broken check: ${source}`);
              continue;
            }
            if (result.status !== "complete") continue;
            const results = result.answers[0]?.value;
            const n = results?.kind === "tuple" ? results.items.length : 0;
            if (n < min || n > max) missed.push(`${n} results, declared ${effect}: ${source}`);
          }
        }
      }
      expect(accepted).toBeGreaterThan(20);
      expect(missed.slice(0, 3)).toEqual([]);
    },
    15_000,
  );
});

/**
 * Functions that touch state: local vars and references, which do not
 * count, and outside state, a reference g, a var gv and a reference p that
 * may receive a new reference, directly or through helpers. Each declares a
 * random set of heap effects. q holds a reference from the helper mk's
 * site, made before the call, which the call's own mk references share. When verify accepts one, runs show it keeps
 * them: without <writes> the outside state is unchanged after each result,
 * without <reads> the results are the same whatever the outside state held,
 * and without <allocates> no reference made in the call is in a result or
 * in p. (A closure that captures a new var is not seen by these runs.)
 */
function heapBody(random: Random, depth: number, names: readonly string[]): string {
  const pick = random.pick;
  const atom = (): string => pick([...names, ...names, String(random.digit() - 2)]);
  const operand = (): string => pick([atom, () => `${pick(names)} + ${random.digit() % 3}`])();
  const relation = (): string => pick(["<", "<=", ">", ">=", "="]);
  if (depth <= 0) return pick([...names, "0", "alloc(x)", "x"]);
  const sub = (scope: readonly string[] = names): string => heapBody(random, depth - 1, scope);
  const name = `v${depth}${random.digit()}`;
  const forms: (() => string)[] = [
    // The call's own state.
    () => `{ var ${name} := ${operand()}; set ${name} = ${name} + 1; ${sub([...names, name])} }`,
    () =>
      `{ ${name} := alloc(${operand()}); write(${name}, ${operand()}); ${name}0 := read(${name}); ${sub([...names, `${name}0`])} }`,
    () => `{ ${name} := loc(${operand()}); ${sub([...names, name])} }`,
    // Outside state.
    () => `{ write(g, ${operand()}); ${sub()} }`,
    () => `{ set gv = ${operand()}; ${sub()} }`,
    () => `{ ${name} := read(g); ${sub([...names, name])} }`,
    () => `{ ${name} := gv; ${sub([...names, name])} }`,
    () => `{ k(${operand()}); ${sub()} }`,
    () => `{ ${name} := rd(${operand()}); ${sub([...names, name])} }`,
    () => `{ ${name} := alloc(${operand()}); write(p, ${name}); ${sub()} }`,
    () => `{ ${name} := mk(${operand()}); ${sub()} }`,
    () => `{ ${name} := mk(${operand()}); write(p, ${name}); ${sub()} }`,
    // mk's site holds both the call's own references and q's, made before it.
    () => `{ ${name} := mk(${operand()}); write(${name}, ${operand()}); ${sub()} }`,
    () => `{ ${name} := read(q); write(${name}, ${operand()}); ${sub()} }`,
    // Control.
    () => `if (${atom()} ${relation()} ${atom()}) then { ${sub()} } else { ${sub()} }`,
    () => `(${sub()} | ${sub()})`,
    () => `one{ ${sub()} }`,
  ];
  return pick(forms)();
}

/**
 * f is <iterates>: its count is not what this test checks (without a count
 * it would be <succeeds>, which most bodies here break).
 *
 * Helpers heapBody calls: one with local state, one that writes g, one that reads it, one that allocates. */
const heapPrelude =
  "loc(z: int) := { var t := z; set t = t + 1; t }; k(z: any) := write(g, z); " +
  "rd(z: int)<decides> := read(g) + z; mk(z: any) := alloc(z); ";

describe("verify soundness on heap effects against the Machine", () => {
  const heaps = [
    [],
    ["reads"],
    ["writes"],
    ["allocates"],
    ["reads", "writes"],
    ["reads", "allocates"],
  ];
  const written = (heap: readonly string[]): string =>
    heap.length === 0 ? "<computes>" : heap.map((effect) => `<${effect}>`).join("");
  // p, g, gv, q's content and q come first: a later reference was made in the call.
  const madeInCall = (text: string): boolean =>
    [...text.matchAll(/ref(\d+)/g)].some((match) => Number(match[1]) > 5);
  it.each([1, 2, 3, 4])("accepts only functions that keep their heap effects (seed %i)", (seed) => {
    const random = generator(seed);
    const missed: string[] = [];
    let accepted = 0;
    let checked = 0;
    for (let i = 0; i < 150; i++) {
      const heap = random.pick(heaps);
      const definition = `${heapPrelude}q := alloc(mk(9)); f(x: int)<iterates>${written(heap)} := ${heapBody(random, 3, ["x"])}; `;
      const program = (start: number, rest: string) =>
        `p := alloc(0); g := alloc(${start}); var gv := ${start}; ${definition}${rest}`;
      const alone = parsed(program(0, "0"));
      if (alone === null || !vouches(alone)) continue;
      accepted++;
      for (const x of [-1, 0, 1, 2, 3]) {
        // Each query's answer text, or null when a run stops early.
        const answer = (start: number, query: string): string | null => {
          const result = new Machine(parse(program(start, query))).run(20_000);
          return result.status === "complete" ? (result.answers[0]?.text ?? "") : null;
        };
        const results = [0, 5].map((start) => answer(start, `all{ f[${x}] }`));
        const kept = [0, 5].map((start) =>
          answer(
            start,
            `all{ f[${x}]; read(g) = ${start}; gv = ${start}; read(p) = 0; read(read(q)) = 9; 1 }`,
          ),
        );
        const counted = [0, 5].map((start) => answer(start, `all{ f[${x}]; 1 }`));
        const published = answer(0, `all{ f[${x}]; read(p) }`);
        if ([...results, ...kept, ...counted, published].includes(null)) continue;
        checked++;
        const repro = program(0, `all{ f[${x}] }`);
        if (!heap.includes("writes") && (kept[0] !== counted[0] || kept[1] !== counted[1])) {
          missed.push(`writes: ${repro}`);
        }
        if (
          !heap.includes("allocates") &&
          (madeInCall(results[0] ?? "") || madeInCall(published ?? ""))
        ) {
          missed.push(`allocates (${results[0]}, p ${published}): ${repro}`);
        }
        if (!heap.includes("reads") && results[0] !== results[1]) {
          missed.push(`reads (${results.join(" / ")}): ${repro}`);
        }
      }
    }
    expect(accepted).toBeGreaterThan(15);
    expect(checked).toBeGreaterThan(40);
    expect(missed.slice(0, 3)).toEqual([]);
  });
});

/**
 * Bodies with a parameter t that is a type, `t: type`, as shipped Verse
 * writes one: calls to it, tests of it, and type checks of other values.
 * Verify takes a call to t as one result or none, assuming a call to it
 * gives at most one result and is not stuck, so the types the pairs hold
 * do (and pass `type`, so each pair is a call).
 */
function typeBody(random: Random, depth: number, names: readonly string[]): string {
  const { pick } = random;
  const atoms = ["0", "1", "(1, 2)", "()", "int", "type", ...names, ...names];
  if (depth <= 0) return pick(atoms);
  const sub = (scope: readonly string[] = names): string => typeBody(random, depth - 1, scope);
  const name = `v${depth}${random.digit()}`;
  const forms: (() => string)[] = [
    () => pick(atoms),
    () => `(${sub()} | ${sub()})`,
    () => `(${sub()}, ${sub()})`,
    () => `{${name} := ${sub()}; ${sub([...names, name])}}`,
    () => `t[${sub()}]`,
    () => `t(${sub()})`,
    () => `type[${sub()}]`,
    () => `int[${sub()}]`,
    () => `tuple[${sub()}]`,
    () => `${pick(["int", "tuple", "type", "any"])}[t]`,
    () => `if (${pick(["int", "tuple", "type"])}[${sub()}]) then { ${sub()} } else { ${sub()} }`,
    () => `{t = ${pick(["int", "tuple", "type", "any", "1"])}; ${sub()}}`,
    () => `{${name}: type; ${name} = ${sub()}; ${name}[${sub()}]}`,
    () => `{${name} := type[t]; ${name}[${sub()}]}`,
    () => `one{${sub()}}`,
    () => `all{${sub()}}`,
    () => `{exists ${name} { type[${name}]; ${name} = ${sub()}; ${name} }}`,
    () => `(${pick(atoms)} > ${pick(atoms)})`,
    // Only integers are added: verify's worlds say an append of a tuple
    // that is not known is stuck, where a run appends (a replay mismatch
    // that has nothing to do with types).
    () => `int[${pick(atoms)}] + 1`,
  ];
  return pick(forms)();
}

describe("verify soundness with a type parameter against the Machine", () => {
  const types = [
    "int",
    "tuple",
    "any",
    "type",
    "((q: any) => q)",
    "((q: any)<decides> => int[q])",
    "((q: any) => fail)",
    "type{:int}",
    "((q: any) => (q, q))",
    // Results that hold unknowns, a reference, and a type with state.
    "((q: any) => exists y { y })",
    "((q: any) => exists y { (1, y) })",
    "alloc",
    // Defined beside f (stateful): a count of its calls, in a reference.
    "counted",
  ];
  const stateful =
    "cell := alloc[0]; counted(q: any) := { n := read[cell]; write[cell, n + 1]; (n, q) }";
  const values = ["0", "1", "(1, 2)", "()", "int"];
  const pairs = types.flatMap((type) => values.map((value) => `(${type}, ${value})`));
  it.each([1, 2, 3])(
    "proves, with either analysis, only functions whose calls keep the effect (seed %i)",
    (seed) => {
      const random = generator(seed);
      const missed: string[] = [];
      let proved = 0;
      let vouched = 0;
      for (let i = 0; i < 120; i++) {
        const effect = random.pick(effects);
        const definition = `${stateful}; f(t: type, p: any)<${effect}> := ${typeBody(random, 3, ["t", "p"])}`;
        const alone = parsed(`${definition}; 0`);
        if (alone === null) continue;
        // The machine's verify: its worlds replay on their witnesses, and a
        // proved function keeps its effect on every pair of a type and a value.
        const { report, mismatches, cut } = replay(definition, "f");
        missed.push(...mismatches.map((mismatch) => `replay ${mismatch}: ${definition}`));
        missed.push(...cut.map(({ argument }) => `replay cut f[${argument}]: ${definition}`));
        if (report.verdict === "proved") {
          proved++;
          for (const violation of runsOver(definition, "f", pairs).violations) {
            missed.push(`${violation} (proved): ${definition}`);
          }
        }
        // infer vouches for the counts of runs that finish, as above.
        if (!vouches(alone)) continue;
        vouched++;
        const { min, max } = allowed[effect];
        for (const pair of pairs) {
          const source = `${definition}; all{f[${pair}]}`;
          const program = parse(source);
          const result = new Machine(program).run(4000);
          const broken = result.snapshot.branches.some((branch) =>
            branch.diagnostic?.startsWith("No runnable work remains: "),
          );
          if (result.status === "stuck" && broken) {
            if (vouches(program)) missed.push(`a broken check with no diagnostic: ${source}`);
            continue;
          }
          if (result.status !== "complete") continue;
          const results = result.answers[0]?.value;
          const n = results?.kind === "tuple" ? results.items.length : 0;
          if ((n < min || n > max) && vouches(program)) {
            missed.push(`${n} results, declared ${effect} (infer vouches): ${source}`);
          }
        }
      }
      expect(proved).toBeGreaterThan(10);
      expect(vouched).toBeGreaterThan(5);
      expect(missed.slice(0, 3)).toEqual([]);
    },
    60_000,
  );

  it("never proves a function that calls its type parameter", () => {
    // The call is taken as <decides>: t may reject 0, and may return anything.
    const succeeds = parse("f(t: type)<succeeds> := t[0]; 0");
    expect(verify(succeeds).functions.map((report) => report.verdict)).toEqual(["violated"]);
    const decides = parse("f(t: type)<decides> := t[0]; 0");
    expect(verify(decides).functions.map((report) => report.verdict)).toEqual(["inconclusive"]);
  });
});

describe("soundness with characters and strings against the Machine", () => {
  it.each([4, 5, 6])(
    "inference keeps every answer within its shape and count (seed %i)",
    (seed) => {
      const random = generator(seed);
      const unsound: string[] = [];
      let checked = 0;
      for (let i = 0; i < 400; i++) {
        const source = inferenceProgram(random, 3, [], true);
        const program = parsed(source);
        if (program === null) continue;
        const result = new Machine(program).run(3000);
        if (result.status !== "complete") continue;
        checked++;
        const info = infer(program).info(program);
        for (const answer of result.answers) {
          const shape = answerShape(answer.value);
          if (shape !== null && info !== undefined && !within(shape, info.shape)) {
            unsound.push(`answer ${answer.text} outside ${shapeText(info.shape)}: ${source}`);
          }
        }
        const count = info?.count ?? null;
        const n = result.answers.length;
        const ok = count === null ? n === 0 : count.min <= n && n <= count.max;
        if (!ok) {
          unsound.push(
            `${n} answers, inferred ${count === null ? "no result" : countText(count)}: ${source}`,
          );
        }
      }
      expect(checked).toBeGreaterThan(100);
      expect(unsound).toEqual([]);
    },
  );

  const characters = ["'a'", "'b'", "'z'"];
  // An argument the parameter's type rejects makes no call, so `p: char` is run on characters.
  const anything = [...characters, '"ab"', '"a"', '""', "0", "(1, 2)", "('a', 1)"];
  it.each([1, 2, 3, 4])(
    "verify, with either analysis, accepts only functions that keep their effect (seed %i)",
    (seed) => {
      const random = generator(seed);
      const missed: string[] = [];
      let proved = 0;
      let vouched = 0;
      for (let i = 0; i < 150; i++) {
        const effect = random.pick(effects);
        const parameter = random.pick(["any", "char", "pair"]);
        // A pair of parameters, so that two skolems meet in an equation.
        const definition =
          parameter === "pair"
            ? `f(p: char, q: any)<${effect}> := ${verifyBody(random, 3, ["p", "q"], false, true)}`
            : `f(p: ${parameter})<${effect}> := ${verifyBody(random, 3, ["p"], false, true)}`;
        const arguments_ =
          parameter === "pair"
            ? characters.flatMap((p) => ["'b'", "()", "0", '"a"'].map((q) => `(${p}, ${q})`))
            : parameter === "char"
              ? characters
              : anything;
        const alone = parsed(`${definition}; 0`);
        if (alone === null) continue;
        // The machine's verify: each world replays on its witnesses, and a
        // proved function keeps its effect on every argument.
        const { report, mismatches, cut } = replay(definition, "f");
        // As in typeBody: verify's worlds take an append of a tuple that is
        // not known as stuck, where a run appends, a mismatch that has
        // nothing to do with characters. Such bodies are held to the grid only.
        if (!definition.includes(" + ")) {
          missed.push(...mismatches.map((mismatch) => `replay ${mismatch}: ${definition}`));
        }
        missed.push(...cut.map(({ argument }) => `replay cut f[${argument}]: ${definition}`));
        if (report.verdict === "proved") {
          proved++;
          for (const violation of runsOver(definition, "f", arguments_).violations) {
            missed.push(`${violation} (proved): ${definition}`);
          }
        }
        if (!vouches(alone)) continue;
        vouched++;
        const { min, max } = allowed[effect];
        for (const argument of arguments_) {
          const source = `${definition}; all{f[${argument}]}`;
          const program = parse(source);
          const result = new Machine(program).run(4000);
          const broken = result.snapshot.branches.some((branch) =>
            branch.diagnostic?.startsWith("No runnable work remains: "),
          );
          if (result.status === "stuck" && broken) {
            if (vouches(program)) missed.push(`a broken check with no diagnostic: ${source}`);
            continue;
          }
          if (result.status !== "complete") continue;
          const results = result.answers[0]?.value;
          const n = results?.kind === "tuple" ? results.items.length : 0;
          if ((n < min || n > max) && vouches(program)) {
            missed.push(`${n} results, declared ${effect} (infer vouches): ${source}`);
          }
        }
      }
      expect(proved).toBeGreaterThan(10);
      expect(vouched).toBeGreaterThan(10);
      expect(missed.slice(0, 3)).toEqual([]);
    },
    60_000,
  );
});
