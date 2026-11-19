import { describe, expect, it } from "vite-plus/test";
import { parse } from "./parser.ts";
import { grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";

/*
 * Soundness of verify's Skolemise (src/skolemise.ts), checked against the
 * Machine on random programs, with both oracles: every world is replayed
 * on its witnesses, and every function verify proves is run over the grid
 * of arguments. Seeds are fixed so a failure reproduces; the printed
 * program is the repro. Its own file, so it runs beside the other fuzzes.
 */

/** A small deterministic generator, so each seed gives the same programs (as in infer.soundness). */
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

/** Whether the generator made a program that parses. */
function parses(source: string): boolean {
  try {
    parse(source);
    return true;
  } catch {
    return false;
  }
}

/**
 * Ascriptions in callees and in the verified function itself, the shapes
 * Skolemise reaches (docs/verify.md, "Skolemise"): `:t = e` at the
 * end of a block, in an if's branches, in a choice's alternatives, under a
 * where, bound to a name as the whole body, `:t` alone, statements `z: t
 * := e`, declared ranges, curried definitions and factories. The values
 * ascribed may fail, choose, or not be of the type. Each callee and each
 * caller verify proves is run over the grid, and every world is replayed.
 */
function ascribedValue(random: Random, names: readonly string[]): string {
  const { pick } = random;
  const name = (): string => pick(names);
  const small = (): string => String(random.digit() - 2);
  return pick([
    name,
    () => `${name()} + ${random.digit() % 3}`,
    () => `${name()} - ${random.digit() % 3}`,
    () => `(${name()} > ${small()}; ${name()})`,
    () => `(${name()} | ${name()} + 1)`,
    () => `if (${name()} > ${small()}) then { ${name()} } else { ${small()} }`,
    () => `one{ (${name()} | ${small()}) }`,
    () => `(${name()}, ${small()})`,
    () => `()`,
    () => `fail`,
    () => `_`,
    () => `(${name()}, _)`,
    small,
  ])();
}

function ascribedBody(random: Random, names: readonly string[]): string {
  const { pick } = random;
  const type = (): string => pick(["int", "int", "nat", "pos", "tuple", "any"]);
  const value = (): string => ascribedValue(random, names);
  const test = (): string => `${pick(names)} > ${random.digit() - 2}`;
  const z = `z${random.digit()}`;
  return pick([
    () => value(),
    () => `(:${type()} = ${value()})`,
    () => `(${z} := ${value()}; :${type()} = ${z})`,
    () => `if (${test()}) then { :${type()} = ${value()} } else { :${type()} = ${value()} }`,
    // A value that may fail, ascribed in a branch: its effect is the function's.
    () => `if (${test()}) then { :${type()} = (${test()}; ${pick(names)}) } else { ${value()} }`,
    () => `(${z}: ${type()} := ${value()})`,
    () => `(${z}: ${type()} := ${value()}; ${z})`,
    () => `(${z}: ${type()} := ${value()}; ${z} + 1)`,
    () => `:${type()}`,
    () => `((:${type()} = ${value()}) | ${value()})`,
    () => `((:${type()} = ${value()}) where ${test()})`,
    () => `(:${type()} = (${z} := ${value()}; ${z}))`,
    () => `(${test()}; :${type()} = ${value()})`,
    // Ascriptions that are one alternative of several (row F1 of docs/verify.md, "Skolemise"), and a
    // dropped part that binds an unknown of the callee's (F2).
    () => `((:${type()} = (${test()}; ${pick(names)})) | (:${type()} = (${test()}; ${value()})))`,
    () => `(a := (1 | 2); 1 = 1; :${type()} = (a = 1; ${pick(names)}))`,
    () => `(w: any; (:${type()} = (w = ${pick(["5", ...names])}; ${pick(names)}), w))`,
  ])();
}

function ascribedCallee(random: Random): string {
  const { pick } = random;
  const effect = pick(["succeeds", "decides", "decides", "decides", "fails", "iterates"]);
  const body = ascribedBody(random, ["n"]);
  const inner = (): string => ascribedBody(random, ["m", "n"]);
  return pick([
    () => `g := (n: int)<${effect}> => ${body}`,
    () => `g(n: int)<${effect}> := ${body}`,
    () => `g(n: int)<${effect}>: ${pick(["int", "nat", "pos"])} := ${body}`,
    // Closures the program makes, and closures a call makes inside a verification.
    () => `cg(m: int)(n: int)<${effect}> := ${inner()}; g := cg(1)`,
    () => `mk(m: int) := ((n: int)<${effect}> => ${inner()}); g := mk(2)`,
    () => `cg(m: int)(n: int)<${effect}> := ${inner()}; g(n: int) := cg(1)[n]`,
    () => `mk(m: int) := ((n: int)<${effect}> => ${inner()}); g(n: int) := mk(n)[n]`,
  ])();
}

/** A callee whose ascribed value binds its argument, which a caller may pass unknown. */
function bindingCallee(random: Random): string {
  const { pick } = random;
  const effect = pick(["succeeds", "decides", "decides", "iterates"]);
  const type = (): string => pick(["int", "any"]);
  const binding = (): string => pick(["1", "(1 | 2)", "n", "(n, 1)"]);
  return pick([
    () => `g(n: any)<${effect}> := (:${type()} = (n = ${binding()}; n))`,
    () => `g(n: any)<${effect}> := (n = 1; :${type()} = (n | n + 1))`,
    () => `g(n: any)<${effect}> := (z := (n = ${binding()}); :${type()} = z)`,
    () => `g(n: any)<${effect}>: ${type()} := (n = ${binding()}; n)`,
  ])();
}

/** A caller that passes an unknown, and may bind it after the call. */
function unknownCaller(random: Random): string {
  const { pick } = random;
  const call = (): string => pick(["g(u)", "g[u]"]);
  return pick([
    () => `{ u := _; ${call()} }`,
    () => `{ u := _; (${call()}, u) }`,
    () => `{ u := _; w := ${call()}; u = 2; w }`,
    () => `{ u := _; w := ${call()}; u = (x | 1); w }`,
  ])();
}

function ascribedCaller(random: Random): string {
  const { pick } = random;
  const type = (): string => pick(["int", "nat", "pos"]);
  const call = (): string => pick(["g(x)", "g[x]", "g[x + 1]", "g[g[x]]"]);
  const z = `w${random.digit()}`;
  return pick([
    () => `${call()} > x`,
    () => `${call()} < x`,
    () => `${call()} >= 0`,
    () => `{ ${z} := ${call()}; ${z} + 1 }`,
    () => `{ ${call()}; x }`,
    () => `{ ${call()}; ${call()}; 0 }`,
    () => `{ ${z} := ${call()}; ${z} = x + 1; ${z} }`,
    () => `if (${call()} > x) then { 1 } else { 2 }`,
    () => `(${call()}, ${call()})`,
    () => `{ ${z}: ${type()} := ${call()}; ${z} > x }`,
    () => `{ ${z}: ${type()} := x - 1; ${z} < x }`,
    () => `(:${type()} = ${call()})`,
    () => `one{ ${call()} }`,
    () => `(t := all{ ${call()} }; t[${pick(["0", "1"])}])`,
    () => `(g(x)[1] = ${pick(["7", "x"])})`,
    // The function's own statements, on values that hold unknowns.
    () => `{ ${z}: any := _; ${z} = (1 | 2) }`,
    () => `{ ${z}: tuple := (x, _); ${z} = (x, (1 | 2)) }`,
    () => `{ ${z}: int := ${call()}; ${z} = (x | x + 1) }`,
  ])();
}

describe("verify soundness on ascriptions against the Machine", () => {
  const prelude = "nat(r: int)<decides> := { r >= 0; r }; pos(r: int)<decides> := { r > 0; r }; ";
  it.each([1, 2, 3, 4])(
    "proves only callees and callers whose calls keep the effect (seed %i)",
    (seed) => {
      const random = generator(seed);
      const missed: string[] = [];
      let proved = 0;
      let relying = 0;
      for (let i = 0; i < 200; i++) {
        const effect = random.pick(["succeeds", "decides"] as const);
        // One in three passes an unknown to a callee whose ascribed value binds it.
        const binding = random.digit() < 3;
        const callee = binding ? bindingCallee(random) : ascribedCallee(random);
        const caller = binding ? unknownCaller(random) : ascribedCaller(random);
        const definitions = `${prelude}${callee}; f(x: int)<${effect}> := ${caller}`;
        if (!parses(`${definitions}; 0`)) continue;
        for (const name of ["g", "f"]) {
          let checked;
          try {
            checked = replay(definitions, name);
          } catch {
            // g made by a call (cg(1), mk(2)) is not a definition of its own.
            continue;
          }
          const { report, mismatches, cut } = checked;
          missed.push(...mismatches.map((mismatch) => `replay ${mismatch}: ${definitions}`));
          missed.push(
            ...cut.map(({ argument }) => `replay cut ${name}[${argument}]: ${definitions}`),
          );
          if (report.verdict !== "proved") continue;
          proved++;
          if (report.relies.length > 0) relying++;
          const held = grid(definitions, name);
          missed.push(...held.violations.map((violation) => `${violation}: ${definitions}`));
        }
      }
      expect(proved).toBeGreaterThan(10);
      expect(relying).toBeGreaterThan(3);
      expect(missed.slice(0, 3)).toEqual([]);
    },
    120_000,
  );
});

describe("verify soundness on ascriptions: every callee shape against every caller", () => {
  // Hand-built, so that each way an ascription's count or its dropped part
  // can mislead a caller is met on every run (rows F1, F2 of docs/verify.md, "Skolemise"): a random
  // draw reaches some of these pairs only by luck.
  const callees = [
    "(n: int)<FX> := if (n > 0) then { :int = (n > 3; n) } else { :int = 1 }",
    "(n: int)<FX> := ((:int = (n > 0; n)) | (:int = (n <= 0; 0)))",
    "(n: int)<FX> := (a := (1 | 2); 1 = 1; :int = (a = 1; n))",
    "(n: int)<FX> := (w: any; (:int = (w = 5; n), w))",
    // A later choice that would bind what the dropped value reads (R2-1).
    "(n: int)<FX> := (a: any; a > 0; (r: int := (a = 1; n)) where a = (1 | 2))",
    "(n: int)<FX> := (z := n - 1; :int = z)",
    "(n: int)<FX> := :int",
    "(n: any)<FX> := (:int = (n = (1 | 2); n))",
    "(n: any)<FX> := (:any = (n = 1; n))",
    // Functions made inside the verification by a callee's code, whose
    // ascription runs and is then forgotten (departure (d)): a factory's
    // result, a curried definition's inner function, contract wrappers
    // around functions that break or keep the type.
    "(n: int)<FX> := (m := mk(n); m[n])",
    "(n: int)<FX> := cg(n)[n]",
    "(n: int)<FX> := wrap(bad, n)",
    "(n: int)<FX> := wrap(((q: int) => (q | q)), n)",
    "(n: int)<FX> := wrap(((q: int) => q - 1), n)",
  ];
  const callers = [
    "{ g[x]; x }",
    "(t := all{ g[x] }; t[1])",
    "(g(x)[1] = 7)",
    "g(x) < x",
    "{ u := _; g[u] }",
    "{ u := _; w := g[u]; u = 2; w }",
  ];
  const factory =
    "mk(k: int) := ((n: int) => (:int = (n > 0; n - k))); " +
    "cg(k: int)(m: int): int := (m > 0; m - k); " +
    "wrap(k: type{(:int)<succeeds> => :int}, m: int) := k(m); " +
    "bad(q: int) := (q > 0; ()); ";
  it.each(["succeeds", "decides"])(
    "proves only callers whose calls keep the effect (%s callees)",
    (fx) => {
      const missed: string[] = [];
      let proved = 0;
      for (const callee of callees) {
        for (const caller of callers) {
          for (const effect of ["succeeds", "decides"]) {
            const definitions = `${factory}g${callee.replace("FX", fx)}; f(x: int)<${effect}> := ${caller}`;
            if (!parses(`${definitions}; 0`)) continue;
            for (const name of ["g", "f"]) {
              const { report, mismatches, cut } = replay(definitions, name);
              missed.push(...mismatches.map((mismatch) => `replay ${mismatch}: ${definitions}`));
              missed.push(
                ...cut.map(({ argument }) => `replay cut ${name}[${argument}]: ${definitions}`),
              );
              if (report.verdict !== "proved") continue;
              proved++;
              missed.push(...grid(definitions, name).violations.map((v) => `${v}: ${definitions}`));
            }
          }
        }
      }
      expect(proved).toBeGreaterThan(10);
      expect(missed.slice(0, 3)).toEqual([]);
    },
    120_000,
  );
});
