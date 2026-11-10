import { describe, expect, it } from "vite-plus/test";
import {
  ask,
  assume,
  comparisons,
  constant,
  entails,
  equals,
  forget,
  holds,
  join,
  MAX_VARIABLES,
  noFacts,
  valueOf,
  variable,
  variables,
} from "./solver.ts";
import type { Comparison, Facts, Relation, Term } from "./solver.ts";

const x = variable(0);
const y = variable(1);
const z = variable(2);

function all(...facts: Comparison[]): Facts | "unsat" {
  let result: Facts | "unsat" = noFacts;
  for (const fact of facts) {
    if (result === "unsat") return result;
    result = assume(result, fact);
  }
  return result;
}

function facts(...given: Comparison[]): Facts {
  const result = all(...given);
  if (result === "unsat") throw new Error("expected satisfiable facts");
  return result;
}

const lt = (left: Term, right: Term): Comparison => ({ left, relation: "<", right });
const le = (left: Term, right: Term): Comparison => ({ left, relation: "<=", right });
const eq = (left: Term, right: Term): Comparison => ({ left, relation: "=", right });
const ne = (left: Term, right: Term): Comparison => ({ left, relation: "!=", right });
const k = (value: number): Term => constant(BigInt(value));

describe("solver", () => {
  it("finds a comparison implied by an earlier one", () => {
    // if (x > 5) then { x > 3 }
    expect(ask(facts(lt(k(5), x)), lt(k(3), x))).toBe("true");
    expect(ask(facts(lt(k(5), x)), lt(k(6), x))).toBe("unknown");
    expect(ask(facts(lt(k(5), x)), le(x, k(5)))).toBe("false");
  });

  it("refutes contradictory facts", () => {
    expect(all(lt(k(5), x), le(x, k(3)))).toBe("unsat");
    expect(all(lt(x, y), lt(y, z), lt(z, x))).toBe("unsat");
    expect(all(eq(x, k(3)), ne(x, k(3)))).toBe("unsat");
    expect(all(ne(x, y), le(x, y), le(y, x))).toBe("unsat");
    expect(all(ne(x, x))).toBe("unsat");
  });

  it("relates offsets", () => {
    // x + 1 > x, and y = x + 1 gives y > x
    expect(entails(noFacts, lt(x, variable(0, 1n)))).toBe(true);
    expect(entails(facts(eq(y, variable(0, 1n))), lt(x, y))).toBe(true);
    expect(entails(facts(le(k(0), x)), lt(k(0), variable(0, 1n)))).toBe(true);
  });

  it("uses equalities with constants", () => {
    // if (x = 3) then { x > 2 }
    expect(ask(facts(eq(x, k(3))), lt(k(2), x))).toBe("true");
    expect(ask(facts(eq(x, k(3))), eq(x, k(4)))).toBe("false");
  });

  it("sharpens a bound a disequality sits on", () => {
    // fact: n ≥ 0 and n ≠ 0 give n ≥ 1, so n - 1 ≥ 0
    expect(ask(facts(le(k(0), x), ne(x, k(0))), le(k(1), x))).toBe("true");
    expect(ask(facts(ne(x, k(0)), le(k(0), x)), le(k(0), variable(0, -1n)))).toBe("true");
    // in either order, and again after a sharpening
    expect(ask(facts(le(k(0), x), ne(x, k(1)), ne(x, k(0))), le(k(2), x))).toBe("true");
    expect(all(le(k(0), x), le(x, k(1)), ne(x, k(0)), ne(x, k(1)))).toBe("unsat");
  });

  it("draws nothing more from disequalities", () => {
    // Three different values in 0..1 do not exist, but that takes a case split.
    const inRange = (v: Term): Comparison[] => [le(k(0), v), le(v, k(1))];
    const pigeons = all(...inRange(x), ...inRange(y), ...inRange(z), ne(x, y), ne(y, z), ne(x, z));
    expect(pigeons).not.toBe("unsat");
    expect(ask(facts(ne(x, k(0))), eq(x, k(0)))).toBe("false");
  });

  it("keeps one copy of each disequality", () => {
    expect(facts(ne(x, y), ne(x, y), ne(y, x)).disequalities).toHaveLength(1);
    // and drops one the bounds already keep apart
    expect(facts(ne(x, y), lt(x, y)).disequalities).toHaveLength(0);
  });

  it("gives the constant the facts fix a term to", () => {
    expect(valueOf(facts(eq(x, k(666))), variable(0, -2n))).toBe(664n);
    expect(valueOf(facts(le(x, k(3)), le(k(3), x)), x)).toBe(3n);
    expect(valueOf(facts(le(x, k(3))), x)).toBe(null);
    expect(valueOf(noFacts, k(7))).toBe(7n);
  });

  it("joins paths to what both imply", () => {
    // y := if (x > 0) then { x } else { 1 }: y > 0 either way
    const then = facts(lt(k(0), x), eq(y, x));
    const otherwise = facts(le(x, k(0)), eq(y, k(1)));
    const joined = join(then, otherwise);
    expect(entails(joined, lt(k(0), y))).toBe(true);
    expect(entails(joined, eq(y, x))).toBe(false);
  });

  it("forgets a variable but keeps what it implied about the others", () => {
    const without = forget(facts(lt(x, y), lt(y, z)), 1);
    expect(variables(without)).toEqual(new Set([0, 2]));
    expect(entails(without, lt(variable(0, 1n), z))).toBe(true);
  });

  it("compares facts", () => {
    expect(equals(facts(lt(x, y)), facts(le(variable(0, 1n), y)))).toBe(true);
    expect(equals(facts(lt(x, y)), facts(le(x, y)))).toBe(false);
    expect(equals(facts(ne(x, y)), facts(ne(y, x)))).toBe(true);
  });

  it("drops facts past the variable cap", () => {
    let chain: Facts | "unsat" = noFacts;
    for (let i = 0; i < MAX_VARIABLES + 5; i++) {
      if (chain !== "unsat") chain = assume(chain, lt(variable(i), variable(i + 1)));
    }
    if (chain === "unsat") throw new Error("a chain is satisfiable");
    expect(variables(chain).size).toBeLessThanOrEqual(MAX_VARIABLES);
    expect(entails(chain, lt(variable(0), variable(MAX_VARIABLES - 1)))).toBe(true);
  });
});

/*
 * Brute force over a box of integers. Offsets are within ±2, so each bound
 * `a - b ≤ k` has |k| ≤ 5. A satisfiable set of difference constraints has
 * a solution given by shortest distances from a virtual source with 0-edges
 * to every vertex: with n variables, a shortest path crosses at most n bounds
 * (n + 1 vertices besides the source), so distances lie in [-5n, 0], and
 * shifting so that ZERO is 0 puts every variable within ±5n. A comparison not
 * entailed has a counterexample within the same box, since its negation is a
 * bound of the same size. Disequalities may push a model up to one step per
 * disequality further out, so their tests use a wider box.
 */
describe("solver against brute force", () => {
  /** A seeded generator (mulberry32): deterministic and exact in doubles. */
  function random(seed: number): () => number {
    let state = seed;
    return () => {
      state = (state + 0x6d2b79f5) | 0;
      let t = Math.imul(state ^ (state >>> 15), 1 | state);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function comparison(
    next: () => number,
    count: number,
    relations: readonly Relation[],
  ): Comparison {
    const term = (): Term => {
      const offset = BigInt(Math.floor(next() * 5) - 2);
      const pick = Math.floor(next() * (count + 1));
      return pick === count ? constant(offset) : variable(pick, offset);
    };
    const relation = relations[Math.floor(next() * relations.length)] ?? "<";
    return { left: term(), relation, right: term() };
  }

  const satisfies = (valuation: readonly bigint[], comparison: Comparison): boolean =>
    holds(comparison, (id) => valuation[id] ?? 0n);

  /** Every valuation of `count` variables within ±size satisfying the comparisons. */
  function models(given: readonly Comparison[], count: number, size: number): bigint[][] {
    const found: bigint[][] = [];
    const valuation: bigint[] = [];
    const fill = (index: number): void => {
      if (index === count) {
        if (given.every((g) => satisfies(valuation, g))) found.push([...valuation]);
        return;
      }
      for (let v = -size; v <= size; v++) {
        valuation[index] = BigInt(v);
        fill(index + 1);
      }
    };
    fill(0);
    return found;
  }

  /** Every bound a - b ≤ k between the variables and zero, with |k + 1| ≤ 5. */
  function boundQuestions(count: number): Comparison[] {
    const terms = [...Array.from({ length: count }, (_, i) => variable(i)), constant(0n)];
    const questions: Comparison[] = [];
    for (const a of terms) {
      for (const b of terms) {
        for (let bound = -5n; bound <= 4n; bound++) {
          questions.push({
            left: a,
            relation: "<=",
            right: { variable: b.variable, offset: bound },
          });
        }
      }
    }
    return questions;
  }

  it.each([1, 2, 3, 4])("is exact for difference constraints (seed %i)", (seed) => {
    const next = random(seed);
    for (let round = 0; round < 60; round++) {
      const given = Array.from({ length: 1 + Math.floor(next() * 7) }, () =>
        comparison(next, 3, ["<", "<=", "="]),
      );
      const found = models(given, 3, 16);
      const result = all(...given);
      expect([given, result === "unsat"]).toEqual([given, found.length === 0]);
      if (result === "unsat") continue;
      for (const asked of boundQuestions(3)) {
        const always = found.every((valuation) => satisfies(valuation, asked));
        expect([given, asked, entails(result, asked)]).toEqual([given, asked, always]);
      }
      // The closure lists only consequences.
      for (const listed of comparisons(result)) {
        expect(found.every((valuation) => satisfies(valuation, listed))).toBe(true);
      }
    }
  });

  it.each([5, 6, 7])("stays sound with disequalities (seed %i)", (seed) => {
    const next = random(seed);
    for (let round = 0; round < 300; round++) {
      const given = Array.from({ length: 1 + Math.floor(next() * 7) }, () =>
        comparison(next, 2, ["<", "<=", "=", "!="]),
      );
      const found = models(given, 2, 24);
      const result = all(...given);
      // Unsat is never claimed wrongly.
      if (result === "unsat") {
        expect([given, found.length]).toEqual([given, 0]);
        continue;
      }
      const questions = [
        ...boundQuestions(2),
        ...Array.from({ length: 10 }, () => comparison(next, 2, ["=", "!="])),
      ];
      for (const asked of questions) {
        const answer = ask(result, asked);
        if (answer === "true") {
          expect([given, asked, found.every((v) => satisfies(v, asked))]).toEqual([
            given,
            asked,
            true,
          ]);
        }
        if (answer === "false") {
          expect([given, asked, found.some((v) => satisfies(v, asked))]).toEqual([
            given,
            asked,
            false,
          ]);
        }
      }
      for (const listed of comparisons(result)) {
        expect(found.every((valuation) => satisfies(valuation, listed))).toBe(true);
      }
    }
  });

  it.each([8, 9])("joins to exactly what both paths imply (seed %i)", (seed) => {
    const next = random(seed);
    for (let round = 0; round < 60; round++) {
      const make = (): Comparison[] =>
        Array.from({ length: 1 + Math.floor(next() * 5) }, () =>
          comparison(next, 3, ["<", "<=", "=", "!="]),
        );
      const left = all(...make());
      const right = all(...make());
      if (left === "unsat" || right === "unsat") continue;
      const joined = join(left, right);
      for (const asked of boundQuestions(3)) {
        expect(entails(joined, asked)).toBe(entails(left, asked) && entails(right, asked));
      }
    }
  });
});
