/*
 * Facts about integers, for verify (docs/verify.md, "The solver").
 *
 * A fact compares two terms, each a variable plus a constant or a constant
 * alone: `x < y + 2`, `x = 3`, `x ≠ y`. All but `≠` are difference
 * constraints, `a - b ≤ k`, kept as a closed difference-bound matrix (a
 * "zone"): the tightest bound on each difference that the facts imply. A
 * constant is a bound against the variable ZERO, which stands for 0.
 *
 * Over the integers, a set of difference constraints with integer bounds is
 * satisfiable exactly when the closed matrix has no negative cycle, and then
 * the matrix's bounds are tight. So `assume` and `entails` are exact for
 * difference constraints. Disequalities are used two ways only: `x ≠ y` is
 * unsatisfiable when the zone forces `x = y`, and it sharpens a bound it
 * sits on: with `x ≤ y` tight, `x ≠ y` gives `x < y`, so `n ≥ 0, n ≠ 0`
 * gives `n ≥ 1` (the shape of `fact`'s recursion). Nothing else is drawn
 * from them: three values in `0..1` that are pairwise different are not
 * found unsat. So they are incomplete, but every answer stays sound: "unsat" and "entailed" are
 * never claimed wrongly; at worst a question goes unanswered. The authors'
 * solver does not sharpen, so funl goes beyond it here.
 *
 * Facts are capped at MAX_VARIABLES variables; a fact past the cap is
 * dropped, which is sound (knowing less), and keeps each step's O(V²)
 * closure small.
 *
 * The authors' solver (Core/Solver.hs in augustss/verse-semantics) uses the
 * same theory, checked by Bellman–Ford; this one keeps the closure, so
 * questions are lookups and paths can be joined.
 */

/** A variable plus a constant, or a constant alone (`variable` null). */
export interface Term {
  readonly variable: number | null;
  readonly offset: bigint;
}

export type Relation = "<" | "<=" | "=" | "!=";

export interface Comparison {
  readonly left: Term;
  readonly relation: Relation;
  readonly right: Term;
}

/** A bound `a - b ≤ bound` between two vertices; ZERO stands for 0. */
interface Bound {
  readonly a: Vertex;
  readonly b: Vertex;
  readonly bound: bigint;
}

type Vertex = number | typeof ZERO;
const ZERO = "zero";

export interface Facts {
  /** The closed bounds, keyed `a,b`; a missing key means no bound. */
  readonly bounds: ReadonlyMap<string, Bound>;
  readonly disequalities: readonly (readonly [Term, Term])[];
}

export const noFacts: Facts = { bounds: new Map(), disequalities: [] };

export const MAX_VARIABLES = 32;

export function variable(id: number, offset = 0n): Term {
  return { variable: id, offset };
}

export function constant(value: bigint): Term {
  return { variable: null, offset: value };
}

/** The opposite comparison: it holds exactly when the given one does not. */
export function negate({ left, relation, right }: Comparison): Comparison {
  switch (relation) {
    case "<":
      return { left: right, relation: "<=", right: left };
    case "<=":
      return { left: right, relation: "<", right: left };
    case "=":
      return { left, relation: "!=", right };
    case "!=":
      return { left, relation: "=", right };
  }
}

/**
 * The facts with one more, or "unsat" when no integers satisfy them all. A
 * fact that would take the facts past MAX_VARIABLES is dropped.
 */
export function assume(facts: Facts, comparison: Comparison): Facts | "unsat" {
  const { left, relation, right } = comparison;
  const known = variables(facts);
  const added = [left.variable, right.variable].filter((v) => v !== null && !known.has(v));
  if (known.size + new Set(added).size > MAX_VARIABLES) return facts;
  if (relation === "!=") {
    const pair = ordered(left, right);
    if (facts.disequalities.some((held) => samePair(held, pair))) return facts;
    return settle({ ...facts, disequalities: [...facts.disequalities, pair] });
  }
  let result: Facts | "unsat" = facts;
  for (const bound of bounds(comparison)) {
    if (result === "unsat") return result;
    result = tighten(result, bound);
  }
  return result === "unsat" ? result : settle(result);
}

/** Every variable the facts mention. */
export function variables(facts: Facts): Set<number> {
  const found = new Set<number>();
  for (const { a, b } of facts.bounds.values()) {
    if (a !== ZERO) found.add(a);
    if (b !== ZERO) found.add(b);
  }
  for (const [s, t] of facts.disequalities) {
    if (s.variable !== null) found.add(s.variable);
    if (t.variable !== null) found.add(t.variable);
  }
  return found;
}

/**
 * The facts without a variable: what they say about the others. Removing
 * its bounds is exact on a closed matrix, since closure has already passed
 * every path through it on to the remaining pairs.
 */
export function forget(facts: Facts, id: number): Facts {
  const bounds = new Map([...facts.bounds].filter(([, { a, b }]) => a !== id && b !== id));
  const disequalities = facts.disequalities.filter(
    ([s, t]) => s.variable !== id && t.variable !== id,
  );
  return { bounds, disequalities };
}

/** Whether two sets of facts are the same: the same bounds and disequalities. */
export function equals(left: Facts, right: Facts): boolean {
  if (left.bounds.size !== right.bounds.size) return false;
  for (const [k, { bound }] of left.bounds) {
    if (right.bounds.get(k)?.bound !== bound) return false;
  }
  return (
    left.disequalities.length === right.disequalities.length &&
    left.disequalities.every((pair) => right.disequalities.some((held) => samePair(held, pair)))
  );
}

/** Whether every integer valuation satisfying the facts satisfies the comparison. */
export function entails(facts: Facts, comparison: Comparison): boolean {
  if (comparison.relation === "!=") {
    return assume(facts, negate(comparison)) === "unsat";
  }
  return bounds(comparison).every((wanted) => {
    if (wanted.a === wanted.b) return wanted.bound >= 0n;
    const known = facts.bounds.get(key(wanted.a, wanted.b));
    return known !== undefined && known.bound <= wanted.bound;
  });
}

/** The constant a term equals under the facts, or null when they do not fix it. */
export function valueOf(facts: Facts, term: Term): bigint | null {
  if (term.variable === null) return term.offset;
  const upper = facts.bounds.get(key(term.variable, ZERO));
  const lower = facts.bounds.get(key(ZERO, term.variable));
  // x - 0 ≤ u and 0 - x ≤ l fix x when u = -l.
  if (upper === undefined || lower === undefined || upper.bound !== -lower.bound) return null;
  return upper.bound + term.offset;
}

/**
 * The tightest bounds the facts give on `left - right`, null on a side they
 * leave open: `x - y` is 0 under `x = y`, and `0 - x` is at most -1 under
 * `x > 0`. Exact for the bounds, as the matrix is closed.
 */
export function difference(
  facts: Facts,
  left: Term,
  right: Term,
): { readonly min: bigint | null; readonly max: bigint | null } {
  const a: Vertex = left.variable ?? ZERO;
  const b: Vertex = right.variable ?? ZERO;
  const offset = left.offset - right.offset;
  if (a === b) return { min: offset, max: offset };
  const upper = facts.bounds.get(key(a, b));
  const lower = facts.bounds.get(key(b, a));
  return {
    min: lower === undefined ? null : offset - lower.bound,
    max: upper === undefined ? null : offset + upper.bound,
  };
}

/** What the facts say about a comparison: it holds, it fails, or either may happen. */
export function ask(facts: Facts, comparison: Comparison): "true" | "false" | "unknown" {
  if (entails(facts, comparison)) return "true";
  if (entails(facts, negate(comparison))) return "false";
  return "unknown";
}

/**
 * The facts that hold on either of two paths: each bound is the looser of
 * the two, and a disequality stays when both paths imply it. Every valuation
 * satisfying either side satisfies the result, and for bounds it is the
 * best such: it entails a bound exactly when both sides do. A path that is
 * unsat contributes nothing, so the caller keeps the other side's facts.
 */
export function join(left: Facts, right: Facts): Facts {
  const joined = new Map<string, Bound>();
  for (const [k, bound] of left.bounds) {
    const other = right.bounds.get(k);
    if (other === undefined) continue;
    joined.set(k, other.bound > bound.bound ? other : bound);
  }
  const disequalities = [...left.disequalities, ...right.disequalities].filter(
    ([a, b]) =>
      entails(left, { left: a, relation: "!=", right: b }) &&
      entails(right, { left: a, relation: "!=", right: b }),
  );
  const kept: (readonly [Term, Term])[] = [];
  for (const pair of disequalities) {
    if (!kept.some((held) => samePair(held, pair))) kept.push(pair);
  }
  return { bounds: joined, disequalities: kept };
}

/** The facts as comparisons, for display and for tests. */
export function comparisons(facts: Facts): Comparison[] {
  const listed: Comparison[] = [...facts.bounds.values()].map(({ a, b, bound }) => ({
    // a - b ≤ k, written a ≤ b + k
    left: a === ZERO ? constant(0n) : variable(a),
    relation: "<=",
    right: b === ZERO ? constant(bound) : variable(b, bound),
  }));
  for (const [left, right] of facts.disequalities) listed.push({ left, relation: "!=", right });
  return listed;
}

/** Whether a valuation of the variables satisfies a comparison. */
export function holds(comparison: Comparison, value: (id: number) => bigint): boolean {
  const side = ({ variable: v, offset }: Term): bigint => (v === null ? 0n : value(v)) + offset;
  const left = side(comparison.left);
  const right = side(comparison.right);
  switch (comparison.relation) {
    case "<":
      return left < right;
    case "<=":
      return left <= right;
    case "=":
      return left === right;
    case "!=":
      return left !== right;
  }
}

/** A comparison other than `≠` as bounds `a - b ≤ k`. */
function bounds({ left, relation, right }: Comparison): Bound[] {
  const a: Vertex = left.variable ?? ZERO;
  const b: Vertex = right.variable ?? ZERO;
  // left.v + left.k ≤ right.v + right.k  is  left.v - right.v ≤ right.k - left.k
  const difference = right.offset - left.offset;
  switch (relation) {
    case "<=":
      return [{ a, b, bound: difference }];
    case "<":
      // Over the integers, < k is ≤ k - 1.
      return [{ a, b, bound: difference - 1n }];
    case "=":
      return [
        { a, b, bound: difference },
        { a: b, b: a, bound: -difference },
      ];
    case "!=":
      throw new Error("a disequality is not a bound");
  }
}

/**
 * Add a bound and restore closure: every path through the new edge may
 * tighten a pair. A negative cycle (some `x - x ≤ k < 0`) is unsat.
 */
function tighten(facts: Facts, { a, b, bound }: Bound): Facts | "unsat" {
  if (a === b) return bound >= 0n ? facts : "unsat";
  const current = facts.bounds.get(key(a, b));
  if (current !== undefined && current.bound <= bound) return facts;
  // The cycle a → b → a.
  const back = facts.bounds.get(key(b, a));
  if (back !== undefined && back.bound + bound < 0n) return "unsat";
  const vertices = new Set<Vertex>([a, b]);
  for (const { a: i, b: j } of facts.bounds.values()) {
    vertices.add(i);
    vertices.add(j);
  }
  const distance = (i: Vertex, j: Vertex): bigint | undefined =>
    i === j ? 0n : facts.bounds.get(key(i, j))?.bound;
  const next = new Map(facts.bounds);
  for (const i of vertices) {
    const toA = distance(i, a);
    if (toA === undefined) continue;
    for (const j of vertices) {
      if (i === j) continue;
      const fromB = distance(b, j);
      if (fromB === undefined) continue;
      const through = toA + bound + fromB;
      const held = next.get(key(i, j));
      if (held === undefined || through < held.bound) {
        next.set(key(i, j), { a: i, b: j, bound: through });
      }
    }
  }
  return { ...facts, bounds: next };
}

/**
 * Bring the disequalities up to date with the bounds: one whose sides the
 * bounds force equal is unsat, one the bounds already keep apart is dropped,
 * and one sitting on a tight bound sharpens it (`s ≤ t` and `s ≠ t` give
 * `s < t`). Sharpening only lowers bounds, and each side of a disequality
 * sharpens at most once, so this ends.
 */
function settle(facts: Facts): Facts | "unsat" {
  let current = facts;
  for (let changed = true; changed;) {
    changed = false;
    const kept: (readonly [Term, Term])[] = [];
    for (const [s, t] of current.disequalities) {
      if (entails(current, { left: s, relation: "=", right: t })) return "unsat";
      if (
        entails(current, { left: s, relation: "<", right: t }) ||
        entails(current, { left: t, relation: "<", right: s })
      ) {
        changed = true;
        continue;
      }
      kept.push([s, t]);
    }
    let next: Facts | "unsat" = { ...current, disequalities: kept };
    for (const [s, t] of kept) {
      for (const [low, high] of [
        [s, t],
        [t, s],
      ] as const) {
        if (next === "unsat") return next;
        if (entails(next, { left: low, relation: "<=", right: high })) {
          const before: Facts = next;
          for (const bound of bounds({ left: low, relation: "<", right: high })) {
            if (next !== "unsat") next = tighten(next, bound);
          }
          // Go round again only on progress, so the loop ends whatever happens.
          if (next === "unsat" || !equals(next, before)) changed = true;
        }
      }
    }
    if (next === "unsat") return next;
    current = next;
  }
  return current;
}

/** A disequality's sides in a fixed order, so `x ≠ y` and `y ≠ x` are one. */
function ordered(s: Term, t: Term): readonly [Term, Term] {
  return termKey(s) <= termKey(t) ? [s, t] : [t, s];
}

function samePair(a: readonly [Term, Term], b: readonly [Term, Term]): boolean {
  return termKey(a[0]) === termKey(b[0]) && termKey(a[1]) === termKey(b[1]);
}

function termKey({ variable: v, offset }: Term): string {
  return `${v ?? "k"}${offset >= 0n ? "+" : ""}${offset}`;
}

function key(a: Vertex, b: Vertex): string {
  return `${a},${b}`;
}
