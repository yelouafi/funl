/*
 * A world's state (docs/verify.md, "Skolems and worlds"): what a world is
 * (World, its skolems and facts), the questions it is asked, and the
 * primitives every part of a world builds on: a fresh skolem, a fact it
 * needs for itself, the bounds drawn on what was computed, and how skolems
 * and facts read as text. The modules that change a world in its parts
 * (src/world.ts, src/world.tuples.ts, src/world.cells.ts) and the one that
 * reads witnesses from it (src/world.witnesses.ts) build on these.
 */
import { ask as askFacts, assume as assumeFacts, difference, noFacts } from "./solver.ts";
import type { Comparison, Facts, Term } from "./solver.ts";
import { unreachable } from "./ast.ts";
import type { ArithmeticOperator } from "./ast.ts";
import { charText } from "./lexer.ts";
import type { Lambda, SkolemId, Value } from "./runtime.ts";
import type { Cell, Intervals } from "./cells.ts";

/** What a value can be, as far as the machine's operations tell values apart. */
export type Kind = "int" | "char" | "tuple" | "function" | "reference";

export const everyKind: ReadonlySet<Kind> = new Set<Kind>([
  "int",
  "char",
  "tuple",
  "function",
  "reference",
]);

export type Question =
  /**
   * A comparison or equation between integers, at least one a skolem; or an
   * equation between characters, each as its code point (see
   * characterTerm).
   */
  | { readonly kind: "compare"; readonly comparison: Comparison }
  | { readonly kind: "is"; readonly skolem: SkolemId; readonly is: Kind }
  /**
   * Whether the skolem is a tuple of this length. Assuming so makes it a
   * tuple of fresh skolems, as the authors' VBinOp-Arr does for a pair;
   * names are for those, from the pattern it is matched against.
   */
  | {
      readonly kind: "tuple";
      readonly skolem: SkolemId;
      readonly length: number;
      readonly names: readonly (string | null)[];
    }
  /**
   * Whether a call taken by its declared `<decides>` returned: the skolem is
   * its result, should it have one (the authors' two copies of Skolemise).
   */
  | { readonly kind: "returns"; readonly skolem: SkolemId }
  /**
   * Whether a skolem known to be a function is a type: `type` holds of it,
   * so it is not a closure declared <iterates>. A call to it is then
   * assumed to give at most one result (callToType in src/declaration.ts).
   * Only `type[t]` asks it, so only a type check makes a skolem a type
   * (checkType in src/evaluator.ts); not being one means being declared
   * <iterates>.
   */
  | { readonly kind: "type"; readonly skolem: SkolemId }
  /**
   * Whether every item of a skolem known to be a tuple is of one of these
   * kinds (string asks it with char; a for checked per item kind with the
   * kinds whose round succeeds, src/each.ts). Asked only once each item the
   * world knows individually is known to be of one of them: then "no" is an
   * item at an index of its own, which is of none, so the negation has a
   * concrete witness. With no kinds, it asks whether the tuple has no items
   * but those known, which are then none.
   */
  | { readonly kind: "every"; readonly skolem: SkolemId; readonly kinds: readonly Kind[] }
  /**
   * Whether no item of the tuple (skolem) lands in a case of its round that
   * fails, in one for checked per item kind, known by its tuple and its
   * search's first skolem (base): the cases of a round are how the calls it
   * took by their <decides> declaration went (src/each.ts). Asked where a
   * kind's round fails in some of its cases and not in others: "no" is an
   * item on which the calls fail the body, and the for fails. callees names
   * the calls, as `d[c]`, for the text.
   */
  /**
   * Whether some item of a skolem tuple of unknown length is of this kind
   * and lies in the cell (src/cells.ts): asked by a for checked per item
   * kind, of a cell some of whose items' rounds end otherwise than those of
   * the others. "Yes" is an item at an index of its own, in the cell; "no"
   * leaves the cell out of what the tuple's items may be (Skolem.allowed).
   * Asked only once each item the world knows is placed outside the cell.
   */
  | {
      readonly kind: "someInCell";
      readonly skolem: SkolemId;
      readonly is: Kind;
      readonly cell: Cell;
    }
  | {
      readonly kind: "noFailingCase";
      readonly skolem: SkolemId;
      readonly base: SkolemId;
      readonly callees: readonly string[];
    };

/**
 * An item of a tuple of unknown length, read at an index: a constant, or an
 * integer skolem plus a constant. The indices of one tuple's known items are
 * different from each other under the facts.
 */
export interface KnownItem {
  readonly index: Term;
  readonly item: SkolemId;
}

export interface Skolem {
  /** How traces and path conditions show it: a parameter's name, or the sum that made it. */
  readonly name: string;
  /** The kinds it may still be. */
  readonly kinds: ReadonlySet<Kind>;
  /** Its items, once it is assumed to be a tuple of a known length. */
  readonly items: readonly SkolemId[] | null;
  /** Tuple lengths it is assumed not to have. */
  readonly notLengths: ReadonlySet<number>;
  /** For the result of a call taken by declaration: whether the call returned, once assumed. */
  readonly returned: boolean | null;
  /** For a function: whether it is a type, once assumed (the question "type"). */
  readonly type: boolean | null;
  /**
   * For a tuple of unknown length: the integer skolem that is its length,
   * made only once an operation needs it (an index, an every-item question,
   * a match of an append). Until then the question "tuple of k" and
   * `notLengths` say all that is known of the length.
   */
  readonly length: SkolemId | null;
  /** For a tuple of unknown length: the items read at an index so far. */
  readonly known: readonly KnownItem[];
  /**
   * For a tuple of unknown length: the kinds each item may be, as far as the
   * every-item questions narrowed them. A known item is never of a kind this
   * excludes, and an item read later starts with these kinds.
   */
  readonly every: ReadonlySet<Kind>;
  /**
   * For the result of appending tuples (`p + q`): the tuples appended, in
   * order, none an append itself. Its items are theirs; its length, their
   * sum, is never a fact (src/solver.ts holds differences only).
   */
  readonly segments: readonly SkolemId[] | null;
  /**
   * For an item of a known tuple appended to one of unknown length (`x +
   * "ab"`): the integer or character it is. It reads as that value
   * (resolveSkolem), so it costs the solver no variable.
   */
  readonly constant: Extract<Value, { kind: "integer" | "char" }> | null;
  /**
   * For a tuple of unknown length whose every item is one value (the tuple
   * a for gives where each round gives the same known value, `for (c: x)
   * { 1 }`): the skolem that is each item. An item read is it, and the tuple
   * made one of known items has it at every position.
   */
  readonly same: SkolemId | null;
  /**
   * Values the integers and characters may be, as code points, by kind,
   * where a for checked per item kind has found some cells hold none
   * (src/cells.ts): for a tuple of unknown length, what each of its items
   * may be; for an item of one, what it may be. Null where nothing is
   * known.
   */
  readonly allowed: ReadonlyMap<Kind, Intervals> | null;
}

/** The arithmetic a computed skolem stands for, over terms of the facts. */
export interface Computation {
  readonly operator: ArithmeticOperator;
  readonly left: Term;
  readonly right: Term;
}

export interface World {
  /** What is assumed of the integer skolems, as a zone (src/solver.ts). */
  readonly facts: Facts;
  readonly skolems: ReadonlyMap<SkolemId, Skolem>;
  readonly next: SkolemId;
  /** The path condition as text, in the order it was assumed. */
  readonly assumed: readonly string[];
  /** The same path condition as the questions answered, one per text of `assumed`. */
  readonly asked: readonly { readonly question: Question; readonly answer: boolean }[];
  /**
   * The skolems that stand for arithmetic the facts cannot express, as a
   * product, each with its operation: its defining equation. The facts hold
   * only the bounds the operands give, drawn again as the facts grow
   * (withBounds), so a witness computes these from the argument and checks
   * the facts on the values.
   */
  readonly computed: ReadonlyMap<SkolemId, Computation>;
  /**
   * The skolems that stand for results of calls taken by declaration, each
   * with the function term whose declaration gave it. No
   * argument determines them, so a world with one has no witness.
   */
  readonly results: ReadonlyMap<SkolemId, Lambda>;
  /**
   * The function terms whose declared effect and range this world took for
   * granted at a call: its verdict holds if theirs do ("modular proved").
   * A contract's wrapper stands for the parameter's function type.
   */
  readonly relies: ReadonlySet<Lambda>;
  /**
   * The skolems that stand for the value of an ascription the
   * verification's own body checked (`z: int := e`, TOfTypeVD), as the
   * authors' Skolemise has it: the value is forgotten, all that is kept is
   * that t accepted it. Nothing is relied on, but no argument determines
   * them either, so a world with one has no witness.
   */
  readonly ascribed: ReadonlySet<SkolemId>;
  /**
   * The skolems that stand for results of calls to an unknown function
   * that `type` holds of, taken as <decides> (callToType in
   * src/declaration.ts). The verdict holds as far as the function keeps
   * its declaration, as for a function type, and no argument determines
   * them, so a world with one has no witness.
   */
  readonly typeResults: ReadonlySet<SkolemId>;
  /** The skolems that stand for the length of a tuple (Skolem.length), for witnesses. */
  readonly lengths: ReadonlySet<SkolemId>;
  /**
   * The tuples a for checked per item kind gave as a summary
   * (sameLengthTuple): as long as the tuple it ran over, which the argument
   * determines, but with items of which only the kinds are kept. A path
   * that asked about such an item has no witness (witnesses). Each with
   * the tuple it ran over, whose length it shares.
   */
  readonly forResults: ReadonlyMap<SkolemId, SkolemId>;
  /**
   * The lengths of the tuples a filtering for gave (boundedTuple in
   * src/world.tuples.ts): at most its tuple's, but no argument fixes how
   * many items the filter keeps, so a path that asks about one has no
   * witness.
   */
  readonly boundedLengths: ReadonlySet<SkolemId>;
  /**
   * The results of calls taken by declaration inside a round of a for
   * checked per item kind: whether such a call returns is a case of its
   * round, not a question for the world (src/machine.ts).
   */
  readonly roundResults: ReadonlySet<SkolemId>;
  /**
   * The code point of each character skolem `ord` was applied to: an
   * integer skolem equal to it in the facts, which hold characters as their
   * code points (characterTerm). One per character, so `ord(c)` twice is
   * one integer.
   */
  readonly ords: ReadonlyMap<SkolemId, SkolemId>;
  /** The answers to "noFailingCase" questions, by `tuple@base`. */
  readonly failingCases: ReadonlyMap<string, boolean>;
  /**
   * Whether the world summarises a tuple of unknown length: it read items at
   * two indices that are not constants (the solver keeps no count of
   * distinct indices: three different indices below 2 are not found unsat),
   * or an append's second part at a computed index (related to the first
   * part's length only by bounds). Such a world may describe no argument: a
   * finding from it stands only with a concrete example (src/verify.ts).
   */
  readonly summarised: boolean;
  /**
   * Why the world cannot be trusted, when a fact it needed for itself (a
   * length is at least 0, an index is below it) was more than the solver
   * holds (src/solver.ts drops a fact past its variable cap). The machine
   * abandons such a world.
   */
  readonly lost: string | null;
}

/**
 * The world of every store under one verify branch. It is replaced, never
 * shared, when the world splits: each copy's stores point at a holder of
 * their own.
 */
export interface WorldHolder {
  current: World;
  /**
   * Whether a step of the world read a cell the verified function captures
   * while it was unbound (Store.opens): the world ran on what a call made
   * once it is bound does not see, and says nothing (open-capture in
   * src/verify.ts). Kept by every copy of the world.
   */
  readsOpen: boolean;
}

/** The skolem a verify matches its function's parameter against. */
export const ARGUMENT: SkolemId = 0;

export function newWorld(argumentName: string): World {
  return {
    facts: noFacts,
    skolems: new Map([[ARGUMENT, unknownSkolem(argumentName)]]),
    next: ARGUMENT + 1,
    assumed: [],
    asked: [],
    computed: new Map(),
    results: new Map(),
    relies: new Set(),
    ascribed: new Set(),
    typeResults: new Set(),
    lengths: new Set(),
    forResults: new Map(),
    boundedLengths: new Set(),
    roundResults: new Set(),
    failingCases: new Map(),
    ords: new Map(),
    summarised: false,
    lost: null,
  };
}

export function unknownSkolem(name: string, kinds: ReadonlySet<Kind> = everyKind): Skolem {
  // A name made from printed values (`g[x]`, `x * 2`) names its skolems plainly.
  return {
    name: unmarked(name),
    kinds,
    items: null,
    notLengths: new Set(),
    returned: null,
    type: null,
    length: null,
    known: [],
    every: everyKind,
    segments: null,
    constant: null,
    same: null,
    allowed: null,
  };
}

export function skolemAt(world: World, id: SkolemId): Skolem {
  const skolem = world.skolems.get(id);
  if (skolem === undefined) throw new Error(`Unknown skolem: ${id}`);
  return skolem;
}

export const ZERO: Term = { variable: null, offset: 0n };

export function constant(value: bigint): Term {
  return { variable: null, offset: value };
}

export function shifted(term: Term, by: bigint): Term {
  return { variable: term.variable, offset: term.offset + by };
}

/**
 * The result of arithmetic the facts cannot express as a term, as the
 * authors' fresh `r` with `r = op[gv]`: a new integer skolem with the bounds
 * the operands' bounds imply. Those are consequences of what the world
 * already assumes, so they exclude no argument; whatever else is true of the
 * result is left open, which is sound: it may be any integer within them.
 * Where the bounds fix it (`x - y` under `x = y` is between 0 and 0), the
 * skolem reads as that integer wherever it is used (resolveSkolem), so no
 * case here folds it.
 */
export function computedInteger(
  world: World,
  name: string,
  computation: Computation,
): [World, Extract<Value, { kind: "skolem" }>] {
  const id = world.next;
  const skolems = new Map(world.skolems).set(id, unknownSkolem(name, new Set<Kind>(["int"])));
  const computed = new Map(world.computed).set(id, computation);
  // The result is new, so its bounds contradict the facts only where those
  // already cannot hold together, unnoticed (the solver is incomplete for
  // disequalities). Knowing less is sound: the bounds are then left out.
  const facts = withBounds(world.facts, new Map([[id, computation]])) ?? world.facts;
  return [
    { ...world, facts, skolems, next: id + 1, computed },
    { kind: "skolem", id, offset: 0n },
  ];
}

/**
 * The facts with the bounds they imply for each computed skolem, or null
 * when a bound contradicts them. A computed skolem keeps its defining
 * equation (World.computed), so the bounds are drawn again whenever the
 * facts grow: `z := x + y` made before `x >= 0` and `y >= 0` are assumed is
 * known to be at least 0 after them. A bound is a consequence of the facts
 * and the equation, so adding it excludes no argument, and a contradiction
 * means no argument satisfies the facts at all.
 *
 * One pass, each skolem after its operands (ids ascend). Not a fixpoint: a
 * bound on a result can tighten an operand through the zone, and so another
 * result, without end where the facts cannot hold (`z = x + z` with
 * `x >= 1`). Stopping early only knows less.
 */
export function withBounds(
  facts: Facts,
  computed: ReadonlyMap<SkolemId, Computation>,
): Facts | null {
  let bounded = facts;
  for (const [id, computation] of [...computed].sort(([a], [b]) => a - b)) {
    for (const implied of impliedBounds(bounded, { variable: id, offset: 0n }, computation)) {
      const next = assumeFacts(bounded, implied);
      if (next === "unsat") return null;
      bounded = next;
    }
  }
  return bounded;
}

/**
 * What the operands' bounds say of `result = left op right`, as difference
 * constraints: its own bounds, and its distance from an operand where the
 * other's sign gives one (`x + y >= x` under `y >= 0`, `x * 2 >= x` under
 * `x >= 0`).
 */
function impliedBounds(facts: Facts, result: Term, computation: Computation): Comparison[] {
  const { operator, left, right } = computation;
  const l = difference(facts, left, ZERO);
  const r = difference(facts, right, ZERO);
  const found: Comparison[] = [];
  const atLeast = (low: Term): void => {
    found.push({ left: low, relation: "<=", right: result });
  };
  const atMost = (high: Term): void => {
    found.push({ left: result, relation: "<=", right: high });
  };
  switch (operator) {
    case "+":
      // result - left = right, and the same with the operands swapped.
      if (r.min !== null) atLeast(shifted(left, r.min));
      if (r.max !== null) atMost(shifted(left, r.max));
      if (l.min !== null) atLeast(shifted(right, l.min));
      if (l.max !== null) atMost(shifted(right, l.max));
      break;
    case "-": {
      const whole = difference(facts, left, right);
      if (whole.min !== null) atLeast(constant(whole.min));
      if (whole.max !== null) atMost(constant(whole.max));
      // result - left = -right
      if (r.max !== null) atLeast(shifted(left, -r.max));
      if (r.min !== null) atMost(shifted(left, -r.min));
      break;
    }
    case "*": {
      const nonNegative = (side: typeof l): boolean => side.min !== null && side.min >= 0n;
      const nonPositive = (side: typeof l): boolean => side.max !== null && side.max <= 0n;
      if (l.min !== null && l.max !== null && r.min !== null && r.max !== null) {
        const corners = [l.min * r.min, l.min * r.max, l.max * r.min, l.max * r.max];
        atLeast(constant(corners.reduce((a, b) => (a < b ? a : b))));
        atMost(constant(corners.reduce((a, b) => (a > b ? a : b))));
      } else {
        // With an open side only the signs say something.
        if (l.min !== null && r.min !== null && l.min >= 0n && r.min >= 0n) {
          atLeast(constant(l.min * r.min));
        }
        if (l.max !== null && r.max !== null && l.max <= 0n && r.max <= 0n) {
          atLeast(constant(l.max * r.max));
        }
        if (l.min !== null && r.max !== null && l.min >= 0n && r.max <= 0n) {
          atMost(constant(l.min * r.max));
        }
        if (l.max !== null && r.min !== null && l.max <= 0n && r.min >= 0n) {
          atMost(constant(l.max * r.min));
        }
      }
      // Times at least 1, a value moves away from zero or stays.
      for (const [term, own, other] of [
        [left, l, r],
        [right, r, l],
      ] as const) {
        if (other.min === null || other.min < 1n) continue;
        if (nonNegative(own)) atLeast(term);
        if (nonPositive(own)) atMost(term);
      }
      break;
    }
    default:
      unreachable(operator);
  }
  return found;
}

/** The largest code point, U+10FFFF: `ord` of any character is at most it. */
export const MAX_CODE_POINT = 0x10ffffn;

/**
 * Whether the skolem is known to be a character. The facts then hold it as
 * its code point: `x = 'a'` is `x = 97`, and two such skolems are an
 * ordinary equation (`x = y`, `x ≠ y`), as the authors' solver relates its
 * ground values. Characters and integers never meet in one equation: their
 * kinds differ, so the equation fails before it reaches the facts.
 */
export function isCharacter(world: World, id: SkolemId): boolean {
  const { kinds } = skolemAt(world, id);
  return kinds.size === 1 && kinds.has("char");
}

/** A character as a term for the facts: its code point. */
export function characterTerm(value: string): Term {
  return { variable: null, offset: BigInt(value.codePointAt(0) ?? 0) };
}

/** A skolem as an integer term for the facts; only meaningful once it is an int or a char. */
export function integerTerm(value: Extract<Value, { kind: "skolem" | "integer" }>): Term {
  return value.kind === "integer"
    ? { variable: null, offset: value.value }
    : { variable: value.id, offset: value.offset };
}

/** `n = k`, for a length skolem n. */
export function lengthIs(length: SkolemId, value: number): Comparison {
  return { left: { variable: length, offset: 0n }, relation: "=", right: constant(BigInt(value)) };
}

/**
 * The world with a fact it needs for itself, not a question's answer: a
 * length is at least 0, an index is below it. Where the solver cannot hold
 * it (past its variable cap it drops the fact), the world says so
 * (World.lost) and is abandoned: knowing less there could let a later
 * question run on without end.
 */
export function withFact(world: World, comparison: Comparison): World | "unsat" {
  const assumed = assumeFacts(world.facts, comparison);
  if (assumed === "unsat") return "unsat";
  const facts = withBounds(assumed, world.computed);
  if (facts === null) return "unsat";
  if (askFacts(facts, comparison) !== "true") {
    const lost = world.lost ?? `The solver cannot hold ${comparisonText(world, comparison)}.`;
    return { ...world, facts, lost };
  }
  return { ...world, facts };
}

/** A new skolem in the world, of these kinds. */
export function freshSkolem(
  world: World,
  name: string,
  kinds: ReadonlySet<Kind>,
): [World, SkolemId] {
  const id = world.next;
  return [
    { ...world, skolems: new Map(world.skolems).set(id, unknownSkolem(name, kinds)), next: id + 1 },
    id,
  ];
}

export function withSkolem(world: World, id: SkolemId, skolem: Skolem): World {
  return { ...world, skolems: new Map(world.skolems).set(id, skolem) };
}

/** The kinds a skolem may still be. */
export function kindsOf(world: World, id: SkolemId): ReadonlySet<Kind> {
  return skolemAt(world, id).kinds;
}

/**
 * The source's name for a part of the argument, from the variable a pattern
 * matches it with: `x` for the `x'` of `(x: int)`. Null where the source
 * gives it none (the parser's `'1` for `:int`, or a machine's own cell), so
 * a path condition never shows a name the reader did not write: the part is
 * then called by its place, `argument` or `argument.0`.
 */
export function partName(variable: string): string | null {
  if (variable.startsWith("'") || variable.startsWith("$")) return null;
  return variable.replace(/'$/, "");
}

/** `x + 1`, `x - 2`, or `x`: a skolem as traces and path conditions show it. */
export function skolemText(world: World, id: SkolemId, offset: bigint): string {
  const { name } = skolemAt(world, id);
  if (offset === 0n) return name;
  return offset > 0n ? `${name} + ${offset}` : `${name} - ${-offset}`;
}

/**
 * A skolem as a printed value shows it: its name between `⟨` and `⟩`, as an
 * unknown variable is printed `?x#3`. The marks tell a constant nothing
 * binds from source text and from a logic variable, so the debugger can draw
 * it as such; path conditions name skolems plainly.
 */
export function markedSkolemText(world: World, id: SkolemId, offset: bigint): string {
  const name = `⟨${skolemAt(world, id).name}⟩`;
  if (offset === 0n) return name;
  return offset > 0n ? `${name} + ${offset}` : `${name} - ${-offset}`;
}

/** A printed text with its skolems named plainly, as path conditions and diagnostics do. */
export function unmarked(text: string): string {
  return text.replace(/[⟨⟩]/g, "");
}

export function termText(world: World, term: Term): string {
  return term.variable === null
    ? String(term.offset)
    : skolemText(world, term.variable, term.offset);
}

/**
 * A comparison as a path condition shows it, `x > 5`, `x ≠ y`: an
 * equation between characters shows its constant as one, `x = 'a'`.
 */
export function comparisonText(world: World, comparison: Comparison): string {
  const { left, relation, right } = comparison;
  const shown = relation === "!=" ? "≠" : relation;
  // An equation between characters shows its constant as one: x = 'a'.
  const characters = [left, right].some(
    (term) => term.variable !== null && isCharacter(world, term.variable),
  );
  const text = (term: Term): string =>
    characters && term.variable === null
      ? charText(String.fromCodePoint(Number(term.offset)))
      : termText(world, term);
  return `${text(left)} ${shown} ${text(right)}`;
}

export const kindText: Readonly<Record<Kind, string>> = {
  int: "an integer",
  char: "a character",
  tuple: "a tuple",
  function: "a function",
  reference: "a reference",
};
