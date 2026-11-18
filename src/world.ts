/*
 * A world: one copy of a verification (docs/verify.md), as the
 * authors' `verify(R; A){ … }` carries its skolems R and assumptions A.
 *
 * A skolem is an unknown constant, so what is assumed about it holds
 * everywhere in the copy, in every branch and nested search: the assumptions
 * are not a branch's, they are the world's. They are kept apart from the
 * skolem values themselves, which stay plain data that any store can hold.
 *
 * An operation asks the world a question about a skolem. The world answers
 * when its assumptions settle it; otherwise the machine splits the world in
 * two, one copy per answer, and a copy whose assumptions cannot hold together
 * is discharged (the authors' VUnsat).
 */
import {
  ask as askFacts,
  assume as assumeFacts,
  forget as forgetFacts,
  comparisons,
  difference,
  holds,
  negate,
  noFacts,
  valueOf,
  variables,
} from "./solver.ts";
import type { Comparison, Facts, Term } from "./solver.ts";
import { unreachable } from "./ast.ts";
import { charText, literalCodePoints, stringText, tokenize } from "./lexer.ts";
import { ParseError } from "./source.ts";
import {
  cellFacts,
  cellPhrase,
  contains,
  endsWithin,
  everywhere,
  hull,
  meets,
  meetsCell,
  subtract,
} from "./cells.ts";
import type { Cell, Intervals } from "./cells.ts";
import type { ArithmeticOperator } from "./ast.ts";
import type { Lambda, SkolemId, Value } from "./runtime.ts";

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
interface KnownItem {
  readonly index: Term;
  readonly item: SkolemId;
}

interface Skolem {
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
    roundResults: new Set(),
    failingCases: new Map(),
    ords: new Map(),
    summarised: false,
    lost: null,
  };
}

function unknownSkolem(name: string, kinds: ReadonlySet<Kind> = everyKind): Skolem {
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

function skolemAt(world: World, id: SkolemId): Skolem {
  const skolem = world.skolems.get(id);
  if (skolem === undefined) throw new Error(`Unknown skolem: ${id}`);
  return skolem;
}

const ZERO: Term = { variable: null, offset: 0n };

function constant(value: bigint): Term {
  return { variable: null, offset: value };
}

function shifted(term: Term, by: bigint): Term {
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
function withBounds(facts: Facts, computed: ReadonlyMap<SkolemId, Computation>): Facts | null {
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

/**
 * A new skolem for the result of a call taken by its declaration, the
 * authors' `sk` of Skolemise: any value at all, of which the
 * callee's range, run on it, says more. The world then relies on `callee`.
 */
export function resultSkolem(world: World, name: string, callee: Lambda): [World, SkolemId] {
  const id = world.next;
  return [
    {
      ...world,
      skolems: new Map(world.skolems).set(id, unknownSkolem(name)),
      next: id + 1,
      results: new Map(world.results).set(id, callee),
      relies: new Set(world.relies).add(callee),
    },
    id,
  ];
}

/**
 * A new skolem for the result of a call to an unknown type
 * (World.typeResults). Each call has its own result, and its own "returns",
 * so a call written alike again is numbered: `t[x]`, then `t[x] (call 2)`,
 * and the path condition does not read `t[x] returns, t[x] fails`.
 */
export function typeResultSkolem(world: World, name: string): [World, SkolemId] {
  const id = world.next;
  const plain = unmarked(name);
  const earlier = [...world.typeResults].filter(
    (result) =>
      skolemAt(world, result).name === plain ||
      skolemAt(world, result).name.startsWith(`${plain} (call `),
  ).length;
  const numbered = earlier === 0 ? name : `${name} (call ${earlier + 1})`;
  return [
    {
      ...world,
      skolems: new Map(world.skolems).set(id, unknownSkolem(numbered)),
      next: id + 1,
      typeResults: new Set(world.typeResults).add(id),
    },
    id,
  ];
}

/** The world, knowing this call's result was made in a round of a for checked per item kind. */
export function inRound(world: World, result: SkolemId): World {
  return { ...world, roundResults: new Set(world.roundResults).add(result) };
}

/** A built-in type a declared range may be, which says only what kind its value is. */
export type KindRange = "int" | "char" | "tuple" | "string" | "any";

/**
 * The result of a call taken by declaration, narrowed to what a range of a
 * built-in type accepts, as running the range on it would conclude: its
 * kind, and for `string` that every item is a character. Used inside a
 * round of a for checked per item kind, where running the range would ask
 * the world about a value the round made (docs/departures.md).
 */
export function narrowedResult(world: World, id: SkolemId, range: KindRange): World {
  const skolem = skolemAt(world, id);
  const only = (kind: Kind): ReadonlySet<Kind> =>
    new Set([...skolem.kinds].filter((k) => k === kind));
  switch (range) {
    case "any":
      return world;
    case "int":
    case "char":
    case "tuple":
      return withSkolem(world, id, { ...skolem, kinds: only(range) });
    case "string":
      return withSkolem(world, id, {
        ...skolem,
        kinds: only("tuple"),
        every: new Set([...skolem.every].filter((kind) => kind === "char")),
      });
  }
}

/** The largest code point, U+10FFFF: `ord` of any character is at most it. */
export const MAX_CODE_POINT = 0x10ffffn;

/**
 * `ord(c)` of a character skolem: an integer skolem equal to c in the
 * facts, which hold a character as its code point, and between 0 and
 * MAX_CODE_POINT, as every code point is (World.ords). The same one for
 * the same character. "unsat" where the facts already put c outside that
 * range, which no character is.
 */
export function codePointOf(world: World, character: SkolemId): [World, SkolemId] | "unsat" {
  const known = world.ords.get(character);
  if (known !== undefined) return [world, known];
  const [made, id] = freshSkolem(
    world,
    `ord(${skolemAt(world, character).name})`,
    new Set<Kind>(["int"]),
  );
  const point: Term = { variable: id, offset: 0n };
  let next: World | "unsat" = withFact(made, {
    left: point,
    relation: "=",
    right: { variable: character, offset: 0n },
  });
  if (next !== "unsat") next = withFact(next, { left: ZERO, relation: "<=", right: point });
  if (next !== "unsat") {
    next = withFact(next, { left: point, relation: "<=", right: constant(MAX_CODE_POINT) });
  }
  if (next === "unsat") return next;
  return [{ ...next, ords: new Map(next.ords).set(character, id) }, id];
}

/** A new skolem for an ascription's value (World.ascribed). */
export function ascribedSkolem(world: World, name: string): [World, SkolemId] {
  const id = world.next;
  return [
    {
      ...world,
      skolems: new Map(world.skolems).set(id, unknownSkolem(name)),
      next: id + 1,
      ascribed: new Set(world.ascribed).add(id),
    },
    id,
  ];
}

/**
 * Whether the world took for a known value the result of an unknown function
 * behind a function type, where the type lets it be more than an integer,
 * or of an unknown function `type` holds of, whose result may be anything.
 * A skolem is a known constant; a real function of that type may return a
 * tuple or a function holding an unknown (`q => exists y { (1, y) }` keeps
 * `(:int)<succeeds> => :tuple`), and no verification of the argument stands
 * behind the assumption, as one does for a declared function's results.
 */
export function trustsOpenResult(world: World): boolean {
  const open = (id: SkolemId): boolean => {
    const { kinds } = skolemAt(world, id);
    // An integer or a character is ground: it holds no unknown.
    return !(kinds.size === 1 && (kinds.has("int") || kinds.has("char")));
  };
  // A type declares no range at all: its result may be anything.
  return (
    [...world.results].some(([id, callee]) => callee.declared?.contract === true && open(id)) ||
    [...world.typeResults].some(open)
  );
}

/**
 * Whether the skolem is the verification's argument or a part of it (an
 * item of the tuple it is assumed to be), not something computed or
 * returned by a call.
 */
export function isArgumentPart(world: World, id: SkolemId): boolean {
  const within = (part: SkolemId): boolean => {
    const { items, known } = skolemAt(world, part);
    return part === id || (items ?? []).some(within) || known.some(({ item }) => within(item));
  };
  return within(ARGUMENT);
}

/** The world, relying on one more function term's declaration. */
export function relying(world: World, callee: Lambda): World {
  return world.relies.has(callee) ? world : { ...world, relies: new Set(world.relies).add(callee) };
}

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

/**
 * A skolem as the value the assumptions make it: its tuple of skolems, or
 * the integer or character the facts fix it to (`z = 666` makes `708 - z`
 * computable, the authors' test Dec8a). Otherwise the skolem itself.
 */
export function resolveSkolem(world: World, value: Extract<Value, { kind: "skolem" }>): Value {
  const skolem = skolemAt(world, value.id);
  if (skolem.constant !== null) return skolem.constant;
  if (skolem.items !== null) {
    return {
      kind: "tuple",
      items: skolem.items.map((id): Value => ({ kind: "skolem", id, offset: 0n })),
    };
  }
  const fixed = valueOf(world.facts, integerTerm(value));
  if (fixed === null) return value;
  // The facts hold characters as code points: a character skolem fixed by
  // them reads as that character.
  return isCharacter(world, value.id)
    ? { kind: "char", value: String.fromCodePoint(Number(fixed)) }
    : { kind: "integer", value: fixed };
}

/** What the assumptions say of a question: it holds, it does not, or either may be. */
export function ask(world: World, question: Question): "true" | "false" | "unknown" {
  switch (question.kind) {
    case "compare":
      return askFacts(world.facts, question.comparison);
    case "is": {
      const { kinds } = skolemAt(world, question.skolem);
      if (!kinds.has(question.is)) return "false";
      return kinds.size === 1 ? "true" : "unknown";
    }
    case "tuple": {
      const skolem = skolemAt(world, question.skolem);
      if (skolem.items !== null) return skolem.items.length === question.length ? "true" : "false";
      if (skolem.segments !== null) throw new Error("An append's length is asked of its parts.");
      if (!skolem.kinds.has("tuple") || skolem.notLengths.has(question.length)) return "false";
      // Its known items are at different indices below its length.
      if (question.length < skolem.known.length) return "false";
      if (skolem.length === null) return "unknown";
      return askFacts(world.facts, lengthIs(skolem.length, question.length));
    }
    case "every":
      return askEvery(world, question.skolem, question.kinds);
    case "returns": {
      const { returned } = skolemAt(world, question.skolem);
      return returned === null ? "unknown" : returned ? "true" : "false";
    }
    case "someInCell":
      return askSomeInCell(world, question.skolem, question.is, question.cell);
    case "noFailingCase": {
      const answered = world.failingCases.get(failingCaseKey(question));
      return answered === undefined ? "unknown" : answered ? "true" : "false";
    }
    case "type": {
      const { kinds, type } = skolemAt(world, question.skolem);
      if (!kinds.has("function")) return "false";
      return type === null ? "unknown" : type ? "true" : "false";
    }
  }
}

/** The world with one more assumption: the question's answer. "unsat" when none satisfies it. */
export function assume(world: World, question: Question, answer: boolean): World | "unsat" {
  const assumed = assumeOnly(world, question, answer);
  // A length the facts now fix makes its tuple one of known items; an item
  // whose kind is now known keeps to the values its tuple's items may be.
  return assumed === "unsat" ? assumed : respectAllowed(materialiseFixed(assumed));
}

function assumeOnly(world: World, question: Question, answer: boolean): World | "unsat" {
  const assumed = [...world.assumed, questionText(world, question, answer)];
  const asked = [...world.asked, { question, answer }];
  switch (question.kind) {
    case "compare": {
      const comparison = answer ? question.comparison : negate(question.comparison);
      const assumedFacts = assumeFacts(world.facts, comparison);
      if (assumedFacts === "unsat") return "unsat";
      // What is now known of an operand is known of what was computed from it.
      const facts = withBounds(assumedFacts, world.computed);
      return facts === null ? "unsat" : { ...world, facts, assumed, asked };
    }
    case "is": {
      const skolem = skolemAt(world, question.skolem);
      const kinds = new Set([...skolem.kinds].filter((kind) => (kind === question.is) === answer));
      if (kinds.size === 0) return "unsat";
      const skolems = new Map(world.skolems).set(question.skolem, { ...skolem, kinds });
      return { ...world, skolems, assumed, asked };
    }
    case "tuple": {
      const skolem = skolemAt(world, question.skolem);
      if (skolem.segments !== null) throw new Error("An append's length is asked of its parts.");
      if (skolem.length !== null) {
        // The length is a fact: the tuple's items are made once the facts
        // fix it and every known item's index (materialiseFixed).
        if (answer && (!skolem.kinds.has("tuple") || question.length < skolem.known.length)) {
          return "unsat";
        }
        const fact = lengthIs(skolem.length, question.length);
        const withAnswer = withFact(world, answer ? fact : negate(fact));
        if (withAnswer === "unsat") return "unsat";
        const notLengths = answer
          ? skolem.notLengths
          : new Set(skolem.notLengths).add(question.length);
        const kinds = answer ? new Set<Kind>(["tuple"]) : skolem.kinds;
        const skolems = new Map(withAnswer.skolems).set(question.skolem, {
          ...skolem,
          kinds,
          notLengths,
        });
        const next = { ...withAnswer, skolems, assumed, asked };
        return answer ? materialise(next, question.skolem, question.names) : next;
      }
      if (!answer) {
        const notLengths = new Set(skolem.notLengths).add(question.length);
        const skolems = new Map(world.skolems).set(question.skolem, { ...skolem, notLengths });
        return { ...world, skolems, assumed, asked };
      }
      if (!skolem.kinds.has("tuple") || skolem.notLengths.has(question.length)) return "unsat";
      if (skolem.known.length > 0) throw new Error("A tuple with known items has a length.");
      const skolems = new Map(world.skolems);
      const items: SkolemId[] = [];
      for (let index = 0; index < question.length; index++) {
        const id = world.next + index;
        items.push(id);
        skolems.set(
          id,
          unknownSkolem(question.names[index] ?? `${skolem.name}.${index}`, skolem.every),
        );
      }
      skolems.set(question.skolem, { ...skolem, kinds: new Set<Kind>(["tuple"]), items });
      let made: World | "unsat" = {
        ...world,
        skolems,
        next: world.next + question.length,
        assumed,
        asked,
      };
      for (const item of items)
        if (made !== "unsat") made = inheritAllowed(made, question.skolem, item);
      return made;
    }
    case "returns": {
      const skolem = skolemAt(world, question.skolem);
      if (skolem.returned !== null && skolem.returned !== answer) return "unsat";
      const skolems = new Map(world.skolems).set(question.skolem, { ...skolem, returned: answer });
      return { ...world, skolems, assumed, asked };
    }
    case "type": {
      // Not a type: a function declared <iterates>, as `type` is asked only
      // of a function. A type is a function.
      const skolem = skolemAt(world, question.skolem);
      if (!skolem.kinds.has("function") || (skolem.type !== null && skolem.type !== answer)) {
        return "unsat";
      }
      const kinds = answer ? new Set<Kind>(["function"]) : skolem.kinds;
      const skolems = new Map(world.skolems).set(question.skolem, {
        ...skolem,
        kinds,
        type: answer,
      });
      return { ...world, skolems, assumed, asked };
    }
    case "every": {
      const next = answer
        ? everyItemIs(world, question.skolem, question.kinds)
        : someItemIsNot(world, question.skolem, question.kinds);
      return next === "unsat" ? next : { ...next, assumed, asked };
    }
    case "someInCell": {
      const next = answer
        ? someInCellIs(world, question.skolem, question.is, question.cell)
        : noneInCell(world, question.skolem, question.is, question.cell);
      return next === "unsat" ? next : { ...next, assumed, asked };
    }
    case "noFailingCase": {
      const key = failingCaseKey(question);
      const earlier = world.failingCases.get(key);
      if (earlier !== undefined && earlier !== answer) return "unsat";
      return {
        ...world,
        failingCases: new Map(world.failingCases).set(key, answer),
        assumed,
        asked,
      };
    }
  }
}

function failingCaseKey(question: Extract<Question, { kind: "noFailingCase" }>): string {
  return `${question.skolem}@${question.base}`;
}

// Tuples of unknown length (docs/verify.md, "Tuples of unknown length").

/** How the world knows a skolem tuple's items. */
export type TupleModel =
  /** A tuple of known length: its items. */
  | { readonly kind: "items"; readonly items: readonly SkolemId[] }
  /** An append: the tuples appended, none an append itself. */
  | { readonly kind: "segments"; readonly segments: readonly SkolemId[] }
  /** A tuple of unknown length: its length once made, the items read at an index, and the kinds of the others. */
  | {
      readonly kind: "unknown";
      readonly length: SkolemId | null;
      readonly known: readonly KnownItem[];
      readonly every: ReadonlySet<Kind>;
      /** Every item is this skolem (Skolem.same), or null. */
      readonly same: SkolemId | null;
    };

export function tupleModel(world: World, id: SkolemId): TupleModel {
  const skolem = skolemAt(world, id);
  if (skolem.items !== null) return { kind: "items", items: skolem.items };
  if (skolem.segments !== null) return { kind: "segments", segments: skolem.segments };
  return {
    kind: "unknown",
    length: skolem.length,
    known: skolem.known,
    every: skolem.every,
    same: skolem.same,
  };
}

/** `n = k`, for a length skolem n. */
function lengthIs(length: SkolemId, value: number): Comparison {
  return { left: { variable: length, offset: 0n }, relation: "=", right: constant(BigInt(value)) };
}

/**
 * The world with a fact it needs for itself, not a question's answer: a
 * length is at least 0, an index is below it. Where the solver cannot hold
 * it (past its variable cap it drops the fact), the world says so
 * (World.lost) and is abandoned: knowing less there could let a later
 * question run on without end.
 */
function withFact(world: World, comparison: Comparison): World | "unsat" {
  const assumed = assumeFacts(world.facts, comparison);
  if (assumed === "unsat") return "unsat";
  const facts = withBounds(assumed, world.computed);
  if (facts === null) return "unsat";
  if (askFacts(facts, comparison) !== "true") {
    const lost =
      world.lost ??
      `The solver cannot hold ${questionText(world, { kind: "compare", comparison }, true)}.`;
    return { ...world, facts, lost };
  }
  return { ...world, facts };
}

/** A new skolem in the world, of these kinds. */
function freshSkolem(world: World, name: string, kinds: ReadonlySet<Kind>): [World, SkolemId] {
  const id = world.next;
  return [
    { ...world, skolems: new Map(world.skolems).set(id, unknownSkolem(name, kinds)), next: id + 1 },
    id,
  ];
}

function withSkolem(world: World, id: SkolemId, skolem: Skolem): World {
  return { ...world, skolems: new Map(world.skolems).set(id, skolem) };
}

/**
 * The world where the tuple has a length skolem n, with what is known of it
 * as facts: `n >= 0`, and `n ≠ k` for each length it is assumed not to have.
 * The skolem's own name with `length(…)` around it names n.
 */
export function withLength(world: World, id: SkolemId): [World, SkolemId] | "unsat" {
  const skolem = skolemAt(world, id);
  if (skolem.length !== null) return [world, skolem.length];
  if (skolem.items !== null || skolem.segments !== null) {
    throw new Error("Only a tuple of unknown length gets a length skolem.");
  }
  const [made, length] = freshSkolem(world, `length(${skolem.name})`, new Set<Kind>(["int"]));
  let next: World | "unsat" = {
    ...withSkolem(made, id, { ...skolem, length }),
    lengths: new Set(made.lengths).add(length),
  };
  next = withFact(next, { left: ZERO, relation: "<=", right: { variable: length, offset: 0n } });
  for (const excluded of skolem.notLengths) {
    if (next === "unsat") return next;
    next = withFact(next, negate(lengthIs(length, excluded)));
  }
  return next === "unsat" ? next : [next, length];
}

/**
 * The length of a skolem tuple as a term of the facts: a constant for one
 * of known items, its length skolem otherwise (made here if need be); null
 * for an append, whose length is a sum.
 */
export function lengthTerm(world: World, id: SkolemId): [World, Term] | "unsat" | null {
  const model = tupleModel(world, id);
  if (model.kind === "items") return [world, constant(BigInt(model.items.length))];
  if (model.kind === "segments") return null;
  const made = withLength(world, id);
  return made === "unsat" ? made : [made[0], { variable: made[1], offset: 0n }];
}

/** Names an index as an item's name shows it: `x.0`, `x[i]`, `x[i + 1]`. */
function itemName(world: World, tuple: SkolemId, index: Term): string {
  const { name } = skolemAt(world, tuple);
  return index.variable === null ? `${name}.${index.offset}` : `${name}[${termText(world, index)}]`;
}

/**
 * The world where the tuple of unknown length has a known item at this
 * index, which the caller has found to be in bounds and different from the
 * index of each item already known. The item has the kinds of the tuple's
 * every-item summary, and nothing else is known of it: as any item no
 * question has looked at.
 */
export function withItemAt(world: World, id: SkolemId, index: Term): [World, SkolemId] {
  const skolem = skolemAt(world, id);
  const [made, item] = freshSkolem(world, itemName(world, id, index), skolem.every);
  const known = [...skolem.known, { index, item }];
  const next = withSkolem(made, id, { ...skolem, known });
  const read = { ...next, summarised: next.summarised || distinctUnknowns(skolem.known, index) };
  // A hole of the tuple's values discharges the world: none of its items lies there.
  const kept = inheritAllowed(read, id, item);
  return [kept === "unsat" ? { ...read, lost: read.lost ?? HOLE } : kept, item];
}

/**
 * The tuple of unknown length made one of known items, once the facts fix
 * its length L and the index of each known item: those are its items at
 * their positions, and each other position a fresh skolem with the kinds of
 * the every-item summary. Unchanged otherwise, or past MATERIALISED items.
 */
const MATERIALISED = 64;

function materialise(world: World, id: SkolemId, names: readonly (string | null)[] = []): World {
  const skolem = skolemAt(world, id);
  if (skolem.length === null || skolem.items !== null || skolem.segments !== null) return world;
  const length = valueOf(world.facts, { variable: skolem.length, offset: 0n });
  if (length === null || length < 0n || length > BigInt(MATERIALISED)) return world;
  const positions = new Map<number, SkolemId>();
  for (const { index, item } of skolem.known) {
    const position = valueOf(world.facts, index);
    if (position === null) return world;
    positions.set(Number(position), item);
  }
  let next = world;
  const items: SkolemId[] = [];
  for (let position = 0; position < Number(length); position++) {
    const known = positions.get(position);
    if (known !== undefined) {
      items.push(known);
      continue;
    }
    // Every item one value: it is at each position.
    if (skolem.same !== null) {
      items.push(skolem.same);
      continue;
    }
    const name = names[position] ?? `${skolem.name}.${position}`;
    const [made, item] = freshSkolem(next, name, skolem.every);
    const kept = inheritAllowed(made, id, item);
    next = kept === "unsat" ? { ...made, lost: made.lost ?? HOLE } : kept;
    items.push(item);
  }
  return withSkolem(next, id, { ...skolem, kinds: new Set<Kind>(["tuple"]), items });
}

/** Every tuple whose length and known indices the facts fix, made one of known items. */
function materialiseFixed(world: World): World {
  let next = world;
  for (const [id, skolem] of world.skolems) {
    if (skolem.length !== null && skolem.items === null) next = materialise(next, id);
  }
  return next;
}

/**
 * Whether the facts fix the tuple's length but not the index of each known
 * item: before it is used again, each such index is split on its position,
 * so the tuple can be made one of known items (the solver alone does not
 * find three different indices below 2 impossible). The first index
 * position question still open; "unsat" where an index can take no position
 * (each is refuted, as for three different indices in 1..2 under n = 3); or
 * null.
 */
export function positionQuestion(world: World, id: SkolemId): Question | "unsat" | null {
  const skolem = skolemAt(world, id);
  if (skolem.length === null || skolem.items !== null || skolem.segments !== null) return null;
  const length = valueOf(world.facts, { variable: skolem.length, offset: 0n });
  if (length === null || length > BigInt(MATERIALISED)) return null;
  for (const { index } of skolem.known) {
    if (valueOf(world.facts, index) !== null) continue;
    for (let position = 0n; position < length; position++) {
      const question: Question = {
        kind: "compare",
        comparison: { left: index, relation: "=", right: constant(position) },
      };
      if (askFacts(world.facts, question.comparison) === "unknown") return question;
    }
    // Not fixed, and no position open: none is possible (0 <= index < n).
    return "unsat";
  }
  return null;
}

/** The world with the tuple made one of known items, where its length and indices are fixed. */
export function materialised(world: World, id: SkolemId): World {
  return materialise(world, id);
}

function askEvery(
  world: World,
  id: SkolemId,
  kinds: readonly Kind[],
): "true" | "false" | "unknown" {
  const skolem = skolemAt(world, id);
  if (!skolem.kinds.has("tuple")) return "false";
  const among = (item: SkolemId): boolean =>
    [...skolemAt(world, item).kinds].every((kind) => kinds.includes(kind));
  const items = skolem.items ?? skolem.known.map(({ item }) => item);
  if (items.some((item) => !kinds.some((kind) => skolemAt(world, item).kinds.has(kind)))) {
    return "false";
  }
  if (skolem.segments !== null) throw new Error("Every item of an append is asked of its parts.");
  if (!items.every(among)) return "unknown";
  if (skolem.items !== null) return "true";
  if ([...skolem.every].every((other) => kinds.includes(other))) return "true";
  // Every item is a known one: the length is their number.
  if (
    skolem.length !== null &&
    askFacts(world.facts, lengthIs(skolem.length, skolem.known.length)) === "true"
  ) {
    return "true";
  }
  return "unknown";
}

/**
 * Every item is of one of the kinds: so is each known item, and each item
 * read later. Where no item may be of one, every item is a known one: the
 * length is their number (their indices are different and below it).
 */
function everyItemIs(world: World, id: SkolemId, kinds: readonly Kind[]): World | "unsat" {
  const skolem = skolemAt(world, id);
  if (skolem.segments !== null) throw new Error("Every item of an append is asked of its parts.");
  let next: World = world;
  for (const item of skolem.items ?? skolem.known.map((known) => known.item)) {
    const own = skolemAt(next, item);
    const narrowed = new Set([...own.kinds].filter((kind) => kinds.includes(kind)));
    if (narrowed.size === 0) return "unsat";
    next = withSkolem(next, item, { ...own, kinds: narrowed });
  }
  const every = new Set([...skolem.every].filter((other) => kinds.includes(other)));
  next = withSkolem(next, id, { ...skolem, every });
  if (skolem.items !== null || every.size > 0) return next;
  const made = withLength(next, id);
  if (made === "unsat") return made;
  return withFact(made[0], lengthIs(made[1], skolem.known.length));
}

/**
 * Some item is of none of the kinds. Each known item is of one (the caller
 * asks them first), so it is an item at an index of its own: a fresh index
 * skolem k with `0 <= k < n` and k different from each known index, and an
 * item there of the summary's other kinds.
 */
function someItemIsNot(world: World, id: SkolemId, kinds: readonly Kind[]): World | "unsat" {
  const skolem = skolemAt(world, id);
  if (skolem.segments !== null || skolem.items !== null) {
    throw new Error("Only a tuple of unknown length is asked for an item at an index of its own.");
  }
  for (const { item } of skolem.known) {
    if (![...skolemAt(world, item).kinds].every((kind) => kinds.includes(kind))) {
      throw new Error("Each known item is asked about before every item is.");
    }
  }
  const others = new Set([...skolem.every].filter((other) => !kinds.includes(other)));
  if (others.size === 0) return "unsat";
  return itemOfItsOwn(world, id, others, () => []);
}

/**
 * The world with an item of the tuple of unknown length at an index of its
 * own: a fresh index k with `0 <= k < n`, different from each known index,
 * and an item there of these kinds, with these facts about it (a cell's).
 */
function itemOfItsOwn(
  world: World,
  id: SkolemId,
  kinds: ReadonlySet<Kind>,
  facts: (item: SkolemId) => readonly Comparison[],
): World | "unsat" {
  const skolem = skolemAt(world, id);
  const made = withLength(world, id);
  if (made === "unsat") return made;
  const [withN, length] = made;
  const count = skolem.known.length;
  const [indexed, index] = freshSkolem(
    withN,
    `index(${skolem.name}${count === 0 ? "" : `, ${count + 1}`})`,
    new Set<Kind>(["int"]),
  );
  const at: Term = { variable: index, offset: 0n };
  let next: World | "unsat" = withFact(indexed, { left: ZERO, relation: "<=", right: at });
  if (next !== "unsat") {
    next = withFact(next, { left: at, relation: "<", right: { variable: length, offset: 0n } });
  }
  for (const known of skolem.known) {
    if (next !== "unsat") next = withFact(next, { left: at, relation: "!=", right: known.index });
  }
  if (next === "unsat") return next;
  const [withItem, item] = freshSkolem(next, itemName(next, id, at), kinds);
  const current = skolemAt(withItem, id);
  let read: World | "unsat" = withSkolem(withItem, id, {
    ...current,
    known: [...current.known, { index: at, item }],
  });
  for (const fact of facts(item)) {
    if (read !== "unsat") read = withFact(read, fact);
  }
  if (read !== "unsat") read = inheritAllowed(read, id, item);
  if (read === "unsat") return read;
  return { ...read, summarised: read.summarised || distinctUnknowns(skolem.known, at) };
}

// Value cells of a for checked per item kind (src/cells.ts, src/each.ts).

/** Why a world whose item lies in a hole of its tuple's values is given up. */
const HOLE = "An item of a tuple lies where none of its items may be.";

/** Whether a kind's values lie on the line of the facts: integers, and characters as code points. */
function onLine(kind: Kind): boolean {
  return kind === "int" || kind === "char";
}

/**
 * The item, of the tuple whose item it is, keeping to the values the
 * tuple's items may be (Skolem.allowed): a kind none of them may be is not
 * the item's, and where its kind is known the item lies within the hull of
 * its values. "unsat" where it can be none of them.
 */
function inheritAllowed(world: World, tuple: SkolemId, item: SkolemId): World | "unsat" {
  const { allowed } = skolemAt(world, tuple);
  if (allowed === null) return world;
  const own = skolemAt(world, item);
  const kinds = new Set(
    [...own.kinds].filter((kind) => !onLine(kind) || (allowed.get(kind) ?? everywhere).length > 0),
  );
  if (kinds.size === 0) return "unsat";
  return respectAllowed(withSkolem(world, item, { ...own, kinds, allowed }));
}

/**
 * Each item whose kind is known keeps to the values its tuple's items may
 * be: within their hull as facts, and the world discharged ("unsat") where
 * the facts leave it only values in a hole between them.
 */
function respectAllowed(world: World): World | "unsat" {
  let next = world;
  for (const [id, skolem] of world.skolems) {
    const [kind] = skolem.kinds;
    if (skolem.allowed === null || skolem.kinds.size !== 1 || kind === undefined || !onLine(kind)) {
      continue;
    }
    const set = skolem.allowed.get(kind);
    if (set === undefined) continue;
    const range = hull(set);
    if (range === null) return "unsat";
    const term: Term = { variable: id, offset: 0n };
    const bounds = [
      ...(range.low === null
        ? []
        : [{ left: constant(range.low), relation: "<=" as const, right: term }]),
      ...(range.high === null
        ? []
        : [{ left: term, relation: "<=" as const, right: constant(range.high) }]),
    ];
    for (const bound of bounds) {
      const bounded = withFact(next, bound);
      if (bounded === "unsat") return bounded;
      next = bounded;
    }
    const { min, max } = difference(next.facts, term, ZERO);
    if (!meets(set, min, max)) return "unsat";
  }
  return next;
}

/**
 * Whether some item of the tuple is of the kind and in the cell: yes where
 * a known item surely is, no where the tuple's items may not be there
 * (Skolem.allowed, its every-item kinds), else unknown.
 */
function askSomeInCell(
  world: World,
  id: SkolemId,
  kind: Kind,
  cell: Cell,
): "true" | "false" | "unknown" {
  const skolem = skolemAt(world, id);
  const inCell = (item: SkolemId): boolean => {
    const { kinds } = skolemAt(world, item);
    return (
      kinds.size === 1 &&
      kinds.has(kind) &&
      cellFacts(cell, item).every((fact) => askFacts(world.facts, fact) === "true")
    );
  };
  const items = skolem.items ?? skolem.known.map(({ item }) => item);
  if (items.some(inCell)) return "true";
  if (skolem.items !== null || !skolem.every.has(kind)) return "false";
  return meetsCell(skolem.allowed?.get(kind) ?? everywhere, cell) ? "unknown" : "false";
}

/** Some item is of the kind and in the cell: one at an index of its own. */
function someInCellIs(world: World, id: SkolemId, kind: Kind, cell: Cell): World | "unsat" {
  return itemOfItsOwn(world, id, new Set<Kind>([kind]), (item) => cellFacts(cell, item));
}

/**
 * No item is of the kind and in the cell: the tuple's items may not be
 * there (Skolem.allowed), and none of them is of the kind where nowhere is
 * left for it.
 */
function noneInCell(world: World, id: SkolemId, kind: Kind, cell: Cell): World | "unsat" {
  const skolem = skolemAt(world, id);
  const rest = subtract(skolem.allowed?.get(kind) ?? everywhere, cell);
  const allowed = new Map(skolem.allowed ?? []).set(kind, rest);
  const every =
    rest.length === 0 ? new Set([...skolem.every].filter((other) => other !== kind)) : skolem.every;
  return withSkolem(world, id, { ...skolem, allowed, every });
}

/**
 * A new skolem for a round's item of a kind on the line, lying in a cell:
 * the cell's comparisons are facts from the start. "unsat" where the facts
 * cannot hold them, as for an empty cell.
 */
export function cellItem(
  world: World,
  name: string,
  kind: Kind,
  cell: Cell,
): [World, SkolemId] | "unsat" {
  const [made, id] = freshSkolem(world, name, new Set<Kind>([kind]));
  let next: World | "unsat" = made;
  for (const fact of cellFacts(cell, id)) if (next !== "unsat") next = withFact(next, fact);
  return next === "unsat" ? next : [next, id];
}

/**
 * The world without the facts about a round's item that is no longer run,
 * nor about its code point (World.ords): they speak of a skolem nothing
 * reads any more, and free their places in the solver.
 */
export function forgetItem(world: World, item: SkolemId): World {
  let facts = forgetFacts(world.facts, item);
  const point = world.ords.get(item);
  if (point !== undefined) facts = forgetFacts(facts, point);
  return { ...world, facts };
}

/** The values the items of a tuple may be, by kind, for witnesses (Skolem.allowed). */
export function allowedOf(world: World, id: SkolemId): ReadonlyMap<Kind, Intervals> | null {
  return skolemAt(world, id).allowed;
}

/**
 * Whether an item read at this index makes two known items at indices that
 * are not constants: the facts then keep them apart by a disequality of two
 * unknowns, which the solver does not count (three different indices below
 * 2 are not found unsat). With one such index, or constants only, the
 * solver's answers stay exact (a disequality with a constant sharpens a
 * bound).
 */
function distinctUnknowns(known: readonly KnownItem[], index: Term): boolean {
  return index.variable !== null && known.some((item) => item.index.variable !== null);
}

/**
 * The world marked summarised where an index is a computed integer
 * (World.computed): a product or sum is related to its operands by bounds
 * only, so a split on its position may open a world no argument takes
 * (`(i * 2) = 1`).
 */
export function readAtComputed(world: World, index: Term): World {
  if (world.summarised || index.variable === null || !world.computed.has(index.variable)) {
    return world;
  }
  return { ...world, summarised: true };
}

/** A new skolem for the result of appending these tuples, none an append. */
export function appended(
  world: World,
  name: string,
  segments: readonly SkolemId[],
): [World, SkolemId] {
  const [made, id] = freshSkolem(world, name, new Set<Kind>(["tuple"]));
  const skolem = skolemAt(made, id);
  return [withSkolem(made, id, { ...skolem, segments }), id];
}

// A for checked per item kind (src/each.ts).

/**
 * A new skolem standing for an item of a tuple, of exactly this kind: a for
 * checked per item kind runs its body once on such an item for each kind
 * the tuple's items may be. Nothing else is known of it.
 */
export function kindItem(world: World, name: string, kind: Kind): [World, SkolemId] {
  return freshSkolem(world, name, new Set<Kind>([kind]));
}

/** The kinds a skolem may still be. */
export function kindsOf(world: World, id: SkolemId): ReadonlySet<Kind> {
  return skolemAt(world, id).kinds;
}

/** The skolems a question is about. */
export function questionSkolems(question: Question): SkolemId[] {
  if (question.kind !== "compare") return [question.skolem];
  const { left, right } = question.comparison;
  return [left.variable, right.variable].filter((id) => id !== null);
}

/**
 * A new tuple skolem with as many items as the tuple, each of one of these
 * kinds and nothing else known of it: the result of a for checked per item
 * kind, one item per item of the tuple. For a tuple of unknown length, the
 * two share its length skolem (made here if need be), so a length fact
 * about one is about both, and the result is made one of known items with
 * it (materialiseFixed). For a tuple of known items, its items are fresh.
 * "unsat" where the tuple can have no length.
 */
export function sameLengthTuple(
  world: World,
  tuple: SkolemId,
  name: string,
  kinds: ReadonlySet<Kind>,
): [World, SkolemId] | "unsat" {
  const model = tupleModel(world, tuple);
  switch (model.kind) {
    case "segments":
      throw new Error("A for is checked per item kind only over a tuple of unknown length.");
    case "items": {
      let next = world;
      const items: SkolemId[] = [];
      for (const [position] of model.items.entries()) {
        const [made, item] = freshSkolem(next, `${name}.${position}`, kinds);
        next = made;
        items.push(item);
      }
      const [made, id] = freshSkolem(next, name, new Set<Kind>(["tuple"]));
      const result = withSkolem(made, id, { ...skolemAt(made, id), items, every: kinds });
      return [{ ...result, forResults: new Map(result.forResults).set(id, tuple) }, id];
    }
    case "unknown": {
      const lengthOf = withLength(world, tuple);
      if (lengthOf === "unsat") return lengthOf;
      const [withN, length] = lengthOf;
      const [made, id] = freshSkolem(withN, name, new Set<Kind>(["tuple"]));
      const shared = withSkolem(made, id, { ...skolemAt(made, id), length, every: kinds });
      return [
        { ...materialise(shared, id), forResults: new Map(shared.forResults).set(id, tuple) },
        id,
      ];
    }
  }
}

/**
 * A new tuple skolem as long as the tuple, every item of which is the one
 * value given (Skolem.same): the result of a for checked per item kind
 * whose rounds all give that value, which holds no unknown and nothing the
 * rounds made (`for (c: x) { 1 }`, `{ y + 1 }` on an outer y). Exact: the
 * value is the same on every item. It shares the tuple's length skolem, as
 * sameLengthTuple's result does; for a tuple of known items, it has the
 * value at as many positions. Null where the value has no skolem
 * (skolemFor), "unsat" where the tuple can have no length.
 */
export function sameValueTuple(
  world: World,
  tuple: SkolemId,
  name: string,
  value: Value,
  resolve: (value: Value) => Value,
): [World, SkolemId] | "unsat" | null {
  const itemOf = skolemFor(world, value, resolve);
  if (itemOf === null || itemOf === "unsat") return itemOf;
  const [withItem, item] = itemOf;
  const model = tupleModel(withItem, tuple);
  const every = skolemAt(withItem, item).kinds;
  switch (model.kind) {
    case "segments":
      throw new Error("A for is checked per item kind only over a tuple of unknown length.");
    case "items": {
      const [made, id] = freshSkolem(withItem, name, new Set<Kind>(["tuple"]));
      const items = model.items.map(() => item);
      return [withSkolem(made, id, { ...skolemAt(made, id), items, every, same: item }), id];
    }
    case "unknown": {
      const lengthOf = withLength(withItem, tuple);
      if (lengthOf === "unsat") return lengthOf;
      const [withN, length] = lengthOf;
      const [made, id] = freshSkolem(withN, name, new Set<Kind>(["tuple"]));
      const shared = withSkolem(made, id, { ...skolemAt(made, id), length, every, same: item });
      return [materialise(shared, id), id];
    }
  }
}

/**
 * `index - length` as a term: exact where the length is a constant, else a
 * computed integer (World.computed) with the bounds the zone gives the
 * difference. The same difference is the same skolem, so a step that asks
 * about it and runs again finds the skolem it asked about.
 */
export function indexPast(world: World, index: Term, length: Term): [World, Term] {
  if (length.variable === null) return [world, shifted(index, -length.offset)];
  for (const [id, { operator, left, right }] of world.computed) {
    if (operator === "-" && sameTerm(left, index) && sameTerm(right, length)) {
      return [world, { variable: id, offset: 0n }];
    }
  }
  const [made, difference] = computedInteger(
    world,
    `(${termText(world, index)} - ${termText(world, length)})`,
    { operator: "-", left: index, right: length },
  );
  return [{ ...made, summarised: true }, integerTerm(difference)];
}

function sameTerm(left: Term, right: Term): boolean {
  return left.variable === right.variable && left.offset === right.offset;
}

/**
 * A skolem standing for a known value, so that it can be a part of an
 * append: itself for a skolem, one that reads as the value for an integer
 * or a character (Skolem.constant), one of these items for a tuple. Null for anything else (an
 * unknown, a function, a reference), which no world-side fact describes.
 */
export function skolemFor(
  world: World,
  value: Value,
  resolve: (value: Value) => Value,
): [World, SkolemId] | "unsat" | null {
  const resolved = resolve(value);
  switch (resolved.kind) {
    case "skolem": {
      if (resolved.offset === 0n) return [world, resolved.id];
      const [made, id] = freshSkolem(
        world,
        skolemText(world, resolved.id, resolved.offset),
        new Set<Kind>(["int"]),
      );
      const fixed = withFact(made, {
        left: { variable: id, offset: 0n },
        relation: "=",
        right: integerTerm(resolved),
      });
      return fixed === "unsat" ? fixed : [fixed, id];
    }
    case "integer":
    case "char": {
      // A known value stays one: the skolem reads as it, with no fact.
      const integer = resolved.kind === "integer";
      const [made, id] = freshSkolem(
        world,
        integer ? String(resolved.value) : charText(resolved.value),
        new Set<Kind>([integer ? "int" : "char"]),
      );
      return [withSkolem(made, id, { ...skolemAt(made, id), constant: resolved }), id];
    }
    case "tuple": {
      let next = world;
      const items: SkolemId[] = [];
      for (const item of resolved.items) {
        const made = skolemFor(next, item, resolve);
        if (made === null || made === "unsat") return made;
        [next] = made;
        items.push(made[1]);
      }
      const [made, id] = freshSkolem(next, "(…)", new Set<Kind>(["tuple"]));
      return [withSkolem(made, id, { ...skolemAt(made, id), items }), id];
    }
    default:
      return null;
  }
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

function termText(world: World, term: Term): string {
  return term.variable === null
    ? String(term.offset)
    : skolemText(world, term.variable, term.offset);
}

export const kindText: Readonly<Record<Kind, string>> = {
  int: "an integer",
  char: "a character",
  tuple: "a tuple",
  function: "a function",
  reference: "a reference",
};

/**
 * A text of the machine as a reader of a verdict is shown it, with nothing
 * the source does not write: a skolem without its marks, an unknown
 * variable by its name (`c` for `?c#2`), and `…` for a name the machine
 * made up (the parser's `$1` for an argument that is not a variable, `'u1`
 * inside a function type's wrapper). The machine's own messages keep those
 * for the debugger, which shows the cells they name.
 */
export function readerText(text: string): string {
  // Only the machine's own words are rewritten: a character or string
  // literal ('a', "cost $5") is a value, shown as it is.
  return text
    .split(literalPattern)
    .map((part, index) => (index % 2 === 1 ? part : readerPart(part)))
    .join("");
}

/**
 * A character or string literal as funl prints one (charText, stringText),
 * as RuntimeText matches it: a quote after a name is that name's prime.
 */
const literalPattern = /((?<![\w'])'(?:\\.|[^'\\])'|"(?:[^"\\]|\\.)*")/u;

function readerPart(text: string): string {
  return unmarked(text)
    .replace(/Outer variable \?([^\s#?]+)#\d+/g, (_, name: string) =>
      partName(name) === null
        ? "A value from outside this search that is not known yet"
        : `Outer variable ${name}`,
    )
    .replace(/\?([^\s#?]+)#\d+/g, (_, name: string) =>
      partName(name) === null ? "an intermediate value" : name,
    )
    .replace(/\$\w+/g, "…")
    .replace(/(^|[^\w'])'\w+/g, "$1…");
}

/** An assumption as the path condition lists it: `x > 5`, `x is not an integer`. */
export function questionText(world: World, question: Question, answer: boolean): string {
  switch (question.kind) {
    case "compare": {
      const { left, relation, right } = answer ? question.comparison : negate(question.comparison);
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
    case "is":
      return `${skolemAt(world, question.skolem).name} is ${answer ? "" : "not "}${kindText[question.is]}`;
    case "tuple":
      return `${skolemAt(world, question.skolem).name} is ${answer ? "" : "not "}a tuple of ${question.length}`;
    case "returns":
      return `${skolemAt(world, question.skolem).name} ${answer ? "returns" : "fails"}`;
    case "someInCell": {
      const { name } = skolemAt(world, question.skolem);
      const where = cellPhrase(question.cell, question.is === "char");
      return `${answer ? "some" : "no"} item of ${name} is ${kindText[question.is]} ${where}`;
    }
    case "noFailingCase": {
      const calls = question.callees.join(", ");
      const { name } = skolemAt(world, question.skolem);
      return `the calls ${calls} fail the body on ${answer ? "no" : "some"} item of ${name}`;
    }
    case "type":
      return `${skolemAt(world, question.skolem).name} ${answer ? "is a type" : "is declared <iterates>"}`;
    case "every": {
      const { name, known } = skolemAt(world, question.skolem);
      const kinds = question.kinds.map((kind) => kindText[kind]);
      if (kinds.length === 0) {
        // No item may be: the tuple holds only the items read, which are none.
        if (known.length === 0) return `${name} is ${answer ? "" : "not "}empty`;
        return `${name} has ${answer ? "no items but" : "an item besides"} those read`;
      }
      const last = kinds.at(-1) ?? "";
      const either = kinds.length === 1 ? last : `${kinds.slice(0, -1).join(", ")} or ${last}`;
      const neither =
        kinds.length === 1 ? `not ${last}` : `neither ${kinds.slice(0, -1).join(", ")} nor ${last}`;
      return answer ? `every item of ${name} is ${either}` : `some item of ${name} is ${neither}`;
    }
  }
}

/** What a function's parameter says of every argument it takes, before any assumption. */
export interface ParameterFacts {
  /** The parts annotated `: int`, by name: `x` of `(x: int)`. */
  readonly integers: ReadonlySet<string>;
  /** The parts annotated `: char`, by name: `c` of `(c: char)`. */
  readonly chars: ReadonlySet<string>;
  /** The parts annotated `: string`, by name: `s` of `(s: string)`. */
  readonly strings: ReadonlySet<string>;
  /** The parts annotated `: type`, by name: `t` of `(t: type)`. */
  readonly types: ReadonlySet<string>;
  /** The length of the parameter's tuple pattern; null when it is not one. */
  readonly length: number | null;
}

/**
 * The path condition with only what is worth showing: an assumption the
 * later ones imply is left out (`x <= 5` beside `x <= 3`), and so is one
 * the parameter already says of every argument it takes (`x is an integer`
 * for `x: int`, `c is a character` for `c: char`, `t is a type` for `t: type`, `argument is a tuple of 2` for
 * `(x, y)`), and so is `t is a function` beside `t is a type` or `t is
 * declared <iterates>`, and `x is a character` beside `x = 'a'` (`x ≠ 'b'`
 * there goes with the comparisons). It describes the
 * same arguments of the function as the whole condition does. Comparisons
 * are compared with each other only, not with the bounds of what was
 * computed: leaving one in is harmless.
 */
export function minimalCondition(world: World, parameter: ParameterFacts): string[] {
  const steps = world.asked.map((step, index) => ({ ...step, text: world.assumed[index] ?? "" }));
  const comparison = (step: (typeof steps)[number]): Comparison | null => {
    if (step.question.kind !== "compare") return null;
    return step.answer ? step.question.comparison : negate(step.question.comparison);
  };
  let kept = steps;
  // Earliest first: a bound is dropped for the tighter one assumed after it.
  for (const step of steps) {
    const own = comparison(step);
    if (own === null) continue;
    let others: Facts | "unsat" = noFacts;
    for (const other of kept) {
      const fact = other === step ? null : comparison(other);
      if (fact !== null && others !== "unsat") others = assumeFacts(others, fact);
    }
    if (others !== "unsat" && askFacts(others, own) === "true") {
      kept = kept.filter((other) => other !== step);
    }
  }
  // "t is a type" and "t is declared <iterates>" each say t is a function.
  const functions = new Set(
    steps.flatMap(({ question }) => (question.kind === "type" ? [question.skolem] : [])),
  );
  // What `t: type` says of every argument the function takes.
  const typed = (id: SkolemId): boolean =>
    isArgumentPart(world, id) && parameter.types.has(skolemAt(world, id).name);
  // `x = 'a'` says x is a character: the facts fix it to one.
  const fixedCharacter = (id: SkolemId): boolean =>
    isCharacter(world, id) && valueOf(world.facts, { variable: id, offset: 0n }) !== null;
  return kept
    .filter(({ question, answer }) => {
      if (!answer) return true;
      if (question.kind === "is" && question.is === "char" && fixedCharacter(question.skolem)) {
        return false;
      }
      if (question.kind === "is" && question.is === "function") {
        return !functions.has(question.skolem) && !typed(question.skolem);
      }
      if (question.kind === "type") return !typed(question.skolem);
      // What `s: string` says: s is a tuple, every item a character.
      const stringPart = (id: SkolemId): boolean =>
        isArgumentPart(world, id) && parameter.strings.has(skolemAt(world, id).name);
      if (question.kind === "is" && question.is === "tuple" && stringPart(question.skolem)) {
        return false;
      }
      if (
        question.kind === "every" &&
        question.kinds.length === 1 &&
        question.kinds[0] === "char" &&
        stringPart(question.skolem)
      ) {
        return false;
      }
      if (question.kind === "is" && (question.is === "int" || question.is === "char")) {
        const annotated = question.is === "int" ? parameter.integers : parameter.chars;
        return !(
          isArgumentPart(world, question.skolem) &&
          annotated.has(skolemAt(world, question.skolem).name)
        );
      }
      if (question.kind === "tuple") {
        return !(question.skolem === ARGUMENT && question.length === parameter.length);
      }
      return true;
    })
    .map((step) => step.text);
}

/** Witnesses drawn from one world: near zero, at each end of its bounds, and inside. */
const WITNESSES = 4;
/** Assignments tried for one witness before giving up on it. */
const WITNESS_TRIES = 20_000;
/** How far past a bound, or from zero, a witness goes where nothing bounds it. */
const WITNESS_REACH = 50n;

export type Witnesses =
  | { readonly kind: "found"; readonly arguments: readonly string[] }
  /** No argument can be written for the world, and why. */
  | { readonly kind: "none"; readonly reason: string };

/**
 * Arguments the world's assumptions allow, as funl source: `7`, `(0, -1)`.
 * They make a path condition concrete, and let a test replay the world on
 * the ordinary machine. The integers solve the facts: each is taken from the
 * bounds the facts give against those already chosen, the first witness
 * nearest zero and the others at the ends of the bounds and inside them, and
 * a computed skolem is computed, so facts about `x * 2` are checked on real
 * values. What the assumptions leave open is varied too: a value never
 * asked about is an integer in one witness and a tuple or a function in
 * others, and a tuple holds functions in some.
 */
export function witnesses(world: World, wanted = WITNESSES): Witnesses {
  if (world.results.size > 0) {
    return {
      kind: "none",
      reason: "its path assumes the result of a call taken by its declaration",
    };
  }
  // A call taken by a declaration leaves no result where the declared
  // effect is <fails>, or the world is discharged; the path is still one
  // the declaration chose, not the argument. `f[y]` taken as failing by f's
  // own <fails>, which f breaks, gave a witness whose run is stuck.
  if (world.relies.size > 0) {
    return { kind: "none", reason: "its path takes a call by a declaration" };
  }
  if (world.ascribed.size > 0) {
    return { kind: "none", reason: "its path forgets the value of an ascription" };
  }
  if (world.typeResults.size > 0) {
    return { kind: "none", reason: "its path takes a call to an unknown type as <decides>" };
  }
  if (asksOfForItems(world)) {
    return {
      kind: "none",
      reason: "its path asks about an item of a for's tuple, of which only the kinds are kept",
    };
  }
  const found: string[] = [];
  let reason = "no integers satisfying its facts were found";
  for (let strategy = 0; strategy < wanted; strategy++) {
    const values = integers(world, strategy);
    if (values === null) continue;
    const text = skolemSource(world, ARGUMENT, values, strategy);
    const tooLong = [...world.lengths].some((length) => (values.get(length) ?? 0n) > 1_000n);
    if (text === null) {
      reason = tooLong
        ? "its tuple is longer than a witness writes (over 1,000 items)"
        : "it needs a reference from outside the call, which has no source";
    } else if (!found.includes(text)) found.push(text);
  }
  return found.length > 0 ? { kind: "found", arguments: found } : { kind: "none", reason };
}

/**
 * Whether the path asked about an item of a for's summarised tuple
 * (World.forResults), about what was derived from one, or whether every
 * item is of a kind: the argument does not determine those items, so the
 * facts about them are not the argument's. The tuple's own length is the
 * tuple's it ran over, so a question about it keeps the witnesses.
 */
function asksOfForItems(world: World): boolean {
  if (world.forResults.size === 0) return false;
  const derived = forItemsAndDerived(world);
  return world.asked.some(
    ({ question }) =>
      questionSkolems(question).some((id) => derived.has(id)) ||
      (question.kind === "every" && world.forResults.has(question.skolem)),
  );
}

/**
 * The items of the for's summarised tuples, and every skolem derived from
 * one, closed under: the items and known items of a tuple in the set, and
 * its length skolem (an item may be a tuple of unknown length); an append
 * with a part in the set; a computed integer with an operand in the set;
 * a skolem the facts tie to one at a fixed distance (`r.0 + 1` made a
 * skolem of its own to be appended); a summarised tuple whose own
 * source is in the set (a for over an item of another for's tuple), with
 * its length; and any tuple whose length skolem is in the set (one every
 * item of which is one value, as long as a derived tuple). A summarised tuple whose source is outside the set is not in
 * it, nor is its length, shared with that source and exact.
 */
function forItemsAndDerived(world: World): Set<SkolemId> {
  const derived = new Set<SkolemId>();
  /** The length of a summarised tuple whose source is not derived: exact. */
  const exactLength = (id: SkolemId): boolean =>
    [...world.forResults.keys()].some(
      (result) => !derived.has(result) && skolemAt(world, result).length === id,
    );
  const add = (id: SkolemId | null): boolean => {
    if (id === null || derived.has(id)) return false;
    // A summarised tuple enters only through its source (below).
    if (world.forResults.has(id) || exactLength(id)) return false;
    derived.add(id);
    return true;
  };
  for (const id of world.forResults.keys()) {
    const skolem = skolemAt(world, id);
    for (const item of [...(skolem.items ?? []), ...skolem.known.map((known) => known.item)]) {
      add(item);
    }
  }
  const tied = variables(world.facts);
  let grew = true;
  while (grew) {
    grew = false;
    for (const [result, source] of world.forResults) {
      if (derived.has(source) && !derived.has(result)) {
        derived.add(result);
        grew = true;
      }
    }
    for (const id of derived) {
      const skolem = skolemAt(world, id);
      for (const part of [
        ...(skolem.items ?? []),
        ...skolem.known.map((known) => known.item),
        skolem.length,
      ]) {
        grew = add(part) || grew;
      }
    }
    for (const [id, skolem] of world.skolems) {
      if (skolem.segments?.some((part) => derived.has(part)) === true) grew = add(id) || grew;
      // A tuple as long as a derived one (a for's tuple over it, every item
      // one value): its length, and a question about it, is derived too.
      if (skolem.length !== null && derived.has(skolem.length) && !derived.has(id)) {
        if (world.forResults.has(id)) {
          derived.add(id);
          grew = true;
        } else grew = add(id) || grew;
      }
    }
    for (const [id, { left, right }] of [...world.computed].sort(([a], [b]) => a - b)) {
      const operands = [left.variable, right.variable];
      if (operands.some((operand) => operand !== null && derived.has(operand))) {
        grew = add(id) || grew;
      }
    }
    for (const other of tied) {
      if (derived.has(other)) continue;
      const fixed = [...derived].some((id) => {
        const { min, max } = difference(
          world.facts,
          { variable: other, offset: 0n },
          { variable: id, offset: 0n },
        );
        return min !== null && min === max;
      });
      if (fixed) grew = add(other) || grew;
    }
  }
  return derived;
}

/** The first witness: the one a finding shows. */
export function witness(world: World): string | null {
  const found = witnesses(world, 1);
  return found.kind === "found" ? (found.arguments[0] ?? null) : null;
}

/** Integers for the skolems the facts and computations mention, or null when none are found. */
function integers(world: World, strategy: number): Map<SkolemId, bigint> | null {
  const facts = comparisons(world.facts);
  const mentioned = new Set<SkolemId>(variables(world.facts));
  for (const [id, { left, right }] of world.computed) {
    mentioned.add(id);
    for (const term of [left, right]) if (term.variable !== null) mentioned.add(term.variable);
  }
  // A computed skolem comes after its operands, so ascending order computes it from them.
  const ids = [...mentioned].sort((a, b) => a - b);
  const values = new Map<SkolemId, bigint>();
  const valueOfTerm = (term: Term): bigint | null => {
    if (term.variable === null) return term.offset;
    const value = values.get(term.variable);
    return value === undefined ? null : value + term.offset;
  };
  const consistent = (): boolean =>
    facts.every((fact) => {
      const decided = valueOfTerm(fact.left) !== null && valueOfTerm(fact.right) !== null;
      return !decided || holds(fact, (variable) => values.get(variable) ?? 0n);
    });
  let tries = 0;
  const assign = (position: number): boolean => {
    const id = ids[position];
    if (id === undefined) return true;
    const computation = world.computed.get(id);
    const candidates = keptTo(
      world,
      id,
      computation !== undefined
        ? [calculated(computation, valueOfTerm)]
        : isCharacter(world, id)
          ? candidateCharacters(facts, id, valueOfTerm, strategy)
          : world.lengths.has(id)
            ? candidateLengths(facts, id, valueOfTerm, strategy)
            : candidateIntegers(facts, id, valueOfTerm, strategy),
    );
    for (const candidate of candidates) {
      if (candidate === null || tries++ > WITNESS_TRIES) break;
      values.set(id, candidate);
      if (consistent() && assign(position + 1)) return true;
    }
    values.delete(id);
    return false;
  };
  return assign(0) ? values : null;
}

function calculated(
  { operator, left, right }: Computation,
  valueOfTerm: (term: Term) => bigint | null,
): bigint | null {
  const [a, b] = [valueOfTerm(left), valueOfTerm(right)];
  if (a === null || b === null) return null;
  switch (operator) {
    case "+":
      return a + b;
    case "-":
      return a - b;
    case "*":
      return a * b;
    default:
      return unreachable(operator);
  }
}

/**
 * Candidates for a skolem that lies among some values only (Skolem.allowed,
 * an item of a tuple some cells of which hold none): those of them in the
 * values, and the ends of the values' intervals first.
 */
function keptTo(
  world: World,
  id: SkolemId,
  candidates: readonly (bigint | null)[],
): (bigint | null)[] {
  const skolem = skolemAt(world, id);
  const [kind] = skolem.kinds;
  const set = kind === undefined || skolem.kinds.size !== 1 ? undefined : skolem.allowed?.get(kind);
  if (set === undefined) return [...candidates];
  const ends = endsWithin(set, null, null).filter((value) => kind !== "char" || writable(value));
  return [...ends, ...candidates].filter(
    (value): value is bigint => value !== null && contains(set, value),
  );
}

/**
 * Values to try for one skolem, given those already chosen: within the
 * bounds the facts give against them (the facts are closed, so for plain
 * difference constraints any value there extends to the rest). The strategy
 * picks which comes first: nearest zero, the low end, the high end, inside.
 */
function candidateIntegers(
  facts: readonly Comparison[],
  id: SkolemId,
  valueOfTerm: (term: Term) => bigint | null,
  strategy: number,
): bigint[] {
  const { low, high } = boundsAgainst(facts, id, valueOfTerm);
  const nearest = low !== null && low > 0n ? low : high !== null && high < 0n ? high : 0n;
  const bottom = low ?? (high !== null && high < 0n ? high : 0n) - WITNESS_REACH;
  const top = high ?? (low !== null && low > 0n ? low : 0n) + WITNESS_REACH;
  const ordered = [nearest, bottom, top, bottom + 1n, top - 1n, nearest + 1n, nearest - 1n];
  const allowed = [...new Set(ordered)].filter(
    (value) => (low === null || value >= low) && (high === null || value <= high),
  );
  const first = strategy % Math.max(allowed.length, 1);
  return [...allowed.slice(first), ...allowed.slice(0, first)];
}

/**
 * Lengths to try for a tuple's length skolem: the shortest the facts allow
 * first, then up to three more, so that a world whose tuple may be empty is
 * also replayed on tuples that are not. The strategy picks which comes first.
 */
function candidateLengths(
  facts: readonly Comparison[],
  id: SkolemId,
  valueOfTerm: (term: Term) => bigint | null,
  strategy: number,
): bigint[] {
  const { low, high } = boundsAgainst(facts, id, valueOfTerm);
  const shortest = low !== null && low > 0n ? low : 0n;
  const allowed = [0n, 1n, 2n, 3n]
    .map((more) => shortest + more)
    .filter((value) => high === null || value <= high);
  const first = strategy % Math.max(allowed.length, 1);
  return [...allowed.slice(first), ...allowed.slice(0, first)];
}

/** Characters past ASCII a witness tries where the facts put a character there. */
const BEYOND_ASCII: readonly string[] = ["é", "λ", "€", "😀"];

/** Printable characters a witness tries for a character skolem the facts leave open. */
const PRINTABLE: readonly string[] = Array.from(
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789",
);

/**
 * Code points to try for a character skolem: the one the facts pin it to
 * (an equation with a character, or with a character chosen already), or
 * else printable characters; the disequalities are checked on them as they
 * are chosen. The facts hold no bounds of their own on a character, so a
 * pinned value is a real character, and an open one may be any.
 */
function candidateCharacters(
  facts: readonly Comparison[],
  id: SkolemId,
  valueOfTerm: (term: Term) => bigint | null,
  strategy: number,
): bigint[] {
  const { low, high } = boundsAgainst(facts, id, valueOfTerm);
  if (low !== null && low === high) return writable(low) ? [low] : [];
  // The low end of the bounds, where a literal can write the character
  // there (`ord(c) > 200` is 'É'), then letters and digits, a few
  // characters past ASCII, and the high end (`ord(c) < 48` is '/'), inside
  // them.
  const points = [
    ...(low === null ? [] : [low]),
    ...PRINTABLE.map((character) => characterTerm(character).offset),
    ...BEYOND_ASCII.map((character) => characterTerm(character).offset),
    ...(high === null ? [] : [high]),
  ].filter((value) => (low === null || value >= low) && (high === null || value <= high));
  const unique = [...new Set(points)].filter(writable);
  const first = strategy % Math.max(unique.length, 1);
  return [...unique.slice(first), ...unique.slice(0, first)];
}

/**
 * Whether a code point is a character a witness can write as a literal
 * that reads back as it: never a wrong witness, rather none.
 */
function writable(point: bigint): boolean {
  if (point < 0n || point > MAX_CODE_POINT || (point >= 0xd800n && point <= 0xdfffn)) {
    return false;
  }
  const character = String.fromCodePoint(Number(point));
  // A literal cannot hold a control character: the lexer rejects it, and
  // such a character has no witness.
  try {
    return sourceCharacter(charText(character)) === character;
  } catch (error) {
    if (error instanceof ParseError) return false;
    throw error;
  }
}

/** The bounds the facts give one skolem against the values already chosen. */
function boundsAgainst(
  facts: readonly Comparison[],
  id: SkolemId,
  valueOfTerm: (term: Term) => bigint | null,
): { readonly low: bigint | null; readonly high: bigint | null } {
  let low: bigint | null = null;
  let high: bigint | null = null;
  for (const { left, relation, right } of facts) {
    if (relation !== "<=") continue;
    if (left.variable === id && right.variable !== id) {
      const bound = valueOfTerm(right);
      if (bound !== null && (high === null || bound - left.offset < high)) {
        high = bound - left.offset;
      }
    }
    if (right.variable === id && left.variable !== id) {
      const bound = valueOfTerm(left);
      if (bound !== null && (low === null || bound - right.offset > low)) {
        low = bound - right.offset;
      }
    }
  }
  return { low, high };
}

/** The character a witness's source text writes, or null when it is not one character literal. */
function sourceCharacter(text: string): string | null {
  const [token, end] = tokenize(text);
  if (token?.kind !== "char" || end?.kind !== "eof") return null;
  return literalCodePoints(token)[0] ?? null;
}

/** A skolem as source, under the integers chosen; null when no source can stand for it. */
function skolemSource(
  world: World,
  id: SkolemId,
  values: ReadonlyMap<SkolemId, bigint>,
  strategy: number,
): string | null {
  const skolem = skolemAt(world, id);
  if (skolem.items !== null) {
    const items = skolem.items.map((item) => skolemSource(world, item, values, strategy));
    if (items.some((item) => item === null)) return null;
    // A tuple of characters is written as the string it is: ('a', 'b') as "ab".
    const characters = items.map((item) => (item === null ? null : sourceCharacter(item)));
    // So is `()` where every item is assumed a character: "".
    const string = characters.length > 0 || (skolem.every.size === 1 && skolem.every.has("char"));
    if (string && characters.every((character) => character !== null)) {
      return stringText(characters);
    }
    return `(${items.join(", ")}${items.length === 1 ? "," : ""})`;
  }
  if (skolem.segments !== null) return null;
  // A tuple of unknown length the world knows something of: its length and
  // items as the facts and the summary allow. One it knows nothing of is
  // drawn among the kinds below, as before.
  if (skolem.length !== null || skolem.every.size < everyKind.size) {
    return unknownLengthSource(world, skolem, values, strategy);
  }
  const value = values.get(id);
  if (value !== undefined) {
    return isCharacter(world, id) ? charText(String.fromCodePoint(Number(value))) : String(value);
  }
  // Whatever the assumptions leave open: each kind in turn, and tuples holding functions.
  const options: string[] = [];
  if (skolem.kinds.has("int")) options.push(["0", "1", "-2", "7"][strategy % 4] ?? "0");
  const tuples = ["()", "(((q: any) => q),)", "(0, (1, 2))", "(1, 2, 3)"].filter(
    (_, length) => !skolem.notLengths.has(length),
  );
  const [shortest, ...longer] = skolem.kinds.has("tuple") ? tuples : [];
  if (shortest !== undefined) options.push(shortest);
  // A function that is not a type declares <iterates>.
  if (skolem.kinds.has("function")) {
    options.push(skolem.type === false ? "((q: any)<iterates> => q)" : "((q: any) => q)");
  }
  options.push(...longer);
  // Last, so that witnesses of a value never asked about stay as they were.
  if (skolem.kinds.has("char"))
    options.push(charText(PRINTABLE[strategy % PRINTABLE.length] ?? "a"));
  return options[strategy % Math.max(options.length, 1)] ?? null;
}

/**
 * A tuple of unknown length as source: as long as the integers make its
 * length, each known item at the position its index takes, and each other
 * position a value of a kind the every-item summary allows, varied by the
 * strategy and the position. A tuple of characters is written as a string.
 */
function unknownLengthSource(
  world: World,
  skolem: Skolem,
  values: ReadonlyMap<SkolemId, bigint>,
  strategy: number,
): string | null {
  // Without a length skolem, the shortest length not excluded, then longer ones.
  const length =
    skolem.length === null
      ? shortestAllowed(skolem.notLengths) + BigInt(strategy % 4)
      : values.get(skolem.length);
  if (length === undefined || length < 0n || length > 1_000n) return null;
  if (skolem.length === null && skolem.notLengths.has(Number(length))) return null;
  const at = new Map<bigint, SkolemId>();
  for (const { index, item } of skolem.known) {
    const position = index.variable === null ? index.offset : (values.get(index.variable) ?? null);
    if (position === null) return null;
    at.set(index.variable === null ? position : position + index.offset, item);
  }
  const items: string[] = [];
  for (let position = 0n; position < length; position++) {
    const known = at.get(position);
    const item =
      known === undefined
        ? fillerSource(skolem.every, skolem.allowed, strategy + Number(position))
        : skolemSource(world, known, values, strategy);
    if (item === null) return null;
    items.push(item);
  }
  const characters = items.map(sourceCharacter);
  if (characters.every((character) => character !== null)) {
    // Every item a character, or none at all where the summary says only characters.
    if (characters.length > 0 || (skolem.every.size === 1 && skolem.every.has("char"))) {
      return stringText(characters.filter((character) => character !== null));
    }
  }
  return `(${items.join(", ")}${items.length === 1 ? "," : ""})`;
}

function shortestAllowed(excluded: ReadonlySet<number>): bigint {
  let length = 0;
  while (excluded.has(length)) length++;
  return BigInt(length);
}

/** A value of one of these kinds, for an item no question looked at; null where none can be written. */
function fillerSource(
  kinds: ReadonlySet<Kind>,
  allowed: ReadonlyMap<Kind, Intervals> | null,
  strategy: number,
): string | null {
  const options: string[] = [];
  // Where the tuple's items may only be some integers or characters
  // (Skolem.allowed), a filler is one of those: the ends of their
  // intervals, or the usual values where they lie there.
  const kept = (kind: Kind, usual: readonly bigint[]): bigint[] => {
    const set = allowed?.get(kind);
    if (set === undefined) return [...usual];
    return [...usual, ...endsWithin(set, null, null)].filter((value) => contains(set, value));
  };
  if (kinds.has("char")) {
    const points = kept(
      "char",
      PRINTABLE.map((character) => characterTerm(character).offset),
    ).filter(writable);
    const point = points[strategy % Math.max(points.length, 1)];
    if (point !== undefined) options.push(charText(String.fromCodePoint(Number(point))));
  }
  if (kinds.has("int")) {
    const values = kept("int", [0n, 1n, -2n, 7n]);
    const value = values[strategy % Math.max(values.length, 1)];
    if (value !== undefined) options.push(String(value));
  }
  if (kinds.has("tuple")) options.push("()");
  if (kinds.has("function")) options.push("((q: any) => q)");
  return options[strategy % Math.max(options.length, 1)] ?? null;
}
