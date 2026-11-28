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
  | { readonly kind: "type"; readonly skolem: SkolemId };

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
  /** What would keep the world from counting towards "proved" (docs/verify.md, "Clean worlds"). */
  readonly cleanness: Cleanness;
}

/**
 * What the machine records of a world that decides whether it is clean
 * (docs/verify.md, "Clean worlds"): only a clean world counts towards
 * "proved". Set where the machine already acts, and kept by every copy of
 * the world, as the rest of World is, so a split world inherits what
 * happened before the split. The two other conditions of a clean world are
 * read elsewhere: a counted result that holds an unknown from the world's
 * check (WorldOutcome.unclean), and a call taken by declaration on an
 * unknown, which the step hypothesis never takes (src/declaration.ts).
 */
export interface Cleanness {
  /**
   * Some task of the world, at any nesting depth, took a `blocked`
   * transition, even if it resumed: the world is not known to be a run
   * with no choice of order to make.
   */
  readonly waited: boolean;
  /**
   * The verified closure's captures reached an unknown when the
   * verification started: a forward reference, or the first of mutually
   * recursive functions. The world read them as the program bound them
   * later, which a call made before then does not see.
   */
  readonly openCapture: boolean;
}

/** Record one condition of Cleanness on the world. */
export function noteCleanness(holder: WorldHolder, condition: keyof Cleanness): void {
  const { cleanness } = holder.current;
  if (cleanness[condition]) return;
  holder.current = { ...holder.current, cleanness: { ...cleanness, [condition]: true } };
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
    cleanness: { waited: false, openCapture: false },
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
  const within = (part: SkolemId): boolean =>
    part === id || (skolemAt(world, part).items ?? []).some(within);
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
      if (!skolem.kinds.has("tuple") || skolem.notLengths.has(question.length)) return "false";
      return "unknown";
    }
    case "returns": {
      const { returned } = skolemAt(world, question.skolem);
      return returned === null ? "unknown" : returned ? "true" : "false";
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
      if (!answer) {
        const notLengths = new Set(skolem.notLengths).add(question.length);
        const skolems = new Map(world.skolems).set(question.skolem, { ...skolem, notLengths });
        return { ...world, skolems, assumed, asked };
      }
      if (!skolem.kinds.has("tuple") || skolem.notLengths.has(question.length)) return "unsat";
      const skolems = new Map(world.skolems);
      const items: SkolemId[] = [];
      for (let index = 0; index < question.length; index++) {
        const id = world.next + index;
        items.push(id);
        skolems.set(id, unknownSkolem(question.names[index] ?? `${skolem.name}.${index}`));
      }
      skolems.set(question.skolem, { ...skolem, kinds: new Set<Kind>(["tuple"]), items });
      return { ...world, skolems, next: world.next + question.length, assumed, asked };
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
    case "type":
      return `${skolemAt(world, question.skolem).name} ${answer ? "is a type" : "is declared <iterates>"}`;
  }
}

/** What a function's parameter says of every argument it takes, before any assumption. */
export interface ParameterFacts {
  /** The parts annotated `: int`, by name: `x` of `(x: int)`. */
  readonly integers: ReadonlySet<string>;
  /** The parts annotated `: char`, by name: `c` of `(c: char)`. */
  readonly chars: ReadonlySet<string>;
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
  const found: string[] = [];
  let reason = "no integers satisfying its facts were found";
  for (let strategy = 0; strategy < wanted; strategy++) {
    const values = integers(world, strategy);
    if (values === null) continue;
    const text = skolemSource(world, ARGUMENT, values, strategy);
    if (text === null) reason = "it needs a reference from outside the call, which has no source";
    else if (!found.includes(text)) found.push(text);
  }
  return found.length > 0 ? { kind: "found", arguments: found } : { kind: "none", reason };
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
    const candidates =
      computation !== undefined
        ? [calculated(computation, valueOfTerm)]
        : isCharacter(world, id)
          ? candidateCharacters(facts, id, valueOfTerm, strategy)
          : candidateIntegers(facts, id, valueOfTerm, strategy);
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
  if (low !== null && low === high) return [low];
  const points = PRINTABLE.map((character) => characterTerm(character).offset).filter(
    (value) => (low === null || value >= low) && (high === null || value <= high),
  );
  const first = strategy % Math.max(points.length, 1);
  return [...points.slice(first), ...points.slice(0, first)];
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
    if (characters.length > 0 && characters.every((character) => character !== null)) {
      return stringText(characters);
    }
    return `(${items.join(", ")}${items.length === 1 ? "," : ""})`;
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
