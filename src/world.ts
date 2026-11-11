/*
 * A world: one copy of a verification (docs/verify-machine.md), as the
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
  holds,
  negate,
  noFacts,
  valueOf,
  variables,
} from "./solver.ts";
import type { Comparison, Facts, Term } from "./solver.ts";
import type { SkolemId, Value } from "./runtime.ts";

/** What a value can be, as far as the machine's operations tell values apart. */
export type Kind = "int" | "tuple" | "function" | "reference";

const everyKind: ReadonlySet<Kind> = new Set<Kind>(["int", "tuple", "function", "reference"]);

export type Question =
  /** A comparison or equation between integers, at least one a skolem. */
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
    };

interface Skolem {
  /** How traces and path conditions show it: a parameter's name, or the sum that made it. */
  readonly name: string;
  /** The kinds it may still be. */
  readonly kinds: ReadonlySet<Kind>;
  /** Its items, once it is assumed to be a tuple of a known length. */
  readonly items: readonly SkolemId[] | null;
  /** Tuple lengths it is assumed not to have. */
  readonly notLengths: ReadonlySet<number>;
}

export interface World {
  /** What is assumed of the integer skolems, as a zone (src/solver.ts). */
  readonly facts: Facts;
  readonly skolems: ReadonlyMap<SkolemId, Skolem>;
  readonly next: SkolemId;
  /** The path condition as text, in the order it was assumed. */
  readonly assumed: readonly string[];
  /**
   * How many skolems stand for arithmetic the facts do not describe, as a
   * product. Their facts are not tied to their operands, so such a world may
   * hold for no argument: a witness cannot be drawn from it.
   */
  readonly computed: number;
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
    computed: 0,
  };
}

function unknownSkolem(name: string, kinds: ReadonlySet<Kind> = everyKind): Skolem {
  return { name, kinds, items: null, notLengths: new Set() };
}

function skolemAt(world: World, id: SkolemId): Skolem {
  const skolem = world.skolems.get(id);
  if (skolem === undefined) throw new Error(`Unknown skolem: ${id}`);
  return skolem;
}

/**
 * A new integer skolem for the result of arithmetic the facts cannot
 * express, as the authors' fresh `r` with `r = op[gv]`. Nothing ties it to
 * its operands here, which is sound: it may be any integer.
 */
export function computedInteger(world: World, name: string): [World, SkolemId] {
  const id = world.next;
  const skolems = new Map(world.skolems).set(id, unknownSkolem(name, new Set<Kind>(["int"])));
  return [{ ...world, skolems, next: id + 1, computed: world.computed + 1 }, id];
}

/** A skolem as an integer term for the facts; only meaningful once it is an int. */
export function integerTerm(value: Extract<Value, { kind: "skolem" | "integer" }>): Term {
  return value.kind === "integer"
    ? { variable: null, offset: value.value }
    : { variable: value.id, offset: value.offset };
}

/**
 * A skolem as the value the assumptions make it: its tuple of skolems, or
 * the integer the facts fix it to (`z = 666` makes `708 - z` computable,
 * the authors' test Dec8a). Otherwise the skolem itself.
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
  return fixed === null ? value : { kind: "integer", value: fixed };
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
  }
}

/** The world with one more assumption: the question's answer. "unsat" when none satisfies it. */
export function assume(world: World, question: Question, answer: boolean): World | "unsat" {
  const assumed = [...world.assumed, questionText(world, question, answer)];
  switch (question.kind) {
    case "compare": {
      const comparison = answer ? question.comparison : negate(question.comparison);
      const facts = assumeFacts(world.facts, comparison);
      return facts === "unsat" ? "unsat" : { ...world, facts, assumed };
    }
    case "is": {
      const skolem = skolemAt(world, question.skolem);
      const kinds = new Set([...skolem.kinds].filter((kind) => (kind === question.is) === answer));
      if (kinds.size === 0) return "unsat";
      const skolems = new Map(world.skolems).set(question.skolem, { ...skolem, kinds });
      return { ...world, skolems, assumed };
    }
    case "tuple": {
      const skolem = skolemAt(world, question.skolem);
      if (!answer) {
        const notLengths = new Set(skolem.notLengths).add(question.length);
        const skolems = new Map(world.skolems).set(question.skolem, { ...skolem, notLengths });
        return { ...world, skolems, assumed };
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
      return { ...world, skolems, next: world.next + question.length, assumed };
    }
  }
}

/** `x + 1`, `x - 2`, or `x`: a skolem as traces and path conditions show it. */
export function skolemText(world: World, id: SkolemId, offset: bigint): string {
  const { name } = skolemAt(world, id);
  if (offset === 0n) return name;
  return offset > 0n ? `${name} + ${offset}` : `${name} - ${-offset}`;
}

function termText(world: World, term: Term): string {
  return term.variable === null
    ? String(term.offset)
    : skolemText(world, term.variable, term.offset);
}

const kindText: Record<Kind, string> = {
  int: "an integer",
  tuple: "a tuple",
  function: "a function",
  reference: "a reference",
};

/** An assumption as the path condition lists it: `x > 5`, `x is not an integer`. */
export function questionText(world: World, question: Question, answer: boolean): string {
  switch (question.kind) {
    case "compare": {
      const { left, relation, right } = answer ? question.comparison : negate(question.comparison);
      const shown = relation === "!=" ? "≠" : relation;
      return `${termText(world, left)} ${shown} ${termText(world, right)}`;
    }
    case "is":
      return `${skolemAt(world, question.skolem).name} is ${answer ? "" : "not "}${kindText[question.is]}`;
    case "tuple":
      return `${skolemAt(world, question.skolem).name} is ${answer ? "" : "not "}a tuple of ${question.length}`;
  }
}

/** Integers tried for each skolem when looking for a witness. */
const WITNESS_RANGE = 12n;
/** Assignments tried before giving up on a witness. */
const WITNESS_TRIES = 200_000;

/**
 * An argument the world's assumptions allow, as funl source: `7`, `(0, -1)`.
 * It makes a path condition concrete, and lets a test replay the world on
 * the ordinary machine. Null when none is found in a small box of integers,
 * or when the world has skolems its facts do not tie to the argument.
 */
export function witness(world: World): string | null {
  if (world.computed > 0) return null;
  const facts = comparisons(world.facts);
  const ids = [...variables(world.facts)];
  const values = new Map<SkolemId, bigint>();
  let tries = 0;
  // Backtracking: a fact is checked as soon as every skolem in it has a value.
  const decided = (comparison: Comparison): boolean =>
    [comparison.left.variable, comparison.right.variable].every(
      (id) => id === null || values.has(id),
    );
  const assign = (position: number): boolean => {
    const id = ids[position];
    if (id === undefined) return true;
    // Near zero first, so witnesses read as small numbers.
    for (let step = 0n; step <= 2n * WITNESS_RANGE; step++) {
      if (tries++ > WITNESS_TRIES) return false;
      values.set(id, step % 2n === 0n ? step / 2n : -(step + 1n) / 2n);
      const consistent = facts.every(
        (fact) => !decided(fact) || holds(fact, (variable) => values.get(variable) ?? 0n),
      );
      if (consistent && assign(position + 1)) return true;
    }
    values.delete(id);
    return false;
  };
  if (!assign(0)) return null;
  const text = (id: SkolemId): string | null => {
    const skolem = skolemAt(world, id);
    if (skolem.items !== null) {
      const items = skolem.items.map(text);
      if (items.some((item) => item === null)) return null;
      return `(${items.join(", ")}${items.length === 1 ? "," : ""})`;
    }
    if (skolem.kinds.has("int")) return String(values.get(id) ?? 0n);
    if (skolem.kinds.has("tuple")) {
      for (let length = 0; length < 8; length++) {
        if (skolem.notLengths.has(length)) continue;
        const zeros = Array.from({ length }, () => "0");
        return `(${zeros.join(", ")}${length === 1 ? "," : ""})`;
      }
      return null;
    }
    return skolem.kinds.has("function") ? "(q => q)" : null;
  };
  return text(ARGUMENT);
}
