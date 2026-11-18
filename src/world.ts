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
 *
 * This module answers and records questions (ask, assume), makes the
 * skolems of calls and ascriptions, and writes path conditions. The state
 * a world holds is in src/world.state.ts; its tuples of unknown length in
 * src/world.tuples.ts, its value cells in src/world.cells.ts, its witnesses
 * in src/world.witnesses.ts.
 */
import { ask as askFacts, assume as assumeFacts, negate, noFacts, valueOf } from "./solver.ts";
import type { Comparison, Facts, Term } from "./solver.ts";
import type { Lambda, SkolemId, Value } from "./runtime.ts";
import { cellPhrase } from "./cells.ts";
import {
  ARGUMENT,
  unknownSkolem,
  skolemAt,
  ZERO,
  constant,
  withBounds,
  isCharacter,
  integerTerm,
  lengthIs,
  withFact,
  freshSkolem,
  withSkolem,
  partName,
  unmarked,
  kindText,
  MAX_CODE_POINT,
  comparisonText,
} from "./world.state.ts";
import type { Kind, Question, World } from "./world.state.ts";
import {
  materialise,
  materialiseFixed,
  askEvery,
  everyItemIs,
  someItemIsNot,
  askSomeInCell,
  someInCellIs,
  noneInCell,
} from "./world.tuples.ts";
import { inheritAllowed, respectAllowed } from "./world.cells.ts";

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

/** The skolems a question is about. */
export function questionSkolems(question: Question): SkolemId[] {
  if (question.kind !== "compare") return [question.skolem];
  const { left, right } = question.comparison;
  return [left.variable, right.variable].filter((id) => id !== null);
}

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
    case "compare":
      return comparisonText(world, answer ? question.comparison : negate(question.comparison));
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
