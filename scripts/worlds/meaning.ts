// What names stand for while a program is translated. Functions are not
// values of the core language, so each has to be known at this point.
import { bodySpine, freeVariables } from "../../src/ast.ts";
import type { BuiltinName } from "../../src/ast.ts";
import { parse } from "../../src/index.ts";
import type { Atom, Expression } from "../../src/index.ts";
import type { SourceRange } from "../../src/source.ts";
import { outsideBy, place as placeTerm } from "./claims.ts";
import type { Claim, Count, Goal, Term } from "./core.ts";
import type { Helper } from "./loops.ts";
import { Unsupported } from "./unsupported.ts";

export type Lambda = Extract<Atom, { readonly kind: "lambda" }>;
/** One way to accept the arguments: claims that hold together. */
export type Conditions = readonly Claim[];

export interface Definition {
  readonly kind: "definition";
  readonly name: string;
  readonly lambda: Lambda;
  /** Parameters; the place after them is the result. */
  readonly arity: number;
  readonly recursive: boolean;
  /**
   * Taken by its promises where it is called: a function that calls itself, or
   * one with a declared range that calls others or has a loop. The body of any
   * other function is run at the call. What `min(a: int, b: int): int` gives is
   * best said by its body. See also `callsRun`.
   */
  readonly opaque: boolean;
  readonly body: Goal;
  /** The loops of the body, each after those it calls. */
  readonly helpers: readonly Helper[];
  /** What the parameters' types accept: any one of these. There is none if they weren't read. */
  readonly accepts: readonly Conditions[];
  /** Prove it for any arguments, although its parameters accept fewer. */
  readonly takesAnything?: boolean;
  readonly count: Count;
  /** What the declared range says of the result: any one of these. */
  readonly gives: readonly Conditions[];
  /** Parameters that are functions, which the body calls by these promises. */
  readonly assumed: readonly Assumed[];
  /**
   * The function without what follows its parameters. It gives 0 if their types
   * accept the arguments. This is what the types mean, however they were read.
   */
  readonly types?: Definition;
  /** For a function run backwards: which one, and which of its places are known. */
  readonly backwards?: Direction;
  /** The relation without its comparisons, which has to end as well. */
  readonly unguarded?: Definition;
  /** For a recursive function that is given functions: which one. */
  readonly special?: Special;
}
export interface Direction {
  readonly of: string;
  readonly known: readonly boolean[];
  /** Whether some places are only known from equations after the call. */
  readonly ahead: boolean;
}
/**
 * A relation that the program has no name for: a recursive function for the
 * functions that one call gives to it, or a function made by another one.
 */
export interface Special {
  readonly kind: "given" | "made";
  /** The function, or the one that makes it. */
  readonly of: string;
  /** How many inputs at the end are values from outside the function. */
  readonly captured: number;
}
/** A parameter that is a function, known by what its type says. */
export interface Assumed {
  readonly kind: "assumed";
  readonly name: string;
  readonly parameter: number;
  readonly arity: number;
  readonly accepts: readonly Conditions[];
  readonly count: Count;
  readonly gives: readonly Conditions[];
  /** What its type makes of it: a function that also checks each call. */
  readonly wrapper?: Lambda;
}
export interface Refused {
  readonly kind: "refused";
  readonly name: string;
  readonly lambda: Lambda;
  readonly unsupported: string;
  /** What its parameters' types accept, if the reason is elsewhere. */
  readonly accepts?: readonly Conditions[];
  readonly at?: SourceRange | undefined;
}
export type Translated = Definition | Refused;

/** A function that is known, or a tuple with such functions in it. */
export type Static =
  | { readonly kind: "closure"; readonly lambda: Lambda; readonly scope: Scope }
  | { readonly kind: "builtin"; readonly name: BuiltinName }
  /** A function that is defined together with the one being translated. */
  | { readonly kind: "self"; readonly name: string; readonly lambda: Lambda }
  | Translated
  | Assumed;
/** A tuple from outside a function, known by its items. */
export interface Outside {
  readonly kind: "outside";
  readonly items: readonly (number | Static | Outside)[];
}
/**
 * What a name stands for in a claim, as n in the type `upto[n]`. It is written
 * for a claim that is inside `depth` others about the items of tuples.
 */
export interface Value {
  readonly kind: "value";
  readonly term: Term;
  readonly depth: number;
}
/** A name is a place, a function, or a constant that is computed at each use. */
export type Meaning =
  | number
  | Static
  | Outside
  | Value
  | { readonly kind: "constant"; readonly value: Expression; readonly scope: Scope };
export type Scope = ReadonlyMap<string, Meaning>;
export const bind = (scope: Scope, name: string, meaning: Meaning): Scope =>
  new Map(scope).set(name, meaning);

/** The functions that claims about these definitions use as types. */
export const typesIn = (definitions: readonly Definition[]): ReadonlySet<string> =>
  namesIn(
    definitions
      .flatMap(({ accepts, gives, assumed }) => [{ accepts, gives }, ...assumed])
      .flatMap(({ accepts, gives }) => [...accepts, ...gives].flat()),
  );
/** The functions that claims mention as types. */
export function namesIn(claims: readonly Claim[]): ReadonlySet<string> {
  const names = new Set<string>();
  const visit = (claim: Claim): void => {
    if (claim.kind === "accepted") names.add(claim.by);
    if (claim.kind === "each") visit(claim.item);
  };
  claims.forEach(visit);
  return names;
}

/** The scope each top-level function is defined in. */
export const scopes = new WeakMap<Lambda, Scope>();
export function scopeOf(lambda: Lambda): Scope {
  const scope = scopes.get(lambda);
  if (scope === undefined) throw new Error("A definition without its scope.");
  return scope;
}

/** Whether another function makes this one, as `list<int>`. What it is asked about comes first then, not last. */
export const isMadeType = (name: string): boolean => name.includes("<");
export function parameterName({ parameter }: Lambda): string {
  if (parameter.kind !== "name") throw new Unsupported("a pattern as parameter");
  return parameter.name;
}

/** The function that only runs the types of its parameters, and gives 0. */
export function onlyTypes(lambda: Lambda): Lambda {
  const { names, matches } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  const { range: _, ...rest } = lambda;
  const zero: Expression = { kind: "integer", value: 0n };
  const checks = matches.reduceRight<Expression>(
    (second, first) => ({ kind: "sequence", first, second }),
    zero,
  );
  const body = names.reduceRight<Expression>(
    (inner, name) => ({ kind: "exists", name, body: inner }),
    checks,
  );
  const types = { ...rest, body };
  // They ask the same, so that is the same type.
  const asked = conditions.get(lambda);
  if (asked !== undefined) conditions.set(types, asked);
  return types;
}
/**
 * What the parameters of a function ask of its arguments, as a type of its own.
 */
export function conditionsOf(name: string, lambda: Lambda): Lambda {
  const before = conditions.get(lambda);
  if (before !== undefined) return before;
  const made: Lambda = { ...onlyTypes(lambda), declared: { effect: "decides", domain: 0 } };
  conditions.set(lambda, made);
  askedFor.set(made, { name, lambda });
  return made;
}
const conditions = new WeakMap<Lambda, Lambda>();
/** The function that conditions are of. */
export const askedFor = new WeakMap<Lambda, { readonly name: string; readonly lambda: Lambda }>();
export const matchesOf = (lambda: Lambda): readonly Expression[] =>
  bodySpine(lambda.body, lambda.declared?.domain ?? 0).matches;
/** The names of the arguments, from the tuple that the parameter equals. */
export function argumentNames(lambda: Lambda): readonly (string | null)[] {
  const parameter = parameterName(lambda);
  for (const match of matchesOf(lambda)) {
    if (match.kind !== "equal" || match.left.kind !== "variable") continue;
    if (match.left.name !== parameter) continue;
    if (match.right.kind !== "tuple" || match.right.items.length === 1) break;
    return match.right.items.map((item) => (item.kind === "variable" ? item.name : null));
  }
  return [parameter];
}

/** What is known of a tuple before the program runs: the functions in it. */
export interface Items {
  readonly kind: "items";
  readonly items: readonly (Static | Items | Value | null)[];
}
/**
 * The function that an expression is, if that is clear without running it:
 * a lambda, a name, or a call like `array[nat]` that returns a function. Null
 * if something might fail on the way, as nothing here would say so.
 */
export function staticOf(expression: Expression, scope: Scope): Static | null {
  const found = staticIn(expression, scope, new Map());
  return found?.kind === "items" ? null : found;
}
/** What a value of a scope is called in claims, if no function is in it. */
export function valueOf(meaning: Meaning): Value | null {
  if (typeof meaning === "number") return { kind: "value", term: placeTerm(meaning), depth: 0 };
  if (meaning.kind === "value") return meaning;
  if (meaning.kind !== "outside") return null;
  return tupleOf(meaning.items.map(valueOf));
}
function tupleOf(items: readonly (Static | Items | Value | null)[]): Value | null {
  const values = items.flatMap((item) => (item?.kind === "value" ? [item] : []));
  if (values.length !== items.length) return null;
  const depth = Math.max(0, ...values.map((value) => value.depth));
  const terms = values.map((value) => outsideBy(depth - value.depth, value.term));
  return { kind: "value", term: { kind: "tuple", items: terms }, depth };
}
/** The core has characters. A string is a tuple of these, and `string` is what anyone could write. */
const stringType: Static = (() => {
  const lambda = parse("type{s: tuple where for (c: s) { char[c] }}");
  if (lambda.kind !== "lambda") throw new Error("A type is a function.");
  return { kind: "closure", lambda, scope: new Map() };
})();
function staticIn(
  expression: Expression,
  scope: Scope,
  tuples: ReadonlyMap<string, Items>,
): Static | Items | null {
  switch (expression.kind) {
    case "lambda":
      return { kind: "closure", lambda: expression, scope };
    case "builtin":
      return expression.name === "string" ? stringType : { kind: "builtin", name: expression.name };
    case "variable": {
      const meaning = scope.get(expression.name);
      if (meaning === undefined) return tuples.get(expression.name) ?? null;
      return isFunction(meaning) ? meaning : null;
    }
    case "tuple":
      return {
        kind: "items",
        items: expression.items.map((item) => staticIn(item, scope, tuples)),
      };
    case "exists": {
      const others = new Map([...tuples].filter(([name]) => name !== expression.name));
      return staticIn(expression.body, without(scope, expression.name), others);
    }
    case "equal": {
      const { left, right } = expression;
      const isNew = left.kind === "variable" && !scope.has(left.name) && !tuples.has(left.name);
      return isNew ? staticIn(right, scope, tuples) : null;
    }
    case "sequence": {
      const found = named(expression.first, scope, tuples);
      if (found === null) return null;
      let inside = scope;
      const inner = new Map(tuples);
      for (const [name, value] of found)
        if (value.kind === "items") inner.set(name, value);
        else inside = bind(inside, name, value);
      return staticIn(expression.second, inside, inner);
    }
    // `array(nat)` checks that there is one answer. What is found here has just one.
    case "check":
      return expression.effect === "succeeds" || expression.effect === "decides"
        ? staticIn(expression.body, scope, tuples)
        : null;
    case "apply": {
      const callee = staticIn(expression.callee, scope, tuples);
      const argument = staticIn(expression.argument, scope, tuples);
      if (callee === null || argument === null || callee.kind === "items") return null;
      if (callee.kind === "builtin")
        return callee.name === "type" || callee.name === "any" ? argument : null;
      if (argument.kind === "items" && !isWhole(argument)) return null;
      const known = closureOf(callee);
      if (known === null) return null;
      const parameter = parameterName(known.lambda);
      return argument.kind === "items"
        ? staticIn(
            known.lambda.body,
            without(known.scope, parameter),
            new Map([[parameter, argument]]),
          )
        : staticIn(known.lambda.body, bind(known.scope, parameter, argument), new Map());
    }
    default:
      return null;
  }
}
/** Whether every item is known to be a function. */
const isWhole = ({ items }: Items): boolean =>
  items.every((item) => item !== null && (item.kind !== "items" || isWhole(item)));
export const isFunction = (meaning: Meaning): meaning is Static =>
  typeof meaning === "object" &&
  meaning.kind !== "value" &&
  meaning.kind !== "outside" &&
  meaning.kind !== "constant";
/**
 * The names that a statement gives to functions: `f = g`, or `p = (f, g)`.
 * Null if it does anything that may fail.
 */
function named(
  statement: Expression,
  scope: Scope,
  tuples: ReadonlyMap<string, Items>,
): readonly (readonly [string, Static | Items])[] | null {
  // `a = b = value` names the value twice.
  const names: string[] = [];
  let value = statement;
  while (value.kind === "equal" && value.left.kind === "variable") {
    names.push(value.left.name);
    value = value.right;
  }
  if (names.length === 0 || names.some((name) => scope.has(name))) return null;
  const whole = names.flatMap((name) => tuples.get(name) ?? [])[0];
  if (whole !== undefined) {
    if (value.kind !== "tuple" || whole.items.length !== value.items.length) return null;
    const found: (readonly [string, Static | Items])[] = [];
    for (const [at, item] of value.items.entries()) {
      const known = whole.items[at] ?? null;
      if (item.kind !== "variable" || scope.has(item.name) || tuples.has(item.name)) return null;
      if (known === null || known.kind === "value") return null;
      found.push([item.name, known]);
    }
    return found;
  }
  const known = staticIn(value, scope, tuples);
  if (known !== null) return names.map((name) => [name, known] as const);
  // A name for a value: that can't fail, and says nothing of functions.
  return value.kind === "variable" || value.kind === "integer" ? [] : null;
}
export const without = (scope: Scope, name: string): Scope => {
  const rest = new Map(scope);
  rest.delete(name);
  return rest;
};
export interface Closure {
  readonly lambda: Lambda;
  readonly scope: Scope;
}
/** The term and scope of a function whose body can be run at a call. */
export function closureOf(known: Static): Closure | null {
  switch (known.kind) {
    case "closure":
      return known;
    case "definition":
      return known.recursive ? null : { lambda: known.lambda, scope: scopeOf(known.lambda) };
    case "refused":
      return { lambda: known.lambda, scope: scopeOf(known.lambda) };
    case "builtin":
    case "self":
    case "assumed":
      return null;
  }
}

/** What the places of a scope hold, and what they are called elsewhere. */
export interface Places {
  /** The function at a place, or the places of its items, or null. */
  readonly at: (place: number) => Static | readonly number[] | null;
  readonly to: (place: number) => number;
  /** The place of what a claim calls by this term. */
  readonly value: (value: Value) => number;
}
/**
 * The part of a scope that a function uses, for another relation, where places
 * have other numbers. A local function may be in its own scope, so what is
 * being moved is remembered, and the result can contain itself too.
 */
export function moveScope({ lambda, scope }: Closure, places: Places): Scope {
  const done = new Map<Static, Static>();
  const moveStatic = (value: Static): Static => {
    if (value.kind === "assumed")
      throw new Unsupported("a parameter passed to another recursive function");
    if (value.kind !== "closure") return value;
    const before = done.get(value);
    if (before !== undefined) return before;
    const inside = new Map<string, Meaning>();
    const moved: Static = { kind: "closure", lambda: value.lambda, scope: inside };
    done.set(value, moved);
    fill(inside, value.lambda, value.scope);
    return moved;
  };
  const isItems = (known: Static | readonly number[]): known is readonly number[] =>
    Array.isArray(known);
  const movePlace = (place: number): number | Static | Outside => {
    const known = places.at(place);
    if (known === null) return places.to(place);
    // Each item goes along by itself, so what is known of it is not lost.
    return isItems(known) ? { kind: "outside", items: known.map(movePlace) } : moveStatic(known);
  };
  const moveMeaning = (meaning: number | Static | Outside | Value): number | Static | Outside => {
    if (typeof meaning === "number") return movePlace(meaning);
    if (meaning.kind === "value") {
      const { term, depth } = meaning;
      // The items of a tuple go along one by one here too.
      return term.kind === "tuple"
        ? {
            kind: "outside",
            items: term.items.map((item) => moveMeaning({ kind: "value", term: item, depth })),
          }
        : places.value(meaning);
    }
    return meaning.kind === "outside"
      ? { ...meaning, items: meaning.items.map(moveMeaning) }
      : moveStatic(meaning);
  };
  const fill = (inside: Map<string, Meaning>, used: Expression, from: Scope): void => {
    for (const name of freeVariables(used)) {
      const meaning = from.get(name);
      if (meaning === undefined) continue;
      if (typeof meaning === "object" && meaning.kind === "constant") inside.set(name, meaning);
      else inside.set(name, moveMeaning(meaning));
    }
  };
  const result = new Map<string, Meaning>();
  fill(result, lambda, scope);
  return result;
}

/**
 * The places from outside that a function computes with or compares by name.
 * If they are no integers it may get stuck. Others may be missing here: that
 * only makes it harder to prove that the function ends for every value. So are
 * those that the function tests itself before all else, as in `nat[n]; u < n`.
 */
export function numbersOf(closure: Closure): readonly number[] {
  const found = new Set<number>();
  const seen = new Set<Scope>();
  const visit = (term: unknown, scope: Scope): void => {
    if (typeof term !== "object" || term === null) return;
    if ("kind" in term && (term.kind === "arithmetic" || term.kind === "compare"))
      for (const side of ["left" in term && term.left, "right" in term && term.right]) {
        const name = nameIn(side);
        const meaning = name === null ? undefined : scope.get(name);
        if (typeof meaning === "number") found.add(meaning);
      }
    for (const part of Object.values(term)) visit(part, scope);
  };
  const visitFunction = ({ lambda, scope }: Closure): void => {
    if (seen.has(scope)) return;
    seen.add(scope);
    visit(lambda.body, scope);
    for (const meaning of scope.values())
      if (typeof meaning === "object" && meaning.kind === "closure") visitFunction(meaning);
  };
  visitFunction(closure);
  const { lambda, scope } = closure;
  for (const name of testedFirst(lambda)) {
    const meaning = scope.get(name);
    if (typeof meaning === "number") found.delete(meaning);
  }
  return [...found];
}
function testedFirst({ body, declared }: Lambda): readonly string[] {
  const names: string[] = [];
  let { rest } = bodySpine(body, declared?.domain ?? 0);
  while (rest.kind === "sequence" && rest.first.kind === "apply") {
    const name = nameIn(rest.first.argument);
    if (name !== null) names.push(name);
    rest = rest.second;
  }
  return names;
}
export const nameIn = (value: unknown): string | null =>
  typeof value === "object" &&
  value !== null &&
  "kind" in value &&
  value.kind === "variable" &&
  "name" in value &&
  typeof value.name === "string"
    ? value.name
    : null;

/** Whether two functions are the same text about the same things. */
export function alike(left: Static | undefined, right: Static): boolean {
  /** Pairs that are being compared: a function may be in its own scope. */
  const assumed = new Map<Static, Static>();
  const same = (one: Static, other: Static): boolean => {
    if (one === other || assumed.get(one) === other) return true;
    if (one.kind === "builtin" && other.kind === "builtin") return one.name === other.name;
    if (one.kind !== "closure" || other.kind !== "closure") return false;
    if (one.lambda !== other.lambda || one.scope.size !== other.scope.size) return false;
    assumed.set(one, other);
    return [...one.scope].every(([name, meaning]) => sameMeaning(meaning, other.scope.get(name)));
  };
  const sameMeaning = (one: Meaning, other: Meaning | undefined): boolean => {
    if (one === other) return true;
    if (typeof one === "number" || typeof other !== "object") return false;
    if (one.kind === "constant" || other.kind === "constant") return false;
    if (one.kind === "value" || other.kind === "value") return false;
    if (one.kind === "outside" || other.kind === "outside")
      return (
        one.kind === "outside" &&
        other.kind === "outside" &&
        one.items.length === other.items.length &&
        one.items.every((item, at) => sameMeaning(item, other.items[at]))
      );
    return same(one, other);
  };
  return left !== undefined && same(left, right);
}
