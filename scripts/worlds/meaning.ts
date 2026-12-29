// What names stand for while a program is translated. Functions are not
// values of the core language, so each has to be known at this point.
import { bodySpine, freeVariables } from "../../src/ast.ts";
import type { BuiltinName } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import type { Claim, Count, Goal } from "./core.ts";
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
   * Taken by its promises where it is called. As in Verse, that is a function
   * with a declared range; one that calls itself has to be too. The body of
   * any other function is run at the call.
   */
  readonly opaque: boolean;
  readonly body: Goal;
  /** The loops of the body, each after those it calls. */
  readonly helpers: readonly Helper[];
  /** What the parameters' types accept: any one of these. */
  readonly accepts: readonly Conditions[];
  /** Prove it for any arguments, although its parameters accept fewer. */
  readonly takesAnything?: boolean;
  readonly count: Count;
  /** What the declared range says of the result: any one of these. */
  readonly gives: readonly Conditions[];
  /** Parameters that are functions, which the body calls by these promises. */
  readonly assumed: readonly Assumed[];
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
/** A name is a place, a function, or a constant that is computed at each use. */
export type Meaning =
  | number
  | Static
  | Outside
  | { readonly kind: "constant"; readonly value: Expression; readonly scope: Scope };
export type Scope = ReadonlyMap<string, Meaning>;
export const bind = (scope: Scope, name: string, meaning: Meaning): Scope =>
  new Map(scope).set(name, meaning);

/** The functions that claims about these definitions use as types. */
export function typesIn(definitions: readonly Definition[]): ReadonlySet<string> {
  const names = new Set<string>();
  const visit = (claim: Claim): void => {
    if (claim.kind === "accepted") names.add(claim.by);
    if (claim.kind === "each") visit(claim.item);
  };
  for (const { accepts, gives, assumed } of definitions)
    for (const each of [{ accepts, gives }, ...assumed])
      [...each.accepts, ...each.gives].flat().forEach(visit);
  return names;
}

/** The scope each top-level function is defined in. */
export const scopes = new WeakMap<Lambda, Scope>();
export function scopeOf(lambda: Lambda): Scope {
  const scope = scopes.get(lambda);
  if (scope === undefined) throw new Error("A definition without its scope.");
  return scope;
}

export function parameterName({ parameter }: Lambda): string {
  if (parameter.kind !== "name") throw new Unsupported("a pattern as parameter");
  return parameter.name;
}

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
interface Items {
  readonly kind: "items";
  readonly items: readonly (Static | Items | null)[];
}
/**
 * The function that an expression is, if that is clear without running it:
 * a lambda, a name, or a call like `array[nat]` that returns a function.
 */
export function staticOf(expression: Expression, scope: Scope): Static | null {
  const found = staticIn(expression, scope, new Map());
  return found?.kind === "items" ? null : found;
}
function staticIn(
  expression: Expression,
  scope: Scope,
  tuples: ReadonlyMap<string, Items>,
): Static | Items | null {
  switch (expression.kind) {
    case "lambda":
      return { kind: "closure", lambda: expression, scope };
    case "builtin":
      return { kind: "builtin", name: expression.name };
    case "variable": {
      const meaning = scope.get(expression.name);
      if (meaning === undefined || typeof meaning === "number")
        return tuples.get(expression.name) ?? null;
      return meaning.kind === "constant" || meaning.kind === "outside" ? null : meaning;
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
    case "equal":
      return staticIn(expression.right, scope, tuples);
    case "sequence": {
      const found = named(expression.first, scope, tuples);
      let inside = scope;
      const inner = new Map(tuples);
      for (const [name, value] of found)
        if (value.kind === "items") inner.set(name, value);
        else inside = bind(inside, name, value);
      return staticIn(expression.second, inside, inner);
    }
    case "apply": {
      const callee = staticIn(expression.callee, scope, tuples);
      const argument = staticIn(expression.argument, scope, tuples);
      if (callee === null || callee.kind === "items" || argument === null) return null;
      if (callee.kind === "builtin")
        return callee.name === "type" || callee.name === "any" ? argument : null;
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
/** The names that a statement gives to functions: `f = g`, or `p = (f, g)`. */
function named(
  statement: Expression,
  scope: Scope,
  tuples: ReadonlyMap<string, Items>,
): readonly (readonly [string, Static | Items])[] {
  // `a = b = value` names the value twice.
  const names: string[] = [];
  let value = statement;
  while (value.kind === "equal" && value.left.kind === "variable") {
    names.push(value.left.name);
    value = value.right;
  }
  const whole = names.flatMap((name) => tuples.get(name) ?? [])[0];
  if (value.kind === "tuple" && whole?.items.length === value.items.length)
    return value.items.flatMap((item, at) => {
      const known = whole.items[at];
      return item.kind === "variable" && known !== undefined && known !== null
        ? [[item.name, known] as const]
        : [];
    });
  const known = staticIn(value, scope, tuples);
  return known === null ? [] : names.map((name) => [name, known] as const);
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
  const moveMeaning = (meaning: number | Static | Outside): number | Static | Outside => {
    if (typeof meaning === "number") return movePlace(meaning);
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
