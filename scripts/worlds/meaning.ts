// What names stand for while a program is translated. Functions are not
// values of the core language, so each has to be known at this point.
import { bodySpine } from "../../src/ast.ts";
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
/** A recursive function apart for the functions that one call gives to it. */
export interface Special {
  readonly of: string;
  /** How many inputs at the end are values that the given functions mention. */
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
/** A name is a place, a function, or a constant that is computed at each use. */
export type Meaning =
  | number
  | Static
  | { readonly kind: "constant"; readonly value: Expression; readonly scope: Scope };
export type Scope = ReadonlyMap<string, Meaning>;
export const bind = (scope: Scope, name: string, meaning: Meaning): Scope =>
  new Map(scope).set(name, meaning);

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

/**
 * The function that an expression is, if that is clear without running it:
 * a lambda, a name, or a call like `array[nat]` that returns a function.
 */
export function staticOf(expression: Expression, scope: Scope): Static | null {
  switch (expression.kind) {
    case "lambda":
      return { kind: "closure", lambda: expression, scope };
    case "builtin":
      return { kind: "builtin", name: expression.name };
    case "variable": {
      const meaning = scope.get(expression.name);
      if (meaning === undefined || typeof meaning === "number") return null;
      return meaning.kind === "constant" ? null : meaning;
    }
    case "exists":
      return staticOf(expression.body, without(scope, expression.name));
    case "equal": {
      return staticOf(expression.right, scope);
    }
    case "sequence": {
      // `a = b = value` names the value twice.
      const names: string[] = [];
      let { first: value } = expression;
      while (value.kind === "equal" && value.left.kind === "variable") {
        names.push(value.left.name);
        value = value.right;
      }
      const known = names.length === 0 ? null : staticOf(value, scope);
      const inside =
        known === null ? scope : names.reduce((all, name) => bind(all, name, known), scope);
      return staticOf(expression.second, inside);
    }
    case "apply": {
      const callee = staticOf(expression.callee, scope);
      const argument = staticOf(expression.argument, scope);
      if (callee === null || argument === null) return null;
      if (callee.kind === "builtin")
        return callee.name === "type" || callee.name === "any" ? argument : null;
      const known = closureOf(callee);
      if (known === null) return null;
      const inside = bind(known.scope, parameterName(known.lambda), argument);
      return staticOf(known.lambda.body, inside);
    }
    default:
      return null;
  }
}
export const without = (scope: Scope, name: string): Scope => {
  const rest = new Map(scope);
  rest.delete(name);
  return rest;
};
/** The term and scope of a function whose body can be run at a call. */
export function closureOf(known: Static): { lambda: Lambda; scope: Scope } | null {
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
