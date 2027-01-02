/**
 * What the values of a var seem to be, for the function that `vars.ts` makes of a loop. All of this is
 * a guess: the function tests its arguments, so if one is wrong, then the program isn't proved.
 */
import { subexpressions } from "../../src/ast.ts";
import { parse } from "../../src/index.ts";
import type { Atom, Expression } from "../../src/index.ts";
import type { Lambda } from "./program.ts";
import { wholeTuple } from "./types.ts";

/** What a var is at all times, if that is easy to see. */
export type Kind = "int" | "tuple";
export type Kinds = ReadonlyMap<string, Kind>;
export const builtin = (name: "int" | "tuple" | "any"): Atom => ({ kind: "builtin", name });
/** A type that is written here. */
export function typeFrom(source: string): Atom {
  const type = parse(source);
  if (type.kind !== "lambda") throw new Error("A type that is no function.");
  return type;
}
/** What the kind of a tuple's items is kept under. No name looks like this. */
export const itemOf = (name: string): string => `${name}[]`;
/** Of which kind a value seems to be, if the vars and other names are of these kinds. */
export function kindOf(expression: Expression, kinds: Kinds): Kind | undefined {
  switch (expression.kind) {
    case "integer":
      return "int";
    case "tuple":
    case "for":
    case "all":
      return "tuple";
    case "current":
    case "variable":
      return kinds.get(expression.name);
    case "arithmetic":
      return expression.operator === "+"
        ? (kindOf(expression.left, kinds) ?? kindOf(expression.right, kinds))
        : "int";
    case "apply": {
      const { callee } = expression;
      if (callee.kind === "builtin") return kindOfType(callee);
      return callee.kind === "variable" ? kinds.get(itemOf(callee.name)) : undefined;
    }
    case "equal":
      return kindOf(expression.right, kinds);
    case "choice": {
      const kind = kindOf(expression.left, kinds);
      return kind === kindOf(expression.right, kinds) ? kind : undefined;
    }
    case "exists":
    case "check":
      return kindOf(expression.body, kinds);
    case "sequence":
      return kindOf(expression.second, kinds);
    case "if": {
      const kind = kindOf(expression.thenBody, kinds);
      return kind === kindOf(expression.elseBody, kinds) ? kind : undefined;
    }
    default:
      return undefined;
  }
}
/** Of which kind the values are that a type accepts: `type{n: int where …}` starts with `int[u]`. */
export function kindOfType(type: Atom, functions?: ReadonlyMap<string, Lambda>): Kind | undefined {
  if (type.kind === "builtin")
    return type.name === "int" ? "int" : type.name === "tuple" ? "tuple" : undefined;
  const lambda = type.kind === "variable" ? functions?.get(type.name) : type;
  if (lambda?.kind !== "lambda" || lambda.parameter.kind !== "name") return undefined;
  return tested(lambda.body, lambda.parameter.name, functions);
}
/** Of which kind this says that a name is: `int[x]`. */
function tested(
  part: Expression,
  name: string,
  functions?: ReadonlyMap<string, Lambda>,
): Kind | undefined {
  if (part.kind === "apply" && part.argument.kind === "variable" && part.argument.name === name)
    return kindOfType(part.callee, functions);
  return firstOf(subexpressions(part), (inner) => tested(inner, name, functions));
}
/** The same for the items of what a type accepts, as in `type{xs: tuple where for (x: xs) { int[x] }}`. */
export function kindOfItems(
  type: Expression,
  functions: ReadonlyMap<string, Lambda>,
): Kind | undefined {
  const lambda = type.kind === "variable" ? functions.get(type.name) : type;
  if (lambda === undefined || lambda.kind === "builtin") return undefined;
  const item = lambda.kind === "for" ? wholeTuple(lambda.condition)?.name : undefined;
  if (lambda.kind === "for" && item !== undefined) return tested(lambda.body, item, functions);
  return firstOf(subexpressions(lambda), (inner) => kindOfItems(inner, functions));
}
function firstOf<Item, Found>(
  items: readonly Item[],
  find: (item: Item) => Found | undefined,
): Found | undefined {
  for (const item of items) {
    const found = find(item);
    if (found !== undefined) return found;
  }
  return undefined;
}
/** Of which kinds the names are that a condition gives a value, as far as that is easy to see. */
export function kindsAfter(condition: Expression, kinds: Kinds): Kinds {
  if (condition.kind === "exists") return kindsAfter(condition.body, kinds);
  if (condition.kind === "sequence")
    return kindsAfter(condition.second, kindsAfter(condition.first, kinds));
  if (condition.kind !== "equal" || condition.left.kind !== "variable") return kinds;
  const kind = kindOf(condition.right, kinds);
  return kind === undefined ? kinds : new Map(kinds).set(condition.left.name, kind);
}
/** The type of a list of which each item is one value of this kind, or a tuple with these. */
export function listType(kinds: readonly (Kind | undefined)[]): Atom {
  if (kinds.length === 0) return builtin("tuple");
  const names = kinds.map((_, at) => `x${at}`);
  const tests = kinds.map((kind, at) => `${kind ?? "any"}[x${at}]`).join("; ");
  const body =
    kinds.length === 1
      ? tests.replaceAll("x0", "x")
      : `exists ${names.join(", ")} { x = (${names.join(", ")}); ${tests} }`;
  return typeFrom(`type{xs: tuple where for (x: xs) { ${body} }}`);
}
/** Whether this var is counted with. Of `a + b` that isn't clear, as tuples are joined like that. */
export const isCounted = (name: string, expression: Expression): boolean =>
  ((expression.kind === "compare" ||
    (expression.kind === "arithmetic" && expression.operator !== "+")) &&
    [expression.left, expression.right].some(
      (side) => side.kind === "current" && side.name === name,
    )) ||
  subexpressions(expression).some((part) => isCounted(name, part));
/**
 * Whether this looks as if it may fail. If that is wrong, the loop that it is in isn't proved. `open`
 * are the names that are declared in it and have no value so far: an equation with any other is a test.
 */
export function mayFail(expression: Expression, open = new Set<string>()): boolean {
  const any = (...parts: readonly Expression[]): boolean =>
    parts.some((part) => mayFail(part, open));
  switch (expression.kind) {
    case "compare":
    case "fail":
    case "one":
    case "choice":
      return true;
    case "apply":
      return expression.typeCheck !== true;
    case "check":
      return expression.effect !== "succeeds";
    case "all":
      return false;
    case "exists":
      open.add(expression.name);
      return any(expression.body);
    case "equal": {
      const { left, right } = expression;
      return left.kind !== "variable" || !open.delete(left.name) || any(right);
    }
    case "if":
      return any(expression.thenBody, expression.elseBody);
    case "for":
      return any(expression.body);
    default:
      return any(...subexpressions(expression));
  }
}
