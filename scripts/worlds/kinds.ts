/**
 * What the values of a var seem to be, for the function that `vars.ts` makes of a loop. All of this is
 * a guess: the function tests its arguments, so if one is wrong, then the program isn't proved.
 */
import { bodySpine, subexpressions } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { typeFrom } from "./program.ts";
import type { Lambda } from "./program.ts";
import { wholeTuple } from "./types.ts";

/** What a var is at all times, if that is easy to see. */
export const allKinds = ["int", "char", "numbers", "string", "tuple"] as const;
export type Kind = (typeof allKinds)[number];
export type Kinds = ReadonlyMap<string, Kind>;
export const builtin = (name: Exclude<Kind, "numbers"> | "any"): Atom => ({
  kind: "builtin",
  name,
});
/** The test that x is of this kind. */
const testOf = (kind: Kind | undefined, x: string): string =>
  kind === "numbers" ? `tuple[${x}]; for (n: ${x}) { int[n] }` : `${kind ?? "any"}[${x}]`;
/** What a value of this kind is accepted by. */
export const typeOfKind = (kind: Kind | undefined): Atom =>
  kind === "numbers"
    ? typeFrom("type{xs: tuple where for (x: xs) { int[x] }}")
    : builtin(kind ?? "any");
/** What the items are of all tuples of this kind, and the other way around. */
const kindOfItem = (kind: Kind | undefined): Kind | undefined =>
  kind === "string" ? "char" : kind === "numbers" ? "int" : undefined;
const listOf = (item: Kind | undefined): Kind =>
  item === "char" ? "string" : item === "int" ? "numbers" : "tuple";
const isTuple = (kind: Kind | undefined): boolean =>
  kind === "tuple" || kindOfItem(kind) !== undefined;
/** What the kind of a tuple's items, or of a function's results, is kept under. No name looks like this. */
export const itemOf = (name: string): string => `${name}[]`;
const isEmpty = (value: Expression): boolean => value.kind === "tuple" && value.items.length === 0;
/** Of which kind two tuples are that are joined, or the sum of two numbers. */
function kindOfSum(left: Kind | undefined, right: Kind | undefined): Kind | undefined {
  if (left === right) return left;
  if (isTuple(left) || isTuple(right)) return "tuple";
  return left ?? right;
}
/** Of which kind all of these are. `()` is of each kind of tuples. */
export function kindOfAll(values: readonly Expression[], kinds: Kinds): Kind | undefined {
  const others = values.filter((value) => !isEmpty(value));
  const found = new Set(others.map((value) => kindOf(value, kinds)));
  const [kind] = found;
  if ([...found].every(isTuple)) return found.size === 1 ? kind : "tuple";
  return found.size === 1 && others.length === values.length ? kind : undefined;
}
/** Of which kind a value seems to be, if the vars and other names are of these kinds. */
export function kindOf(expression: Expression, kinds: Kinds): Kind | undefined {
  switch (expression.kind) {
    case "integer":
      return "int";
    case "char":
      return "char";
    case "tuple": {
      const found = new Set(expression.items.map((item) => kindOf(item, kinds)));
      const [item] = found;
      return found.size === 1 ? listOf(item) : "tuple";
    }
    case "for":
      return listOf(kindOf(expression.body, kindsAfter(expression.condition, kinds)));
    case "all":
      return "tuple";
    case "current":
    case "variable":
      return kinds.get(expression.name);
    case "arithmetic": {
      const { operator, left, right } = expression;
      if (operator !== "+") return "int";
      if (isEmpty(left)) return kindOf(right, kinds);
      return isEmpty(right)
        ? kindOf(left, kinds)
        : kindOfSum(kindOf(left, kinds), kindOf(right, kinds));
    }
    case "apply": {
      const { callee } = expression;
      if (callee.kind === "builtin") return kindOfType(callee);
      if (callee.kind !== "variable" && callee.kind !== "current") return undefined;
      const { name } = callee;
      return kinds.get(itemOf(name)) ?? kindOfItem(kinds.get(name));
    }
    case "equal":
      return kindOf(expression.right, kinds);
    case "choice":
      return kindOfAll([expression.left, expression.right], kinds);
    case "exists":
    case "check":
      return kindOf(expression.body, kinds);
    case "sequence":
      return kindOf(expression.second, kindsAfter(expression.first, kinds));
    case "if":
      return kindOfAll([expression.thenBody, expression.elseBody], kinds);
    default:
      return undefined;
  }
}
/** What is left to look into inside of a type: not the type itself, as it may be recursive. */
const functionsIn = (
  type: Expression,
  functions: ReadonlyMap<string, Lambda>,
): ReadonlyMap<string, Lambda> =>
  type.kind === "variable"
    ? new Map([...functions].filter(([name]) => name !== type.name))
    : functions;
/** Of which kind the values are that a type accepts: `type{n: int where …}` starts with `int[u]`. */
export function kindOfType(
  type: Atom,
  functions: ReadonlyMap<string, Lambda> = new Map(),
): Kind | undefined {
  if (type.kind === "builtin") return allKinds.find((kind) => kind === type.name);
  const lambda = type.kind === "variable" ? functions.get(type.name) : type;
  if (lambda?.kind !== "lambda" || lambda.parameter.kind !== "name") return undefined;
  const others = functionsIn(type, functions);
  const kind = tested(lambda.body, lambda.parameter.name, others);
  return kind === "tuple" ? listOf(kindOfItems(lambda, others)) : kind;
}
/** Of which kind a function's results are, if their type is declared. */
export function kindOfResults(
  lambda: Lambda,
  functions: ReadonlyMap<string, Lambda>,
): Kind | undefined {
  let { rest } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  while (rest.kind === "exists" || rest.kind === "sequence")
    rest = rest.kind === "exists" ? rest.body : rest.second;
  return rest.kind === "ascription" ? kindOfType(rest.type, functions) : undefined;
}
/** Of which kind this says that a name is: `int[x]`. */
function tested(
  part: Expression,
  name: string,
  functions: ReadonlyMap<string, Lambda>,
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
  const others = functionsIn(type, functions);
  const item = lambda.kind === "for" ? wholeTuple(lambda.condition)?.name : undefined;
  if (lambda.kind === "for" && item !== undefined) return tested(lambda.body, item, others);
  return firstOf(subexpressions(lambda), (inner) => kindOfItems(inner, others));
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
/** The same for all names that are given a value inside of this, if no two of them are alike. */
export function kindsInside(body: Expression, kinds: Kinds): Kinds {
  // A var mostly stays of the kind that it has at first.
  const first = body.kind === "var" ? kindOf(body.value, kinds) : undefined;
  const before =
    body.kind === "var" && first !== undefined
      ? new Map(kinds).set(body.name, first)
      : kindsAfter(body, kinds);
  return subexpressions(body).reduce((found, part) => kindsInside(part, found), before);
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
  const tests = kinds.map((kind, at) => testOf(kind, `x${at}`)).join("; ");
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
