// What a program is made of, and which of its types give back what they accept.
import { bodySpine, patternNames } from "../../src/ast.ts";
import { parse } from "../../src/index.ts";
import type { Atom, Expression } from "../../src/index.ts";

export type Lambda = Extract<Atom, { readonly kind: "lambda" }>;

/** The program's definitions of functions, its other names and statements, and its last expression. */
export interface Parts {
  readonly names: readonly string[];
  readonly functions: ReadonlyMap<string, Lambda>;
  readonly others: readonly Expression[];
  readonly last: Expression;
}
export function partsOf(program: Expression): Parts {
  const names: string[] = [];
  const functions = new Map<string, Lambda>();
  const others: Expression[] = [];
  let rest = program;
  for (;;) {
    if (rest.kind === "exists") {
      names.push(rest.name);
      rest = rest.body;
    } else if (rest.kind === "sequence") {
      const { first } = rest;
      const isNew =
        first.kind === "equal" && first.left.kind === "variable" && !functions.has(first.left.name);
      if (isNew && first.left.kind === "variable" && first.right.kind === "lambda")
        functions.set(first.left.name, first.right);
      else others.push(first);
      rest = rest.second;
    } else return { names, functions, others, last: rest };
  }
}

/**
 * The type that a call gives, if it is written at the end of the function that is called, as in
 * `place(h: heap) := ((p: nat)<decides> => { … })`. `functions` are all of the program.
 */
export function typeGivenBy(
  made: Expression,
  types: ReadonlyMap<string, Lambda>,
  functions: ReadonlyMap<string, Lambda>,
): Lambda | null {
  const call = made.kind === "check" ? made.body : made;
  if (call.kind !== "apply" || call.callee.kind !== "variable") return null;
  const lambda = types.get(call.callee.name);
  if (lambda === undefined) return null;
  const { names: own, rest: value } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  let rest = value;
  const bound = [...own, ...patternNames(lambda.parameter)];
  for (; rest.kind === "exists"; rest = rest.body) bound.push(rest.name);
  // A name that hides a function here means another type than it does for the caller.
  return rest.kind === "lambda" && !bound.some((name) => functions.has(name)) ? rest : null;
}

/** The tuple and the name in a condition that is just `x: xs`. */
export function wholeTuple(condition: Expression): { tuple: Atom; name: string } | null {
  if (condition.kind !== "exists" || condition.body.kind !== "exists") return null;
  const { name: item, body: inner } = condition;
  const { name: index, body } = inner;
  if (body.kind !== "equal" || body.left.kind !== "variable" || body.left.name !== item)
    return null;
  const { right } = body;
  if (right.kind !== "apply" || right.argument.kind !== "variable") return null;
  if (right.argument.name !== index || right.callee.kind !== "variable") return null;
  return right.callee.name === index || right.callee.name === item
    ? null
    : { tuple: right.callee, name: item };
}

/**
 * To ask whether a type gives back the value that it accepts, and not another. `types` are the
 * functions that names mean where the type stands. The answers are kept.
 */
export function givesBack(): (type: Atom, types: ReadonlyMap<string, Lambda>) => boolean {
  const givingBack = new Map<Lambda, boolean>();
  const isGivenBack = (type: Atom, types: ReadonlyMap<string, Lambda>): boolean => {
    if (type.kind === "builtin")
      return ["int", "char", "string", "any", "tuple"].includes(type.name);
    const lambda = type.kind === "variable" ? types.get(type.name) : type;
    if (lambda?.kind !== "lambda" || lambda.parameter.kind !== "name") return false;
    const found = givingBack.get(lambda);
    if (found !== undefined) return found;
    // By induction on the call: one inside of it may be taken to give back its argument.
    givingBack.set(lambda, true);
    const { name } = lambda.parameter;
    const result = isSame(
      lambda.body,
      new Set([name]),
      new Map([...types].filter(([own]) => own !== name)),
    );
    // If not, then what was found with that is open again.
    if (!result) for (const [each, was] of givingBack) if (was) givingBack.delete(each);
    givingBack.set(lambda, result);
    return result;
  };
  /** Whether an expression, if it has a value, has that of these names. They grow on the way. */
  function isSame(
    expression: Expression,
    same: Set<string>,
    types: ReadonlyMap<string, Lambda>,
  ): boolean {
    switch (expression.kind) {
      case "fail":
        return true;
      case "variable":
        return same.has(expression.name);
      case "exists": {
        const { name, body } = expression;
        same.delete(name);
        return isSame(body, same, new Map([...types].filter(([own]) => own !== name)));
      }
      case "sequence": {
        const { first, second } = expression;
        // `x = (y = e)` gives both names the value of e.
        const named: string[] = [];
        let value = first;
        for (; value.kind === "equal" && value.left.kind === "variable"; value = value.right)
          named.push(value.left.name);
        if (isSame(value, new Set(same), types)) for (const name of named) same.add(name);
        else if (value.kind === "variable" && named.some((name) => same.has(name)))
          same.add(value.name);
        return isSame(second, same, types);
      }
      case "apply":
        return isSame(expression.argument, same, types) && isGivenBack(expression.callee, types);
      case "check":
      case "ascription":
        return isSame(expression.body, same, types);
      case "choice":
        return (
          isSame(expression.left, new Set(same), types) &&
          isSame(expression.right, new Set(same), types)
        );
      case "for": {
        // `for (x: xs) { t[x] }` gives xs, if t gives back each item.
        const items = wholeTuple(expression.condition);
        const { body, input } = expression;
        if (items === null || items.tuple.kind !== "variable" || !same.has(items.tuple.name))
          return false;
        const hidden = new Map(types);
        for (const name of namesOf(expression.condition)) hidden.delete(name);
        const inner = new Set([items.name]);
        // Matched against a value, a loop gives what it calls an item here.
        return isSame(body, inner, hidden) && (input === undefined || inner.has(input.item));
      }
      case "if": {
        const { thenBody, elseBody } = expression;
        // Names of the condition may hide others in the branch.
        const inner = new Set(same);
        const hidden = new Map(types);
        for (const name of namesOf(expression.condition)) {
          inner.delete(name);
          hidden.delete(name);
        }
        return isSame(thenBody, inner, hidden) && isSame(elseBody, new Set(same), types);
      }
      default:
        return false;
    }
  }
  return isGivenBack;
}

/** The names that a condition declares for the branch after it. */
export const namesOf = (condition: Expression): readonly string[] => {
  if (condition.kind === "exists") return [condition.name, ...namesOf(condition.body)];
  return condition.kind === "sequence" ? namesOf(condition.second) : [];
};

/** The same expression with others for the parts that are run with it, in the order that they run. */
export function withParts(
  expression: Expression,
  change: (part: Expression) => Expression,
): Expression {
  switch (expression.kind) {
    case "exists":
    case "all":
    case "one":
    case "check":
    case "ascription":
      return { ...expression, body: change(expression.body) };
    case "sequence": {
      const first = change(expression.first);
      return { ...expression, first, second: change(expression.second) };
    }
    case "equal":
      return { ...expression, right: change(expression.right) };
    case "choice": {
      const left = change(expression.left);
      return { ...expression, left, right: change(expression.right) };
    }
    case "if": {
      const condition = change(expression.condition);
      const thenBody = change(expression.thenBody);
      return { ...expression, condition, thenBody, elseBody: change(expression.elseBody) };
    }
    case "for": {
      const condition = change(expression.condition);
      return { ...expression, condition, body: change(expression.body) };
    }
    case "var":
    case "set":
      return { ...expression, value: change(expression.value) };
    default:
      // The others have only atoms in them.
      return expression;
  }
}

/** The places of this are in another text than the program's. */
function withoutPlaces(expression: Expression): Expression {
  const { source: _place, ...rest } =
    expression.kind === "lambda"
      ? { ...expression, body: withoutPlaces(expression.body) }
      : withParts(expression, withoutPlaces);
  return rest;
}
/** A type that isn't in the program, but written by the checker. */
export function typeFrom(source: string): Lambda {
  const type = withoutPlaces(parse(source));
  if (type.kind !== "lambda") throw new Error("A type that is no function.");
  return type;
}
