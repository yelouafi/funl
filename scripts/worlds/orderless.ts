/**
 * Functions for which it doesn't matter when they are called: whatever is known by then, such a call ends,
 * and it has one answer at most. Most types are like that. So `string[name]` may be moved to where the
 * name has its value, though it is written before that in `(name: string, k) = xs[i: int]`.
 */
import type { Atom, Expression } from "../../src/index.ts";
import { closureOf, isFunction } from "./meaning.ts";
import type { Lambda, Scope } from "./meaning.ts";
import { withParts } from "./program.ts";

export function isOrderless(
  lambda: Lambda,
  scope: Scope,
  running: readonly Lambda[] = [],
): boolean {
  if (lambda.parameter.kind !== "name") return false;
  const own = lambda.parameter.name;
  const inside = [...running, lambda];
  /**
   * Without a value to go by, a recursion may not end. But behind an `if` or a loop that first asks for
   * the parameter it doesn't even start.
   */
  const isEnding = (callee: Lambda, isGuarded: boolean): boolean =>
    isGuarded || !inside.includes(callee);
  const isFineCall = (callee: Atom, locals: ReadonlySet<string>, isGuarded: boolean): boolean => {
    if (callee.kind === "builtin") return callee.name !== "type";
    if (callee.kind === "lambda") return isOrderless(callee, scope, inside);
    if (callee.kind !== "variable" || locals.has(callee.name)) return false;
    const meaning = scope.get(callee.name);
    if (meaning === undefined || !isFunction(meaning)) return false;
    if (meaning.kind === "builtin") return true;
    const closure = closureOf(meaning);
    if (closure === null || !isEnding(closure.lambda, isGuarded)) return false;
    return inside.includes(closure.lambda) || isOrderless(closure.lambda, closure.scope, inside);
  };
  /**
   * `isEnclosed` is so in a loop or a condition: several answers don't show there, and a search through
   * a tuple ends, as it doesn't start before the tuple is known.
   */
  const isFine = (
    part: Expression,
    locals: ReadonlySet<string>,
    isEnclosed: boolean,
    isGuarded: boolean,
  ): boolean => {
    const go = (each: Expression): boolean => isFine(each, locals, isEnclosed, isGuarded);
    switch (part.kind) {
      case "integer":
      case "char":
      case "builtin":
      case "variable":
      case "tuple":
      case "lambda":
      case "fail":
      case "compare":
      case "arithmetic":
        return true;
      case "apply": {
        const { callee, argument } = part;
        const isItem = callee.kind === "variable" && locals.has(callee.name);
        return isItem
          ? isEnclosed || argument.kind === "integer"
          : isFineCall(callee, locals, isGuarded);
      }
      case "exists":
        return isFine(part.body, new Set([...locals, part.name]), isEnclosed, isGuarded);
      case "sequence":
        return go(part.first) && go(part.second);
      case "equal":
        return go(part.right);
      case "check":
        return go(part.body);
      case "ascription":
        return isFineCall(part.type, locals, isGuarded) && go(part.body);
      case "ofType":
        return isFineCall(part.type, locals, isGuarded);
      case "choice":
        return isEnclosed && go(part.left) && go(part.right);
      case "all":
      case "one":
        return isFine(part.body, locals, true, isGuarded);
      case "for":
      case "if": {
        const after = new Set(locals);
        for (let each = part.condition; ;) {
          if (each.kind === "exists") after.add(each.name);
          if (each.kind !== "exists" && each.kind !== "sequence") break;
          each = each.kind === "exists" ? each.body : each.second;
        }
        if (!isFine(part.condition, locals, true, isGuarded)) return false;
        const isLater = isGuarded || asksFirst(part.condition, parameters);
        if (part.kind === "for") return isFine(part.body, after, true, isLater);
        return (
          isFine(part.thenBody, after, isEnclosed, isLater) &&
          isFine(part.elseBody, locals, isEnclosed, isLater)
        );
      }
      case "var":
      case "set":
      case "current":
        return false;
    }
  };
  const parameters = namesOfParameter(own, lambda.body);
  return isFine(lambda.body, new Set([own]), false, false);
}
/** The names that the parameter has: in a parsed function `t := any[t']` comes first. */
function namesOfParameter(own: string, body: Expression): ReadonlySet<string> {
  const names = new Set([own]);
  for (let rest = body; rest.kind === "exists" || rest.kind === "sequence";) {
    if (rest.kind === "sequence") {
      const { first } = rest;
      if (first.kind !== "equal" || first.left.kind !== "variable") break;
      const { right } = first;
      const value =
        right.kind === "apply" && right.callee.kind === "builtin" ? right.argument : right;
      if (value.kind !== "variable" || !names.has(value.name)) break;
      names.add(first.left.name);
    }
    rest = rest.kind === "exists" ? rest.body : rest.second;
  }
  return names;
}
/**
 * Whether the first thing in a condition is to ask for one of these names, which come from outside. So
 * nothing that follows, and no branch, is looked at before it has a value.
 */
function asksFirst(condition: Expression, names: ReadonlySet<string>): boolean {
  const isAsked = (atom: Atom): boolean => atom.kind === "variable" && names.has(atom.name);
  let first = condition;
  while (first.kind === "exists" || first.kind === "sequence") {
    if (first.kind === "exists" && names.has(first.name)) return false;
    first = first.kind === "exists" ? first.body : first.first;
  }
  if (first.kind === "compare") return isAsked(first.left) || isAsked(first.right);
  if (first.kind !== "equal") return false;
  const { left, right } = first;
  if (isAsked(left))
    return right.kind === "tuple" || right.kind === "integer" || right.kind === "char";
  // `x = xs[i]`, as in `x: xs`.
  return right.kind === "apply" && isAsked(right.callee);
}

/**
 * Whether a call may leave an `if` or a `one` waiting. The Machine lets nothing later choose until such a
 * part has run, as what it chooses would come first. So `small[n]` with an `if` in `small` is stuck before
 * a search that gives n, where `string[n]` isn't.
 */
export function holdsChoices(
  lambda: Lambda,
  scope: Scope,
  running: readonly Lambda[] = [],
): boolean {
  if (running.includes(lambda)) return false;
  const inside = [...running, lambda];
  let holds = false;
  const visit = (part: Expression): Expression => {
    // What is in these is a search of its own.
    if (part.kind === "check" || part.kind === "all") return part;
    if (part.kind === "if" || part.kind === "one") holds = true;
    if (part.kind === "lambda") return { ...part, body: visit(part.body) };
    const callee =
      part.kind === "apply" ? part.callee : part.kind === "ascription" ? part.type : null;
    const meaning = callee?.kind === "variable" ? scope.get(callee.name) : undefined;
    const closure = meaning !== undefined && isFunction(meaning) ? closureOf(meaning) : null;
    if (closure !== null && holdsChoices(closure.lambda, closure.scope, inside)) holds = true;
    return withParts(part, visit);
  };
  visit(lambda.body);
  return holds;
}
