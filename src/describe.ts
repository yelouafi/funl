import {
  freeVariables,
  parameterPattern,
  parameterSource,
  patternNames,
  patternText,
  splitCondition,
} from "./ast.ts";
import type { Atom, Expression } from "./ast.ts";
import { atomStringText, charText } from "./lexer.ts";
import type { Operation, Value } from "./runtime.ts";
import { dereference, formatValue, knownString } from "./store.ts";
import type { Store } from "./store.ts";
import type { SourceRange } from "./source.ts";

/** Long enough for most example lines, short enough for one task row. */
const PREVIEW_LENGTH = 72;

/** Core syntax as code, truncated at the end. Showing the whole expression,
 * rather than a summary like "Introduce variable x", makes each expansion step
 * visible: `exists x { x = 7; x + 1 }` becomes `x = 7; x + 1`, and so on. */
export function expressionText(expression: Expression, maxLength = PREVIEW_LENGTH): string {
  const text = printExpression(expression, 0);
  return text.length > maxLength ? `${text.slice(0, maxLength - 1)}…` : text;
}

/** Trace messages quote code inline, so they use a shorter budget than task rows. */
export function codeSnippet(expression: Expression): string {
  return expressionText(expression, 32);
}

function printExpression(expression: Expression, depth: number): string {
  // Guard host-constructed deep ASTs; real examples stay far below this.
  if (depth > 24) return "…";
  const show = (child: Expression): string => printExpression(child, depth + 1);
  switch (expression.kind) {
    case "integer":
      return String(expression.value);
    case "char":
      return charText(expression.value);
    case "variable":
    case "current":
    case "builtin":
      return expression.name;
    case "tuple":
      // A string literal is lowered to its characters; it is shown as written.
      return (
        atomStringText(expression.items) ??
        `(${expression.items.map(show).join(", ")}${expression.items.length === 1 ? "," : ""})`
      );
    case "lambda": {
      const plain = plainBody(expression);
      return plain === null
        ? `(${patternText(expression.parameter)} => ${show(expression.body)})`
        : `(${parameterSource(expression)} => ${show(plain)})`;
    }
    case "one":
    case "all":
      return `${expression.kind} { ${show(expression.body)} }`;
    case "check":
      // Short messages quote a checked call as the source writes it: `f(x)`.
      return expression.effect === "succeeds" && expression.body.kind === "apply"
        ? callText(expression.body, show, "(", ")")
        : `check<${expression.effect}> { ${show(withoutResultMatch(expression.body))} }`;
    case "if":
      return `if (${show(expression.condition)}) then { ${show(expression.thenBody)} } else { ${show(expression.elseBody)} }`;
    case "for":
      return expression.input === undefined
        ? `for (${show(expression.condition)}) { ${show(expression.body)} }`
        : `${show(expression.input.argument)} ⇝ for (${show(expression.condition)}) ${expression.input.item} => { ${show(expression.body)} }`;
    case "exists":
      return `exists ${expression.name} { ${show(expression.body)} }`;
    case "var":
      return `var ${expression.name} := ${show(expression.value)}; ${show(expression.body)}`;
    case "set":
      return `set ${expression.name} = ${show(expression.value)}`;
    case "sequence":
      return `${show(expression.first)}; ${show(expression.second)}`;
    case "equal":
      return `${show(expression.left)} = ${show(expression.right)}`;
    case "choice":
      return `(${show(expression.left)} | ${show(expression.right)})`;
    case "arithmetic":
    case "compare":
      return `${show(expression.left)} ${expression.operator} ${show(expression.right)}`;
    case "apply":
      return callText(expression, show, "[", "]");
    case "ofType":
      return assertionText(expression, show);
    case "ascription":
      return show(expression.body);
    case "fail":
      return "fail";
  }
}

/**
 * Essential Verse's assertion as its rewriter prints it, `v |><fx> t`, with
 * `<succeeds>`, the effect of a function that writes none, left out.
 */
export function assertionText(
  expression: Extract<Expression, { kind: "ofType" }>,
  show: (child: Expression) => string,
): string {
  const effect = expression.effect === "succeeds" ? "" : `<${expression.effect}>`;
  return `${show(expression.value)} |>${effect} ${show(expression.type)}`;
}

/** `f[a, b]` or `f(a, b)`: a tuple argument other than a singleton goes between the brackets. */
function callText(
  expression: Extract<Expression, { kind: "apply" }>,
  show: (child: Expression) => string,
  open: string,
  close: string,
): string {
  const { callee, argument } = expression;
  const inside =
    // A string argument is one value, printed as written: f["ab"].
    argument.kind === "tuple" &&
    argument.items.length !== 1 &&
    atomStringText(argument.items) === null
      ? argument.items.map(show).join(", ")
      : show(argument);
  return `${show(callee)}${open}${inside}${close}`;
}

/** Where a task's value goes. A bound source variable keeps its name, so `x = 2`
 * after `x = 1` reads `2 → x (is 1)` rather than the puzzling `2 → 1`. */
export function showDestination(store: Store, destination: Value): string {
  const shown = formatValue(store, destination, { showInternalNames: false });
  if (destination.kind !== "variable") return shown;
  const name = store.cells.get(destination.id)?.name;
  if (name === undefined || name.startsWith("$")) return shown;
  return dereference(store, destination).kind === "variable" ? shown : `${name} (is ${shown})`;
}

/**
 * Tuples other than `(x,)` print their own parentheses, so a call lists
 * their items: `add[1, 2]`. Not a string, which is one value: `f["ab"]`.
 */
export function isMultiTuple(store: Store, value: Value): boolean {
  return (
    value.kind === "tuple" &&
    value.items.length !== 1 &&
    knownString(value.items.map((item) => dereference(store, item))) === null
  );
}

export function describeOperation(store: Store, operation: Operation): string {
  const show = (value: Value): string => formatValue(store, value, { showInternalNames: false });
  const to = (destination: Value): string => showDestination(store, destination);
  switch (operation.kind) {
    case "evaluate":
      // Code still to run, and where its value goes. Every task, code or
      // primitive, reads `work → destination`; the destination is unified with
      // the value, never overwritten.
      return `${expressionText(operation.expression)} → ${to(operation.destination)}`;
    case "unify": {
      const left = dereference(store, operation.left);
      const right = dereference(store, operation.right);
      // Only describe a fresh internal wire as recording a result. If already bound,
      // its remaining unification is a real constraint and must still read as one.
      for (const [destination, value] of [
        [left, right],
        [right, left],
      ] as const) {
        if (destination.kind !== "variable") continue;
        if (value.kind === "variable" && destination.id === value.id) continue;
        const name = store.cells.get(destination.id)?.name;
        if (name === "$discard") return `Record unused result from ${show(value)}`;
        if (name === "$result") return `Record program result from ${show(value)}`;
      }
      return `Match ${show(left)} with ${show(right)}`;
    }
    case "arithmetic":
    case "compare":
      return `${show(operation.left)} ${operation.operator} ${show(operation.right)} → ${to(operation.destination)}`;
    case "apply": {
      // A core application is Verse's f[x]: `f[a, b]`, `f[]`, `t[0]`.
      const callee = dereference(store, operation.callee);
      const argument = dereference(store, operation.argument);
      const inside =
        argument.kind === "tuple" && isMultiTuple(store, argument)
          ? argument.items.map(show).join(", ")
          : show(operation.argument);
      return `${show(callee)}[${inside}] → ${to(operation.destination)}`;
    }
    case "choose":
      return `Fork: ${operation.alternatives
        .map((alternative) => describeAlternative(store, alternative).label)
        .join(" | ")}`;
    case "verify":
      return `Verify (${patternText(parameterPattern(operation.lambda))} => …)`;
    case "opaque":
      return `${operation.name}[${show(operation.argument)}] by its declaration → ${to(operation.destination)}`;
    case "type-call":
      return `${operation.name}[${show(operation.argument)}], a type: one result or none → ${to(operation.destination)}`;
    case "assume":
      return `Assume the range ${expressionText(operation.check)} → ${to(operation.destination)}`;
    case "for-next":
      return `Next success of ${codeSnippet(splitCondition(operation.expression.condition).checks)} → ${to(operation.destination)}`;
    case "for-result":
      return `for's tuple ${show({ kind: "tuple", items: operation.items })}, once its bodies are done → ${to(operation.destination)}`;
  }
}

/** Name the alternative a branch took: the chosen subexpression when the choice
 * came from source, or the index constraint of a tuple lookup. */
export function describeAlternative(
  store: Store,
  operations: readonly Operation[],
): { readonly label: string; readonly source: SourceRange | null } {
  const [first] = operations;
  if (first === undefined) return { label: "(empty)", source: null };
  if (first.kind === "evaluate" && operations.length === 1) {
    // An alternative matched against an input is labelled by its term.
    const term = withoutResultMatch(first.expression);
    return { label: expressionText(term), source: first.expression.source ?? null };
  }
  if (first.kind === "unify") {
    const show = (value: Value): string => formatValue(store, value, { showInternalNames: false });
    return { label: `${show(first.left)} = ${show(first.right)}`, source: null };
  }
  return { label: describeOperation(store, first), source: null };
}

/**
 * `fact[2]` or `add[1, 2]`: the callee's name and its argument when the call
 * starts. The frame is the plain call f[x], which f(x) runs inside its check.
 */
export function callLabel(
  store: Store,
  operation: Pick<Extract<Operation, { kind: "apply" }>, "name" | "argument">,
): string {
  const show = (value: Value): string => formatValue(store, value, { showInternalNames: false });
  const argument = dereference(store, operation.argument);
  const inside =
    argument.kind === "tuple" && isMultiTuple(store, argument)
      ? argument.items.map(show).join(", ")
      : show(operation.argument);
  return `${operation.name}[${inside}]`;
}

/**
 * A function's body after the parameter's matches, when they add nothing to
 * what its pattern shows: MTup's `u = (x1, x2)` and `x = any[x']`. Such a
 * function is shown as the source writes it, `(r: any) => e` as `(r => e)`.
 * Null when another statement uses a part of the argument, as `x = int[x']`.
 */
function plainBody(lambda: Extract<Expression, { readonly kind: "lambda" }>): Expression | null {
  const pattern = parameterPattern(lambda);
  const parts = new Set([...patternNames(lambda.parameter), ...patternNames(pattern)]);
  let rest: Expression = lambda.body;
  let matched = 0;
  for (;;) {
    if (rest.kind === "exists") rest = rest.body;
    else if (
      rest.kind === "sequence" &&
      (isPlainMatch(rest.first, parts) || isUnusedValue(rest.first, parts, rest.second))
    ) {
      // A split's items are parts as well.
      if (rest.first.kind === "equal" && rest.first.right.kind === "tuple") {
        for (const item of rest.first.right.items) {
          if (item.kind === "variable") parts.add(item.name);
        }
      }
      rest = rest.second;
      matched++;
    } else break;
  }
  const unwrapped = withoutResultMatch(rest);
  if (unwrapped !== rest) matched++;
  rest = unwrapped;
  if (matched === 0) return null;
  const uses = freeVariables(rest);
  return [...parts].some((part) => uses.has(part)) ? null : rest;
}

/**
 * A tuple term as written, from its MTup match against an input u, as the
 * parser writes it: `exists parts, results { u = (parts); r1 = (p1 ⇝ t1);
 * …; (r1, …) }`. Each item is shown as its own term (withoutResultMatch).
 * Null for anything else.
 */
function matchedTuple(match: Expression): Expression | null {
  let body = match;
  const declared = new Set<string>();
  while (body.kind === "exists" && body.name.startsWith("'u")) {
    declared.add(body.name);
    body = body.body;
  }
  const steps: Expression[] = [];
  while (body.kind === "sequence") {
    steps.push(body.first);
    body = body.second;
  }
  const [split, ...items] = steps;
  const isDeclared = (atom: Atom): boolean => atom.kind === "variable" && declared.has(atom.name);
  if (
    split?.kind !== "equal" ||
    split.right.kind !== "tuple" ||
    !split.right.items.every(isDeclared) ||
    body.kind !== "tuple" ||
    !body.items.every(isDeclared) ||
    items.length !== body.items.length
  ) {
    return null;
  }
  const terms: Atom[] = [];
  for (const item of items) {
    if (item.kind !== "equal" || !isDeclared(item.left)) return null;
    const term = withoutResultMatch(item.right);
    // An item is shown as an atom; a compound item keeps its match.
    if (!isAtomExpression(term)) return null;
    terms.push(term);
  }
  return { kind: "tuple", items: terms };
}

function isAtomExpression(expression: Expression): expression is Atom {
  switch (expression.kind) {
    case "integer":
    case "char":
    case "variable":
    case "tuple":
    case "lambda":
    case "builtin":
    case "current":
      return true;
    default:
      return false;
  }
}

/**
 * The body without MFun's match of the result where the rule is an
 * equation, `q = e; q`, which is e as written: at the end of a sequence, in
 * the branches of a choice or an `if`, and inside an `exists`.
 */
function withoutResultMatch(body: Expression): Expression {
  const tuple = matchedTuple(body);
  if (tuple !== null) return tuple;
  switch (body.kind) {
    case "sequence": {
      const { first, second } = body;
      if (
        first.kind === "equal" &&
        first.left.kind === "variable" &&
        first.left.name.startsWith("'u") &&
        second.kind === "variable" &&
        second.name === first.left.name
      ) {
        return first.right;
      }
      const tail = withoutResultMatch(second);
      return tail === second ? body : { ...body, second: tail };
    }
    case "exists": {
      const inner = withoutResultMatch(body.body);
      // The result's name goes with its match, or where the match left it unused (fail).
      if (inner === body.body && !body.name.startsWith("'u")) return body;
      if (freeVariables(inner).has(body.name))
        return inner === body.body ? body : { ...body, body: inner };
      return inner;
    }
    case "choice": {
      const left = withoutResultMatch(body.left);
      const right = withoutResultMatch(body.right);
      return left === body.left && right === body.right ? body : { ...body, left, right };
    }
    case "if": {
      const thenBody = withoutResultMatch(body.thenBody);
      const elseBody = withoutResultMatch(body.elseBody);
      return thenBody === body.thenBody && elseBody === body.elseBody
        ? body
        : { ...body, thenBody, elseBody };
    }
    default:
      return body;
  }
}

/**
 * MFun's `p := (u ⇝ at)`: a new name, not a part, bound to the parameter's
 * value (a name or a tuple of names) and unused after, so it adds nothing.
 */
function isUnusedValue(match: Expression, parts: ReadonlySet<string>, rest: Expression): boolean {
  if (match.kind !== "equal" || match.left.kind !== "variable") return false;
  const name = match.left.name;
  const { right } = match;
  const isValue =
    right.kind === "variable" ||
    (right.kind === "tuple" && right.items.every((item) => item.kind === "variable"));
  return isValue && !parts.has(name) && !freeVariables(rest).has(name);
}

/** `u = (x1, x2)` on a part, or `x = any[p]` and `any[p]` for a part p. */
function isPlainMatch(match: Expression, parts: ReadonlySet<string>): boolean {
  if (match.kind === "equal" && match.left.kind === "variable" && match.right.kind === "tuple") {
    return (
      parts.has(match.left.name) && match.right.items.every((item) => item.kind === "variable")
    );
  }
  const check = match.kind === "equal" && match.left.kind === "variable" ? match.right : match;
  return (
    check.kind === "apply" &&
    check.typeCheck === true &&
    check.callee.kind === "builtin" &&
    check.callee.name === "any" &&
    check.argument.kind === "variable" &&
    parts.has(check.argument.name)
  );
}
