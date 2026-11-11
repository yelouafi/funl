import { patternText, splitCondition } from "./ast.ts";
import type { Expression } from "./ast.ts";
import type { Operation, Value } from "./runtime.ts";
import { dereference, formatValue } from "./store.ts";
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
    case "variable":
    case "current":
    case "builtin":
      return expression.name;
    case "tuple":
      return `(${expression.items.map(show).join(", ")}${expression.items.length === 1 ? "," : ""})`;
    case "lambda":
      return `(${patternText(expression.parameter)} => ${show(expression.body)})`;
    case "one":
    case "all":
      return `${expression.kind} { ${show(expression.body)} }`;
    case "check":
      // Short messages quote a checked call as the source writes it: `f(x)`.
      return expression.effect === "succeeds" && expression.body.kind === "apply"
        ? callText(expression.body, show, "(", ")")
        : `check<${expression.effect}> { ${show(expression.body)} }`;
    case "if":
      return `if (${show(expression.condition)}) then { ${show(expression.thenBody)} } else { ${show(expression.elseBody)} }`;
    case "for":
      return `for (${show(expression.condition)}) { ${show(expression.body)} }`;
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
    case "fail":
      return "fail";
  }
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
    argument.kind === "tuple" && argument.items.length !== 1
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

/** Tuples other than `(x,)` print their own parentheses, so a call needs none: `add(1, 2)`. */
export function isMultiTuple(value: Value): boolean {
  return value.kind === "tuple" && value.items.length !== 1;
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
        argument.kind === "tuple" && isMultiTuple(argument)
          ? argument.items.map(show).join(", ")
          : show(operation.argument);
      return `${show(callee)}[${inside}] → ${to(operation.destination)}`;
    }
    case "choose":
      return `Fork: ${operation.alternatives
        .map((alternative) => describeAlternative(store, alternative).label)
        .join(" | ")}`;
    case "verify":
      return `Verify (${patternText(operation.lambda.parameter)} => …)`;
    case "opaque":
      return `${operation.name}[${show(operation.argument)}] by its declaration → ${to(operation.destination)}`;
    case "assume":
      return `Assume the range ${expressionText(operation.check)} → ${to(operation.destination)}`;
    case "for-next":
      return `Next success of ${codeSnippet(splitCondition(operation.expression.condition).checks)} → ${to(operation.destination)}`;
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
    return { label: expressionText(first.expression), source: first.expression.source ?? null };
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
    argument.kind === "tuple" && isMultiTuple(argument)
      ? argument.items.map(show).join(", ")
      : show(operation.argument);
  return `${operation.name}[${inside}]`;
}
