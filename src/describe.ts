import type { Expression } from "./ast.ts";
import type { Operation, Value } from "./runtime.ts";
import { dereference, formatValue } from "./store.ts";
import type { Store } from "./store.ts";
import type { SourceRange } from "./source.ts";

/** Small source-like previews, rather than AST kind names or entire nested bodies. */
function expressionText(expression: Expression, depth = 0): string {
  if (depth > 6) return "…";
  const show = (child: Expression): string => expressionText(child, depth + 1);
  switch (expression.kind) {
    case "integer":
      return String(expression.value);
    case "variable":
      return expression.name;
    case "tuple":
      return `(${expression.items.map(show).join(", ")}${expression.items.length === 1 ? "," : ""})`;
    case "lambda":
      return `(${expression.parameter} => ${show(expression.body)})`;
    case "all":
      return `all { ${show(expression.body)} }`;
    case "exists":
      return `exists ${expression.name} { … }`;
    case "sequence":
      return `${show(expression.first)}; …`;
    case "equal":
      return `${show(expression.left)} = ${show(expression.right)}`;
    case "choice":
      return `(${show(expression.left)} | ${show(expression.right)})`;
    case "arithmetic":
    case "compare":
      return `${show(expression.left)} ${expression.operator} ${show(expression.right)}`;
    case "apply":
      return expression.callee.kind === "tuple"
        ? `${show(expression.callee)}[${show(expression.argument)}]`
        : `${show(expression.callee)}(${show(expression.argument)})`;
    case "fail":
      return "fail";
  }
}

function describeEvaluation(
  store: Store,
  operation: Extract<Operation, { kind: "evaluate" }>,
): string {
  const expression = operation.expression;
  const preview = expressionText(expression);
  switch (expression.kind) {
    case "all":
      return "Collect all search results";
    case "exists":
      return `Introduce variable ${expression.name}`;
    case "sequence":
      return `Continue with ${preview}`;
    case "equal":
    case "compare":
      return `Check ${preview}`;
    case "choice":
      return `Explore alternatives ${preview}`;
    case "arithmetic":
      return `Compute ${preview}`;
    case "apply":
      return expression.callee.kind === "tuple" ? `Look up ${preview}` : `Call ${preview}`;
    case "fail":
      return "Fail this branch";
    case "integer":
    case "variable":
    case "tuple":
    case "lambda": {
      const destination = operation.destination;
      if (destination.kind === "variable") {
        const name = store.cells.get(destination.id)?.name;
        if (name === "$result") return `Produce result ${preview}`;
        // Discarding the value still runs the expression, including its constraints.
        if (name?.startsWith("$")) return `Evaluate ${preview}`;
        if (name !== undefined) return `Match ${name} with ${preview}`;
      }
      return `Match ${formatValue(store, destination, { showInternalNames: false })} with ${preview}`;
    }
  }
}

export function describeOperation(store: Store, operation: Operation): string {
  const show = (value: Value): string => formatValue(store, value, { showInternalNames: false });
  switch (operation.kind) {
    case "evaluate":
      return describeEvaluation(store, operation);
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
      return `${show(operation.left)} ${operation.operator} ${show(operation.right)} → ${show(operation.destination)}`;
    case "apply":
      return `${show(operation.callee)}(${show(operation.argument)}) → ${show(operation.destination)}`;
    case "choose":
      return `Explore ${operation.alternatives.length} alternatives in order`;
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
