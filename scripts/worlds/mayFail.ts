import { subexpressions } from "../../src/ast.ts";
import type { Expression } from "../../src/index.ts";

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
      return true;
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
