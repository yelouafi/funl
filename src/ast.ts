/** The core is deliberately small: compound arguments are named before application. */
import type { SourceRange } from "./source.ts";

interface SourceNode {
  /** Present on parsed nodes; optional for manually constructed core programs. */
  readonly source?: SourceRange;
}

export type ArithmeticOperator = "+" | "-" | "*";
export type ComparisonOperator = "<" | "<=" | ">" | ">=";

export type Atom = SourceNode &
  (
    | { readonly kind: "integer"; readonly value: bigint }
    | { readonly kind: "variable"; readonly name: string }
    | { readonly kind: "tuple"; readonly items: readonly Atom[] }
    | { readonly kind: "lambda"; readonly parameter: string; readonly body: Expression }
  );

export type Expression = SourceNode &
  (
    | Atom
    | { readonly kind: "exists"; readonly name: string; readonly body: Expression }
    | { readonly kind: "equal"; readonly left: Atom; readonly right: Expression }
    | { readonly kind: "sequence"; readonly first: Expression; readonly second: Expression }
    | { readonly kind: "choice"; readonly left: Expression; readonly right: Expression }
    | { readonly kind: "fail" }
    | {
        readonly kind: "arithmetic";
        readonly operator: ArithmeticOperator;
        readonly left: Atom;
        readonly right: Atom;
      }
    | {
        readonly kind: "compare";
        readonly operator: ComparisonOperator;
        readonly left: Atom;
        readonly right: Atom;
      }
    | { readonly kind: "apply"; readonly callee: Atom; readonly argument: Atom }
  );

export function integer(value: number | bigint): Atom {
  if (typeof value === "number" && !Number.isSafeInteger(value)) {
    throw new Error("Integer literals must be safe integers or bigint values.");
  }
  return { kind: "integer", value: BigInt(value) };
}

export function variable(name: string): Atom {
  return { kind: "variable", name };
}

export function tuple(...items: Atom[]): Atom {
  return { kind: "tuple", items };
}

export function lambda(parameter: string, body: Expression): Atom {
  return { kind: "lambda", parameter, body };
}

export function exists(names: string | readonly string[], body: Expression): Expression {
  const bindings = typeof names === "string" ? [names] : names;
  return bindings.reduceRight<Expression>(
    (expression, name) => ({ kind: "exists", name, body: expression }),
    body,
  );
}

export function equal(left: Atom, right: Expression): Expression {
  return { kind: "equal", left, right };
}

export function sequence(first: Expression, ...rest: Expression[]): Expression {
  const expressions = [first, ...rest];
  return expressions.reduceRight((second, expression) => ({
    kind: "sequence",
    first: expression,
    second,
  }));
}

export function choice(left: Expression, right: Expression): Expression {
  return { kind: "choice", left, right };
}

export function letIn(name: string, value: Expression, body: Expression): Expression {
  return exists(name, sequence(equal(variable(name), value), body));
}

export function arithmetic(operator: ArithmeticOperator, left: Atom, right: Atom): Expression {
  return { kind: "arithmetic", operator, left, right };
}

export function compare(operator: ComparisonOperator, left: Atom, right: Atom): Expression {
  return { kind: "compare", operator, left, right };
}

export function apply(callee: Atom, argument: Atom): Expression {
  return { kind: "apply", callee, argument };
}

export const fail: Expression = { kind: "fail" };

export function unreachable(value: never): never {
  throw new Error(`Unexpected variant: ${String(value)}`);
}

/** Reject misspelled/unbound names before execution, including inside uncalled functions. */
export function validateScope(
  expression: Expression,
  bound: ReadonlySet<string> = new Set(),
): void {
  switch (expression.kind) {
    case "integer":
    case "fail":
      return;
    case "variable":
      if (!bound.has(expression.name)) {
        throw new Error(`Unbound variable: ${expression.name}`);
      }
      return;
    case "tuple":
      for (const item of expression.items) validateScope(item, bound);
      return;
    case "lambda":
      validateScope(expression.body, new Set([...bound, expression.parameter]));
      return;
    case "exists":
      validateScope(expression.body, new Set([...bound, expression.name]));
      return;
    case "sequence":
      validateScope(expression.first, bound);
      validateScope(expression.second, bound);
      return;
    case "equal":
    case "choice":
    case "arithmetic":
    case "compare":
      validateScope(expression.left, bound);
      validateScope(expression.right, bound);
      return;
    case "apply":
      validateScope(expression.callee, bound);
      validateScope(expression.argument, bound);
      return;
    default:
      return unreachable(expression);
  }
}
