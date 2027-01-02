/**
 * A table that is written out inside a function, as `bands := ((90, "A"), (80, "B"))`, becomes a constant of
 * the program. What is known of such a constant is known in each loop over it, and a local name would have to
 * be handed on with what it stands for.
 *
 * The names of the program have to be apart. In the Machine the name has its value from the definition on, so
 * nothing may mention it before: something that waits for it could hold back what comes between.
 */
import { freeVariables } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { withParts } from "./program.ts";

type Definition = Extract<Expression, { readonly kind: "equal" }>;

export function constantsOutside(program: Expression): Expression {
  const found: Definition[] = [];
  const visit = (part: Expression): Expression => {
    if (part.kind === "exists") {
      const taken = withoutDefinition(part.body, part.name);
      if (taken !== null) {
        found.push(taken.definition);
        return visit(taken.rest);
      }
    }
    if (part.kind === "lambda") return { ...part, body: visit(part.body) };
    return withParts(part, visit);
  };
  /** The steps of the program itself stay as they are, apart from the functions in them. */
  const outside = (part: Expression): Expression => {
    if (part.kind === "exists") return { ...part, body: outside(part.body) };
    if (part.kind === "sequence")
      return { ...part, first: outside(part.first), second: outside(part.second) };
    const isFunction = part.kind === "equal" && part.right.kind === "lambda";
    return isFunction ? { ...part, right: visit(part.right) } : part;
  };
  const made = outside(program);
  return found.reduceRight<Expression>(
    (rest, definition) => ({
      kind: "exists",
      name: definition.left.kind === "variable" ? definition.left.name : "",
      body: { kind: "sequence", first: definition, second: rest },
    }),
    made,
  );
}
/** The definition of this name as a tuple of constants, and the steps without it. Null if there is none. */
function withoutDefinition(
  steps: Expression,
  name: string,
): { readonly definition: Definition; readonly rest: Expression } | null {
  if (steps.kind === "exists") {
    const inner = withoutDefinition(steps.body, name);
    return inner === null ? null : { ...inner, rest: { ...steps, body: inner.rest } };
  }
  if (steps.kind !== "sequence") return null;
  const { first, second } = steps;
  const isIt = first.kind === "equal" && first.left.kind === "variable" && first.left.name === name;
  if (isIt) return isTable(first.right) ? { definition: first, rest: second } : null;
  if (freeVariables(first).has(name)) return null;
  const inner = withoutDefinition(second, name);
  return inner === null ? null : { ...inner, rest: { ...steps, second: inner.rest } };
}
const isTable = (value: Expression): boolean =>
  value.kind === "tuple" && value.items.length > 0 && value.items.every(isConstant);
const isConstant = (value: Atom): boolean =>
  value.kind === "integer" ||
  value.kind === "char" ||
  (value.kind === "tuple" && value.items.every(isConstant));
