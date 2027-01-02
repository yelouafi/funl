/**
 * `(q: int, r: int) = (n, c)` is written as `(q', r') = p; q = int[q']; r = int[r']; p = (n, c)`. So the
 * tests stand before the value, and wait for it. Here the value comes first, so that it is easy to see
 * from the order of the steps what has a value.
 *
 * In the Machine a test that waits is tried again after each step, before the steps that follow. What
 * is moved has one answer at most and sets nothing. So it can only matter if a test fails before the
 * value is done: then the rest of the value isn't looked at. It is here, and has to be proved to end.
 */
import { freeVariables, subexpressions } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import type { Meaning } from "./meaning.ts";
import { holdsChoices, isOrderless } from "./orderless.ts";
import { withParts } from "./program.ts";
import type { Lambda } from "./program.ts";

type Step = Extract<Expression, { readonly kind: "equal" }>;

export function valuesFirst(
  program: Expression,
  functions: ReadonlyMap<string, Lambda>,
): Expression {
  const scope = new Map<string, Meaning>();
  for (const [name, lambda] of functions) scope.set(name, { kind: "closure", lambda, scope });
  const isType = (callee: Atom): boolean => {
    if (callee.kind === "builtin") return true;
    const lambda = callee.kind === "variable" ? functions.get(callee.name) : undefined;
    return lambda !== undefined && isOrderless(lambda, scope);
  };
  /** Whether one of its tests may be an `if` that waits. Nothing may choose before such a one has run. */
  const isHolding = (part: Expression): boolean => {
    const { callee } = part.kind === "apply" ? part : { callee: null };
    const lambda = callee?.kind === "variable" ? functions.get(callee.name) : undefined;
    if (lambda !== undefined) return holdsChoices(lambda, scope);
    return subexpressions(part).some(isHolding);
  };
  /** Whether this surely doesn't choose: it is there already, or a search of its own. */
  const isChoiceless = ({ kind }: Expression): boolean =>
    ["variable", "tuple", "integer", "char", "check", "all"].includes(kind);
  /** Whether this only takes a value apart and tests it. */
  const isPattern = (part: Expression): boolean => {
    switch (part.kind) {
      case "variable":
      case "tuple":
        return true;
      case "apply":
        return isType(part.callee);
      case "equal":
        return isPattern(part.right);
      case "exists":
        return isPattern(part.body);
      case "sequence":
        return isPattern(part.first) && isPattern(part.second);
      default:
        return false;
    }
  };
  /** The name of the value that a pattern takes apart, or null if this is no pattern. */
  const takenApart = (step: Step): string | null => {
    let first = step.right;
    const own = new Set<string>();
    for (; first.kind === "exists"; first = first.body) own.add(first.name);
    if (first.kind !== "sequence" || !isPattern(step.right)) return null;
    const { first: taken } = first;
    if (taken.kind !== "equal" || taken.left.kind !== "variable" || own.has(taken.left.name))
      return null;
    const isNew = (item: Atom): boolean => item.kind === "variable" && own.has(item.name);
    return taken.right.kind === "tuple" && taken.right.items.every(isNew) ? taken.left.name : null;
  };
  const isStep = (part: Expression): part is Step =>
    part.kind === "equal" && part.left.kind === "variable";
  /** `q = p`, which only says that the value has another name too. */
  const isAlias = ({ right }: Step, names: ReadonlySet<string>): boolean =>
    right.kind === "variable" && names.has(right.name);
  /**
   * These steps with the pattern after the first one that says what the value is. `names` are those of
   * the value, and `waiting` the steps that say so.
   */
  const after = (
    steps: Expression,
    pattern: Step,
    names: ReadonlySet<string>,
    waiting: readonly Step[] = [],
  ): Expression | null => {
    if (steps.kind === "exists") {
      const body = after(steps.body, pattern, names, waiting);
      return body === null ? null : { ...steps, body };
    }
    if (steps.kind !== "sequence") return null;
    const { first, second } = steps;
    if (first.kind === "exists") {
      const block = after(first, pattern, names, waiting);
      return block === null ? null : { ...steps, first: block };
    }
    if (first.kind === "sequence") {
      const inner: Expression = { kind: "sequence", first: first.second, second };
      return after(
        { kind: "sequence", first: first.first, second: inner },
        pattern,
        names,
        waiting,
      );
    }
    if (!isStep(first)) return null;
    if (isAlias(first, names)) return after(second, pattern, names, [...waiting, first]);
    if (![...freeVariables(first)].some((name) => names.has(name))) return null;
    if (!isChoiceless(first.right) && isHolding(pattern.right)) return null;
    const built = { ...first, right: [...names].reduce(builtLast, first.right) };
    const moved = [...waiting, pattern].reduceRight<Expression>(
      (rest, step) => ({ kind: "sequence", first: step, second: rest }),
      second,
    );
    return { ...steps, first: built, second: moved };
  };
  const visit = (part: Expression): Expression => {
    if (part.kind === "lambda") return { ...part, body: visit(part.body) };
    if (part.kind !== "sequence" || !isStep(part.first)) return withParts(part, visit);
    const { first, second } = part;
    const value = takenApart(first);
    const pattern = first.left.kind === "variable" ? first.left.name : null;
    const names = new Set([value, pattern].flatMap((name) => name ?? []));
    const moved = value === null ? null : after(second, first, names);
    return moved === null ? withParts(part, visit) : visit(moved);
  };
  return visit(program);
}
/** `p = (a, b); a = n; b = c; (a, b)` with the first step after the values of a and b. */
function builtLast(block: Expression, value: string): Expression {
  if (block.kind === "exists") return { ...block, body: builtLast(block.body, value) };
  if (block.kind !== "sequence") return block;
  const { first, second } = block;
  const isBuilt =
    first.kind === "equal" && first.left.kind === "variable" && first.left.name === value;
  return isBuilt && first.right.kind === "tuple" ? beforeLast(second, first) : block;
}
const beforeLast = (block: Expression, step: Expression): Expression =>
  block.kind === "sequence"
    ? { ...block, second: beforeLast(block.second, step) }
    : { kind: "sequence", first: step, second: block };
