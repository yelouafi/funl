// Which names have a value already where a program gets to, and not only later on.
import type { Atom, Expression } from "../../src/index.ts";

type Names = ReadonlySet<string>;

export const isKnown = (atom: Atom, known: Names): boolean => knownAfter(atom, known) !== null;

/**
 * The names with a value once this is done, or null if it may have to wait for one that comes later,
 * as `f(y)` in `y: int; r := f(y); y = 2`. So `x := e` gives x a value if all that e uses has one:
 * in a proved program no value has an unknown in it. What is null here may be known all the same.
 */
export function knownAfter(expression: Expression, known: Names): Names | null {
  const all = (...atoms: readonly Atom[]): Names | null =>
    atoms.every((atom) => isKnown(atom, known)) ? known : null;
  /** What is done inside says nothing of the names outside. */
  const inside = (body: Expression, before = known): Names | null =>
    knownAfter(body, before) === null ? null : known;
  switch (expression.kind) {
    case "integer":
    case "char":
    case "builtin":
    case "fail":
      return known;
    case "variable":
      return known.has(expression.name) ? known : null;
    case "tuple":
      return all(...expression.items);
    case "arithmetic":
    case "compare":
      return all(expression.left, expression.right);
    case "apply":
      return all(expression.callee, expression.argument);
    case "equal": {
      const { left, right } = expression;
      const after = knownAfter(right, known);
      if (after !== null) return left.kind === "variable" ? new Set([...after, left.name]) : after;
      // `xs = (h, r)` takes xs apart.
      if (right.kind !== "variable" && right.kind !== "tuple") return null;
      return isKnown(left, known) ? new Set([...known, ...namesIn(right)]) : null;
    }
    case "sequence": {
      const after = knownAfter(expression.first, known);
      return after === null ? null : knownAfter(expression.second, after);
    }
    case "exists":
      return inside(expression.body, without(known, expression.name));
    case "choice":
      return inside(expression.left) && inside(expression.right);
    case "check":
    case "all":
    case "one":
    case "ascription":
      return inside(expression.body);
    case "if": {
      const { condition, thenBody, elseBody } = expression;
      const after = knownAfterCondition(condition, known);
      return after && inside(thenBody, after) && inside(elseBody);
    }
    case "for": {
      const after = knownAfterCondition(expression.condition, known);
      return after && inside(expression.body, after);
    }
    default:
      return null;
  }
}
/** As `knownAfter`, with the names that a condition declares for the branch after it. */
export function knownAfterCondition(condition: Expression, known: Names): Names | null {
  if (condition.kind === "exists")
    return knownAfterCondition(condition.body, without(known, condition.name));
  if (condition.kind !== "sequence") return knownAfter(condition, known);
  const after = knownAfter(condition.first, known);
  return after === null ? null : knownAfterCondition(condition.second, after);
}
const without = (names: Names, name: string): Names =>
  new Set([...names].filter((each) => each !== name));
const namesIn = (atom: Atom): readonly string[] =>
  atom.kind === "variable" ? [atom.name] : atom.kind === "tuple" ? atom.items.flatMap(namesIn) : [];
