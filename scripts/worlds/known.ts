// Which names have a value already where a program gets to, and not only later on.
import { freeVariables } from "../../src/ast.ts";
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
    case "exists": {
      // What gets a value in the block has it after the block, but for the block's own name.
      const { name, body } = expression;
      const after = knownAfter(body, without(known, name));
      if (after === null) return null;
      return known.has(name) ? new Set([...after, name]) : without(after, name);
    }
    case "choice":
      return inside(expression.left) && inside(expression.right);
    case "one":
      return givesValue(expression.body, known) ? known : null;
    case "check":
    case "ascription":
      return inside(expression.body);
    case "all":
    case "for":
      return isClosed(expression, known) ? known : null;
    case "if": {
      const { condition, thenBody, elseBody } = expression;
      if (!isClosed(condition, known)) return null;
      return inside(thenBody, knownAfterCondition(condition, known)) && inside(elseBody);
    }
    default:
      return null;
  }
}
/**
 * Whether a part that gives nothing away before it is done, as a condition or a loop, can be done by now.
 * What is declared in it gets no value from outside, so it can only wait for the other names that it uses.
 * A function that it calls may wait for one of its own, as `n` in `u: int; f(n) := n + u`. A program with
 * such a function isn't covered, so that is left to the prover.
 */
export const isClosed = (part: Expression, known: Names): boolean =>
  [...freeVariables(part)].every((name) => known.has(name));
/**
 * The names with a value in the branch or the round after a condition, also those that it declares.
 * It has an answer then, so all that it waited for has a value: i after `i: int; xs[i] = 3`. Whether
 * `xs` is a tuple has to be certain, as a function may not ask for its argument.
 */
export function knownAfterCondition(
  condition: Expression,
  known: Names,
  isTuple: (callee: Atom) => boolean = () => false,
): Names {
  if (condition.kind === "exists")
    return knownAfterCondition(condition.body, without(known, condition.name), isTuple);
  const [first, second] =
    condition.kind === "sequence" ? [condition.first, condition.second] : [condition, null];
  const asked = askedIn(first, isTuple);
  const after = new Set([...(knownAfter(first, known) ?? known), ...asked]);
  if (second === null) return after;
  return knownAfterCondition(second, after, isTuple);
}
/** Whether what `one` or a claim gives has a value, if it can only wait for what is known by now. */
export function givesValue(
  body: Expression,
  known: Names,
  isTuple?: (callee: Atom) => boolean,
): boolean {
  if (!isClosed(body, known)) return false;
  let last = body;
  while (last.kind === "exists" || last.kind === "sequence")
    last = last.kind === "exists" ? last.body : last.second;
  return knownAfter(last, knownAfterCondition(body, known, isTuple)) !== null;
}
/** The types of the language that wait for a value. */
const tests: readonly string[] = ["int", "char", "string", "tuple"];
/** The names that a step needs the values of to be done, and the one that it gives a value then. */
function askedIn(step: Expression, isTuple: (callee: Atom) => boolean): readonly string[] {
  switch (step.kind) {
    case "arithmetic":
    case "compare":
      return [...namesIn(step.left), ...namesIn(step.right)];
    case "apply": {
      const { callee, argument } = step;
      const isAsked = callee.kind === "builtin" ? tests.includes(callee.name) : isTuple(callee);
      return isAsked ? namesIn(argument) : [];
    }
    case "equal": {
      const asked = askedIn(step.right, isTuple);
      return isGiven(step.right, asked) ? [...namesIn(step.left), ...asked] : asked;
    }
    // `$1 = { i = int[i']; xs[i] }`: all steps of a block are done as well.
    case "exists":
      return askedIn(step.body, isTuple).filter((name) => name !== step.name);
    case "sequence":
      return [...askedIn(step.first, isTuple), ...askedIn(step.second, isTuple)];
    default:
      return [];
  }
}
/** Whether what a step gives has a value, if these names have. */
function isGiven(step: Expression, asked: readonly string[]): boolean {
  switch (step.kind) {
    case "variable":
    case "tuple":
      return isKnown(step, new Set(asked));
    case "exists":
      return isGiven(step.body, asked);
    case "sequence":
      return isGiven(step.second, asked);
    default:
      return asked.length > 0;
  }
}
const without = (names: Names, name: string): Names =>
  new Set([...names].filter((each) => each !== name));
const namesIn = (atom: Atom): readonly string[] =>
  atom.kind === "variable" ? [atom.name] : atom.kind === "tuple" ? atom.items.flatMap(namesIn) : [];
