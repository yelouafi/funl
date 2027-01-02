// Which values are surely tuples, so that `xs[i]` takes an item and calls no function.
import { bodySpine } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { givesBack, wholeTuple } from "./program.ts";
import type { Lambda } from "./program.ts";

type Names = ReadonlySet<string>;
/** The functions of a program, and its other steps with the last one. */
export function stepsOf(program: Expression) {
  const functions = new Map<string, Lambda>();
  /** What the other names are, as in `numbers := array[int]`. */
  const values = new Map<string, Expression>();
  const steps: Expression[] = [];
  let rest = program;
  for (;;) {
    if (rest.kind === "exists") rest = rest.body;
    else if (rest.kind === "var") {
      steps.push(rest.value);
      rest = rest.body;
    } else if (rest.kind === "sequence") {
      const { first } = rest;
      if (first.kind === "equal" && first.left.kind === "variable" && first.right.kind === "lambda")
        functions.set(first.left.name, first.right);
      else {
        steps.push(first);
        if (first.kind === "equal" && first.left.kind === "variable")
          values.set(first.left.name, first.right);
      }
      rest = rest.second;
    } else return { functions, values, steps: [...steps, rest] };
  }
}

/** What an expression gives at its end. */
function lastOf(body: Expression | undefined): Expression | undefined {
  let last = body;
  while (last?.kind === "exists" || last?.kind === "sequence")
    last = last.kind === "exists" ? last.body : last.second;
  return last;
}
/** How many calls are followed to say what a call gives. */
const mostCalls = 8;
/** How many levels of tuples are looked for: 2 for `board[i][j]`. */
const mostLevels = 3;
/** For each name how many levels of its value are surely tuples: 2 for a tuple of tuples. */
export type Levels = ReadonlyMap<string, number>;
/** How many levels are tuples in an item of this, and in something that may be one or the other. */
const ofItem = (levels: number): number => Math.max(0, levels - 1);
/** The levels of a tuple whose items have these. */
const around = (items: readonly number[]): number =>
  Math.min(mostLevels, 1 + Math.min(mostLevels, ...items));
/**
 * To ask that in a program with these functions. `locals` are the other names that are known to stand for
 * an expression, and may grow.
 */
export function tuplesIn(
  functions: ReadonlyMap<string, Lambda>,
  locals: ReadonlyMap<string, Expression>,
): { readonly levelsOf: (part: Expression, tuples: Levels) => number } {
  const isGivenBack = givesBack();
  /**
   * What a type says at once of each value that it accepts, whichever way is taken through it: that it
   * is a tuple, or for a level of 2 that each item is one.
   */
  const isTuple = (type: Atom, level: number, seen: readonly string[] = []): boolean => {
    if (type.kind === "builtin")
      return level === 1 && (type.name === "tuple" || type.name === "string");
    if (type.kind === "variable" && seen.includes(type.name)) return false;
    const lambda = type.kind === "variable" ? functions.get(type.name) : type;
    if (lambda?.kind !== "lambda" || lambda.parameter.kind !== "name") return false;
    if (!isGivenBack(lambda, functions)) return false;
    const inner = type.kind === "variable" ? [...seen, type.name] : seen;
    const names = new Set([lambda.parameter.name]);
    for (const match of bodySpine(lambda.body, lambda.declared?.domain ?? 0).matches) {
      if (match.kind !== "equal" || match.left.kind !== "variable") continue;
      const { right } = match;
      if (right.kind === "apply" && right.callee.kind === "builtin" && isOf(right.argument, names))
        names.add(match.left.name);
    }
    return tests(lambda.body, names, level, inner);
  };
  const isOf = (atom: Atom, names: Names): boolean =>
    atom.kind === "variable" && names.has(atom.name);
  const tests = (
    part: Expression,
    names: Names,
    level: number,
    seen: readonly string[],
  ): boolean => {
    const inside = (each: Expression): boolean => tests(each, names, level, seen);
    switch (part.kind) {
      case "apply":
        return isOf(part.argument, names) && isTuple(part.callee, level, seen);
      case "equal": {
        const isPattern = level === 1 && part.right.kind === "tuple" && isOf(part.left, names);
        return isPattern || inside(part.right);
      }
      case "for": {
        // `for (x: xs) { T[x] }` tests every item.
        const every = level > 1 ? wholeTuple(part.condition) : null;
        if (every === null || !isOf(every.tuple, names)) return false;
        return tests(part.body, new Set([every.name]), level - 1, seen);
      }
      case "sequence":
        return inside(part.first) || inside(part.second);
      case "exists":
        // Hidden, it is the name of something else.
        return !names.has(part.name) || part.body.kind === "exists" || part.body.kind === "sequence"
          ? inside(part.body)
          : false;
      case "check":
      case "ascription":
        return inside(part.body);
      case "if": {
        const isTested = inside(part.condition) || inside(part.thenBody);
        return isTested && inside(part.elseBody);
      }
      default:
        return false;
    }
  };
  /** The function that is called. It may come from a call as well: `array[int]` gives one. */
  const meaningOf = (callee: Expression, calls = mostCalls): Lambda | null => {
    if (calls === 0) return null;
    if (callee.kind === "lambda") return callee;
    if (callee.kind === "exists" || callee.kind === "check")
      return meaningOf(callee.body, calls - 1);
    if (callee.kind === "variable") {
      const value = functions.get(callee.name) ?? locals.get(callee.name);
      return value === undefined ? null : meaningOf(value, calls - 1);
    }
    if (callee.kind !== "apply") return null;
    const last = lastOf(meaningOf(callee.callee, calls - 1)?.body);
    return last?.kind === "lambda" ? last : null;
  };
  const levelsOfType = (type: Atom): number => {
    for (let level = 1; level <= mostLevels; level++) if (!isTuple(type, level)) return level - 1;
    return mostLevels;
  };
  /** How many levels are surely tuples in what this gives, if it gives anything. */
  const levelsOf = (part: Expression, tuples: Levels, calls = mostCalls): number => {
    const inside = (each: Expression): number => levelsOf(each, tuples, calls);
    switch (part.kind) {
      case "variable":
        return tuples.get(part.name) ?? 0;
      case "tuple":
        return around(part.items.map(inside));
      case "for":
        return around([inside(part.body)]);
      case "all":
        return around([inside(part.body)]);
      case "apply": {
        const { callee } = part;
        const claimed = part.typeCheck === true ? levelsOfType(callee) : 0;
        if (claimed > 0) return claimed;
        // `rows[i]`, where rows is a tuple of tuples.
        if (callee.kind === "variable" && tuples.has(callee.name)) return ofItem(inside(callee));
        const lambda = meaningOf(callee);
        if (lambda === null || calls === 0) return 0;
        // What a function declares of its result is tested at each call.
        const { range } = lambda;
        const given = range === undefined ? lambda.body : range.check;
        return levelsOf(given, new Map(), calls - 1);
      }
      case "equal":
        return inside(part.right);
      case "exists":
      case "check":
      case "ascription":
        return inside(part.body);
      case "sequence":
        return inside(part.second);
      case "if":
        return Math.min(inside(part.thenBody), inside(part.elseBody));
      default:
        return 0;
    }
  };
  return { levelsOf };
}
