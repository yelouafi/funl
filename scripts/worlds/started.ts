/**
 * Which functions may be started before their argument has a value, as h in `j: int; h[j]; j = 3`.
 *
 * There `xs[k]` inside of h may have several answers, though k is a parameter. With a value for each
 * parameter it has one. That has to hold from the outermost call inwards, so this looks at all calls.
 */
import { freeVariables, patternNames } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { givesValue, isClosed, knownAfterCondition } from "./known.ts";
import type { Lambda } from "./program.ts";
import { stepsOf, tuplesIn } from "./tuples.ts";
import type { Levels } from "./tuples.ts";

type Names = ReadonlySet<string>;
const without = (names: Names, hidden: readonly string[]): Names =>
  new Set([...names].filter((name) => !hidden.includes(name)));

/** What is known at some place: the names with a value, and how far that is surely a tuple. */
interface Here {
  readonly known: Names;
  readonly tuples: Levels;
}
const withValues = (here: Here, names: readonly string[]): Here => ({
  ...here,
  known: new Set([...here.known, ...names]),
});
const namesIn = (atom: Atom): readonly string[] =>
  atom.kind === "variable" ? [atom.name] : atom.kind === "tuple" ? atom.items.flatMap(namesIn) : [];
const hiding = ({ known, tuples }: Here, hidden: readonly string[]): Here => ({
  known: without(known, hidden),
  tuples: new Map([...tuples].filter(([name]) => !hidden.includes(name))),
});

export interface Started {
  /** The program's functions of which that is so, as far as is known. */
  readonly functions: Names;
  /** Whether it may be so for a function that a local name means. */
  readonly isLocal: boolean;
}
export function startedWithoutValue(program: Expression): Started {
  const { functions, values, steps } = stepsOf(program);
  const started = new Set<string>();
  /** What is known of names inside of functions. No two names are alike. */
  const locals = new Map<string, Expression>(values);
  const { levelsOf } = tuplesIn(functions, locals);
  let isLocal = false;
  const start = (name: string): void => {
    if (functions.has(name)) started.add(name);
  };
  /** A value. If it is a function, then any local name may mean it. */
  const inAtom = (atom: Atom, here: Here): void => {
    if (atom.kind === "tuple") for (const item of atom.items) inAtom(item, here);
    if (atom.kind === "lambda") inFunction(atom, here, isLocal);
    if (atom.kind === "variable" && isLocal) start(atom.name);
  };
  const inFunction = (lambda: Lambda, here: Here, isStarted: boolean): void => {
    const own = patternNames(lambda.parameter);
    const inside = hiding(here, own);
    const known = isStarted ? inside.known : new Set([...inside.known, ...own]);
    visit(lambda.body, { ...inside, known });
  };
  /** Whether `xs[i]` takes an item of a tuple here, so that i has a value after it, and what it gives. */
  const takesItem = (callee: Atom, here: Here): boolean => {
    if (callee.kind === "tuple") return isValue(callee, here);
    if (callee.kind !== "variable" || functions.has(callee.name)) return false;
    return here.tuples.has(callee.name) && here.known.has(callee.name);
  };
  const isValue = (atom: Atom, here: Here): boolean => {
    const { known } = here;
    if (atom.kind === "variable") return known.has(atom.name);
    if (atom.kind === "tuple") return atom.items.every((item) => isValue(item, here));
    return atom.kind !== "lambda" || [...freeVariables(atom)].every((name) => known.has(name));
  };
  /**
   * Look at all calls in this, and say what has a value after it. That is null if this may wait for a
   * value that comes later. What is done inside of a part says nothing of the names outside.
   */
  const visit = (part: Expression, here: Here): Here | null => {
    const inside = (...parts: readonly Expression[]): Here | null =>
      parts.map((each) => visit(each, here)).includes(null) ? null : here;
    switch (part.kind) {
      case "integer":
      case "char":
      case "builtin":
      case "fail":
      case "current":
        return here;
      case "variable":
      case "tuple":
      case "lambda":
        inAtom(part, here);
        return isValue(part, here) ? here : null;
      case "arithmetic":
      case "compare":
        return isValue(part.left, here) && isValue(part.right, here) ? here : null;
      case "apply": {
        const { callee, argument } = part;
        inAtom(argument, here);
        const isSure = isValue(argument, here);
        if (callee.kind === "lambda") inFunction(callee, here, !isSure);
        if (isSure) return isValue(callee, here) ? here : null;
        if (takesItem(callee, here)) return withValues(here, namesIn(argument));
        if (callee.kind === "variable" && functions.has(callee.name)) start(callee.name);
        else if (callee.kind !== "builtin" && callee.kind !== "lambda") isLocal = true;
        return null;
      }
      case "ofType":
        inAtom(part.value, here);
        inAtom(part.type, here);
        return null;
      case "equal": {
        const { left, right } = part;
        if (left.kind === "variable") locals.set(left.name, right);
        inAtom(left, here);
        const after = visit(right, here);
        // `xs = (h, r)` takes xs apart.
        const isAtom = right.kind === "variable" || right.kind === "tuple";
        if (after === null)
          return isAtom && isValue(left, here) ? withValues(here, namesIn(right)) : null;
        const given = withValues(after, namesIn(left));
        const levels = levelsOf(right, here.tuples);
        return left.kind === "variable" && levels > 0
          ? { ...given, tuples: new Map(given.tuples).set(left.name, levels) }
          : given;
      }
      case "sequence": {
        const after = visit(part.first, here);
        const last = visit(part.second, after ?? here);
        return after && last;
      }
      case "exists": {
        // Nothing is closed off: what gets a value in the block has it after the block. Only the name
        // itself means again what it meant before.
        const after = visit(part.body, hiding(here, [part.name]));
        if (after === null) return null;
        const { known, tuples } = hiding(after, [part.name]);
        const levels = here.tuples.get(part.name);
        return {
          known: new Set([...known, ...(here.known.has(part.name) ? [part.name] : [])]),
          tuples: levels === undefined ? tuples : new Map(tuples).set(part.name, levels),
        };
      }
      case "choice":
        return inside(part.left, part.right);
      case "if": {
        const then = visit(part.thenBody, afterCondition(part.condition, here));
        const other = visit(part.elseBody, here);
        return isClosed(part.condition, here.known) ? then && other && here : null;
      }
      case "for":
        visit(part.body, afterCondition(part.condition, here));
        return isClosed(part, here.known) ? here : null;
      case "all":
        visit(part.body, here);
        return isClosed(part, here.known) ? here : null;
      case "one":
        visit(part.body, here);
        return givesValue(part.body, here.known, (callee) => takesItem(callee, here)) ? here : null;
      case "ascription":
      case "check":
        // The type of an ascription is asked in its body.
        return inside(part.body);
      case "var":
        return inside(part.value, part.body);
      case "set":
        return inside(part.value);
    }
  };
  /** What is known in the branch or the round after a condition. It sees the names that are declared there. */
  const afterCondition = (condition: Expression, here: Here): Here => {
    const after = visitCondition(condition, here);
    const isTuple = (callee: Atom): boolean => takesItem(callee, after);
    const known = knownAfterCondition(condition, here.known, isTuple);
    return { ...after, known: new Set([...after.known, ...known]) };
  };
  /** All calls in a condition, one step after the other. */
  const visitCondition = (condition: Expression, here: Here): Here => {
    if (condition.kind === "exists")
      return visitCondition(condition.body, hiding(here, [condition.name]));
    const first = visit(condition.kind === "sequence" ? condition.first : condition, here) ?? here;
    return condition.kind === "sequence" ? visitCondition(condition.second, first) : first;
  };
  const defined: Here = { known: new Set(functions.keys()), tuples: new Map() };
  const size = (): number => started.size + Number(isLocal);
  // What is found makes more calls doubtful, so this goes on until nothing is new.
  for (let before = -1; before < size();) {
    before = size();
    const valued = steps.reduce((here, step) => visit(step, here) ?? here, defined);
    for (const [name, lambda] of functions) inFunction(lambda, valued, started.has(name));
  }
  return { functions: started, isLocal };
}
