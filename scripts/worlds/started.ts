/**
 * Which functions may be started before their argument has a value, as h in `j: int; h[j]; j = 3`.
 *
 * There `xs[k]` inside of h may have several answers, though k is a parameter. With a value for each
 * parameter it has one. That has to hold from the outermost call inwards, so this looks at all calls.
 */
import { bodySpine, freeVariables, patternNames } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { givesValue, isClosed, knownAfterCondition } from "./known.ts";
import { givesBack } from "./program.ts";
import type { Lambda } from "./program.ts";

type Names = ReadonlySet<string>;
const without = (names: Names, hidden: readonly string[]): Names =>
  new Set([...names].filter((name) => !hidden.includes(name)));

/** What is known at some place: the names with a value, and those of which that is surely a tuple. */
interface Here {
  readonly known: Names;
  readonly tuples: Names;
}
const withValues = (here: Here, names: readonly string[]): Here => ({
  ...here,
  known: new Set([...here.known, ...names]),
});
const namesIn = (atom: Atom): readonly string[] =>
  atom.kind === "variable" ? [atom.name] : atom.kind === "tuple" ? atom.items.flatMap(namesIn) : [];
const hiding = ({ known, tuples }: Here, hidden: readonly string[]): Here => ({
  known: without(known, hidden),
  tuples: without(tuples, hidden),
});

export interface Started {
  /** The program's functions of which that is so, as far as is known. */
  readonly functions: Names;
  /** Whether it may be so for a function that a local name means. */
  readonly isLocal: boolean;
}
/** The functions of a program, and its other steps with the last one. */
function stepsOf(program: Expression) {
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
export function startedWithoutValue(program: Expression): Started {
  const { functions, values, steps } = stepsOf(program);
  const isGivenBack = givesBack();
  const started = new Set<string>();
  /** What is known of names inside of functions. No two names are alike. */
  const locals = new Map<string, Expression>(values);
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
  /** What a type says at once of each value that it accepts, whichever way is taken through it. */
  const isTuple = (type: Atom, seen: readonly string[] = []): boolean => {
    if (type.kind === "builtin") return type.name === "tuple" || type.name === "string";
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
    return tests(lambda.body, names, inner);
  };
  const isOf = (atom: Atom, names: Names): boolean =>
    atom.kind === "variable" && names.has(atom.name);
  const tests = (part: Expression, names: Names, seen: readonly string[]): boolean => {
    switch (part.kind) {
      case "apply":
        return isOf(part.argument, names) && isTuple(part.callee, seen);
      case "equal":
        return (
          (isOf(part.left, names) && part.right.kind === "tuple") || tests(part.right, names, seen)
        );
      case "sequence":
        return tests(part.first, names, seen) || tests(part.second, names, seen);
      case "exists":
        // Hidden, it is the name of something else.
        return !names.has(part.name) || part.body.kind === "exists" || part.body.kind === "sequence"
          ? tests(part.body, names, seen)
          : false;
      case "check":
      case "ascription":
        return tests(part.body, names, seen);
      case "if": {
        const isTested = tests(part.condition, names, seen) || tests(part.thenBody, names, seen);
        return isTested && tests(part.elseBody, names, seen);
      }
      default:
        return false;
    }
  };
  /** Whether `xs[i]` takes an item of a tuple here, so that i has a value after it, and what it gives. */
  const takesItem = (callee: Atom, here: Here): boolean => {
    if (callee.kind === "tuple") return isValue(callee, here);
    if (callee.kind !== "variable" || functions.has(callee.name)) return false;
    return here.tuples.has(callee.name) && here.known.has(callee.name);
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
  /** Whether this surely gives a tuple, if it gives anything. */
  const givesTuple = (part: Expression, calls = mostCalls): boolean => {
    switch (part.kind) {
      case "tuple":
      case "for":
      case "all":
        return true;
      case "apply": {
        const { callee } = part;
        if (part.typeCheck === true && isTuple(callee)) return true;
        const lambda = meaningOf(callee);
        if (lambda === null || calls === 0) return false;
        // What a function declares of its result is tested at each call.
        const { range } = lambda;
        return givesTuple(range === undefined ? lambda.body : range.check, calls - 1);
      }
      case "equal":
        return givesTuple(part.right, calls);
      case "exists":
      case "check":
      case "ascription":
        return givesTuple(part.body, calls);
      case "sequence":
        return givesTuple(part.second, calls);
      case "if":
        return givesTuple(part.thenBody, calls) && givesTuple(part.elseBody, calls);
      default:
        return false;
    }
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
        return left.kind === "variable" && givesTuple(right)
          ? { ...given, tuples: new Set([...given.tuples, left.name]) }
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
        const before = (names: Names): readonly string[] =>
          names.has(part.name) ? [part.name] : [];
        return {
          known: new Set([...known, ...before(here.known)]),
          tuples: new Set([...tuples, ...before(here.tuples)]),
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
  const defined: Here = { known: new Set(functions.keys()), tuples: new Set() };
  const size = (): number => started.size + Number(isLocal);
  // What is found makes more calls doubtful, so this goes on until nothing is new.
  for (let before = -1; before < size();) {
    before = size();
    const valued = steps.reduce((here, step) => visit(step, here) ?? here, defined);
    for (const [name, lambda] of functions) inFunction(lambda, valued, started.has(name));
  }
  return { functions: started, isLocal };
}
