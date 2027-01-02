/**
 * A program without `var`, for as far as its vars stay inside one function.
 *
 * `set x = e` gives a new name its value, and what reads x after that means this name. An `if` also
 * gives what each var is after it, `(r, x1) = if (…) then { (…, x2) } else { (…, x0) }`. A loop that
 * sets a var becomes a function that goes through the items, and hands each var on to the next round:
 *
 *   for (x: xs) { set total = total + x }
 *   sum'loop(xs: ints, i: int, total: int) :=
 *     if (x := xs[i]) then { sum'loop(xs, i + 1, total + x) } else { total }
 *
 * The result is checked as any other program, and in the tests the original runs on the Machine beside
 * it. What can't be written in this way stays as it is, and so isn't covered: a var that a function
 * inside mentions, a loop's condition that depends on what the loop sets, and sets where there may be
 * several answers, as the alternatives of a choice take turns with a var.
 */
import {
  bodySpine,
  exists,
  freeVariables,
  mentionsReferences,
  patternNames,
  sequence,
  subexpressions,
} from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { isKnown, knownAfter, knownAfterCondition } from "./known.ts";
import { mayFail } from "./mayFail.ts";
import { asList, isClear, itemOf, listOfAll, ofAtom, Shaper, typeOf } from "./shapes.ts";
import type { Shape, Shapes, VarTypes } from "./shapes.ts";
import { startedWithoutValue } from "./started.ts";
import { stepsOf, tuplesIn } from "./tuples.ts";
import type { Levels } from "./tuples.ts";
import { namesApart } from "./apart.ts";
import { constantsOutside } from "./constants.ts";
import { valuesFirst } from "./patterns.ts";
import { namesOf, typeFrom, wholeTuple } from "./program.ts";
import type { Lambda } from "./program.ts";

/** Why a var stays as it is. */
class Stays extends Error {}

/**
 * Where an expression stands. Of the alternatives for a `first` answer those that fail leave no trace,
 * so a choice is fine there. With `many` answers nothing may be set.
 */
type Where = "single" | "first" | "many";
interface Here {
  /** What each var is: the name that has its value. */
  readonly vars: ReadonlyMap<string, Atom>;
  /** The names with a value by now. */
  readonly known: ReadonlySet<string>;
  /** How far the value of a name is a tuple, if it has one. No two names are alike. */
  readonly tuples: Levels;
  readonly where: Where;
}
/** An expression without its vars, and how things are after it. */
interface Done {
  readonly made: Expression;
  readonly here: Here;
}
type Loop = Extract<Expression, { readonly kind: "for" }>;
type Var = Extract<Expression, { readonly kind: "var" }>;

const variable = (name: string): Atom => ({ kind: "variable", name });
const anything: Atom = { kind: "builtin", name: "any" };
const tuple = (items: readonly Atom[]): Atom => ({ kind: "tuple", items });
const none = tuple([]);
const integer = (value: bigint): Atom => ({ kind: "integer", value });
const equation = (left: Atom, right: Expression): Expression => ({ kind: "equal", left, right });
const sum = (left: Atom, right: Atom): Expression => ({
  kind: "arithmetic",
  operator: "+",
  left,
  right,
});
/** One value as it is, and several as a tuple. */
const packed = (atoms: readonly Atom[]): Atom => {
  const [only] = atoms;
  return atoms.length === 1 && only !== undefined ? only : tuple(atoms);
};
const namesInAtom = (atom: Atom): readonly string[] =>
  atom.kind === "variable" ? [atom.name] : [];
const accepts = (type: Atom, name: string): Expression => ({
  kind: "apply",
  callee: type,
  argument: variable(name),
  typeCheck: true,
});
/** `(p: t, q: u)<effect>: range => body`, as the parser writes it. */
function functionOf(
  parameters: readonly { readonly name: string; readonly type: Atom }[],
  body: Expression,
  effect: "succeeds" | "decides",
  range: Atom | null,
): Lambda {
  const given = parameters.map(({ name }) => `${name}'`);
  const matches = parameters.map(({ name, type }) =>
    equation(variable(name), accepts(type, `${name}'`)),
  );
  const names = parameters.map(({ name }) => name);
  const domain = parameters.length + 2;
  return {
    kind: "lambda",
    parameter: { kind: "name", name: "'whole" },
    body: exists(
      [...names, ...given, "'again", "'result"],
      sequence(
        equation(variable("'whole"), tuple(given.map(variable))),
        ...matches,
        equation(variable("'again"), tuple(names.map(variable))),
        range === null ? body : within(range, body, effect),
      ),
    ),
    declared: { effect, domain },
    ...(range === null
      ? {}
      : { range: { input: "'range", check: accepts(range, "'range"), domain } }),
  };
}

function within(type: Atom, body: Expression, effect: "succeeds" | "decides"): Expression {
  const result = variable("'result");
  const tested: Expression = {
    kind: "check",
    effect: "succeeds",
    body: accepts(type, "'result"),
  };
  return { kind: "ascription", type, effect, body: sequence(equation(result, body), tested) };
}

/** The function that a loop is in, by the name of the function that was made for the loop. */
export const loopOf = (name: string): string | null => /^(.*)'loop'\d+$/.exec(name)?.[1] ?? null;

/** The vars that are set in here. */
function setIn(expression: Expression, vars: ReadonlyMap<string, unknown>): readonly string[] {
  const own = expression.kind === "set" ? [expression.name] : [];
  const all = [...own, ...subexpressions(expression).flatMap((part) => setIn(part, vars))];
  return [...new Set(all)].filter((name) => vars.has(name));
}
const reads = (expression: Expression, names: readonly string[]): boolean =>
  (expression.kind === "current" && names.includes(expression.name)) ||
  subexpressions(expression).some((part) => reads(part, names));
/** The definition of a function. */
const isFunction = (step: Expression): boolean =>
  step.kind === "equal" && step.left.kind === "variable" && step.right.kind === "lambda";
const afterStep = (step: Expression, known: ReadonlySet<string>): ReadonlySet<string> =>
  knownAfter(step, known) ?? known;
const valueOf = (name: string, { vars }: Pick<Here, "vars">): Atom => {
  const value = vars.get(name);
  if (value === undefined) throw new Stays("a var of another function");
  return value;
};
/** The functions of a program, also those that come after a var. */
export function definitionsIn(program: Expression): ReadonlyMap<string, Lambda> {
  const functions = new Map<string, Lambda>();
  let rest = program;
  for (;;) {
    if (rest.kind === "exists" || rest.kind === "var") rest = rest.body;
    else if (rest.kind === "sequence") {
      const { first } = rest;
      if (first.kind === "equal" && first.left.kind === "variable" && first.right.kind === "lambda")
        functions.set(first.left.name, first.right);
      rest = rest.second;
    } else return functions;
  }
}

/** The names of the program for values that are written out, such as a table. Every function knows them. */
function constantsIn(program: Expression): ReadonlyMap<string, Atom> {
  const constants = new Map<string, Atom>();
  const constant = (value: Expression): Atom | null => {
    switch (value.kind) {
      case "integer":
      case "char":
        return value;
      case "variable":
        return constants.has(value.name) ? value : null;
      case "tuple":
        return value.items.every((item) => constant(item) !== null) ? value : null;
      default:
        return null;
    }
  };
  for (let rest = program; ;) {
    if (rest.kind === "exists") rest = rest.body;
    else if (rest.kind === "sequence") {
      const { first } = rest;
      const value = first.kind === "equal" ? constant(first.right) : null;
      if (first.kind === "equal" && first.left.kind === "variable" && value !== null)
        constants.set(first.left.name, value);
      rest = rest.second;
    } else return constants;
  }
}

/** Names and functions for what is made. */
class Maker {
  private made = 0;
  private loops: Expression[] = [];
  /** The functions for loops, to be declared for the whole program. */
  readonly names: string[] = [];
  readonly functions: ReadonlyMap<string, Lambda>;
  readonly shaper: Shaper;
  readonly constants: ReadonlyMap<string, Atom>;
  private readonly keeps: Keeps;
  private readonly levelsOf: (part: Expression, tuples: Levels) => number;
  constructor(
    program: Expression,
    functions: ReadonlyMap<string, Lambda>,
    keeps: Keeps,
    varTypes: VarTypes,
  ) {
    this.functions = functions;
    this.keeps = keeps;
    this.constants = constantsIn(program);
    this.levelsOf = tuplesIn(functions, stepsOf(program).values).levelsOf;
    this.shaper = new Shaper(functions, this.constants, varTypes);
  }
  fresh(name: string): string {
    return `${name}'${++this.made}`;
  }
  /** What has a value after this step, and which of it is a tuple. */
  after(step: Expression, here: Here): Here {
    return {
      ...here,
      known: afterStep(step, here.known),
      tuples: this.tuplesAfter(step, here.tuples),
    };
  }
  private constantLevels(): Levels {
    return [...this.constants].reduce<Levels>((levels, [name, value]) => {
      const own = this.levelsOf(value, levels);
      return own === 0 ? levels : new Map(levels).set(name, own);
    }, new Map());
  }
  /** Which names are a tuple once these steps are done. */
  private tuplesAfter(step: Expression, before: Levels): Levels {
    if (step.kind === "exists") return this.tuplesAfter(step.body, before);
    if (step.kind === "sequence")
      return this.tuplesAfter(step.second, this.tuplesAfter(step.first, before));
    if (step.kind !== "equal" || step.left.kind !== "variable") return before;
    const levels = this.levelsOf(step.right, before);
    return levels === 0 ? before : new Map(before).set(step.left.name, levels);
  }
  /** What follows a condition, which has an answer then. */
  afterCondition(condition: Expression, here: Here): Here {
    const tuples = this.tuplesAfter(condition, here.tuples);
    const before = knownAfterCondition(condition, here.known);
    const isTuple = (callee: Atom): boolean =>
      isKnown(callee, before) &&
      (callee.kind === "tuple" || (callee.kind === "variable" && tuples.has(callee.name)));
    return { ...here, tuples, known: knownAfterCondition(condition, here.known, isTuple) };
  }
  add(name: string, lambda: Lambda): void {
    this.names.push(name);
    this.loops.push(equation(variable(name), lambda));
  }
  /** These steps, after the functions for the loops that are in them. */
  withLoops(...steps: readonly Expression[]): readonly Expression[] {
    const loops = this.loops;
    this.loops = [];
    return [...loops, ...steps];
  }
  /** A function whose vars are gone, or the same one if that isn't possible. */
  inFunction(name: string, lambda: Lambda): Lambda {
    if (!mentionsReferences(lambda)) return lambda;
    const isKept =
      this.functions.get(name) === lambda ? this.keeps.functions.has(name) : this.keeps.locals;
    if (isKept) return lambda;
    const { names, matches, rest } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
    const own = [...names, ...patternNames(lambda.parameter)];
    const here: Here = {
      vars: new Map(),
      // The translation refuses a function that uses a constant from further down.
      known: new Set([...this.functions.keys(), ...this.constants.keys(), ...own]),
      tuples: matches.reduce<Levels>(
        (tuples, match) => this.tuplesAfter(match, tuples),
        this.constantLevels(),
      ),
      where: "single",
    };
    const before = this.loops;
    try {
      const { made } = new Body(this, name, this.shaper.inFunction(lambda)).rewrite(rest, here);
      const [first, ...others] = [...matches, made];
      return first === undefined
        ? lambda
        : { ...lambda, body: exists(names, sequence(first, ...others)) };
    } catch (error) {
      if (!(error instanceof Stays)) throw error;
      this.loops = before;
      return lambda;
    }
  }
}

/** Rewrites one function's body, or the program's own steps. */
class Body {
  private readonly maker: Maker;
  private readonly owner: string;
  /** What its names and vars seem to be, also those that are made on the way. */
  private readonly shapes: Map<string, Shape>;
  /** Names for what is set, to be declared around the part that is rewritten now. */
  names: string[] = [];
  constructor(maker: Maker, owner: string, shapes: Shapes) {
    this.maker = maker;
    this.owner = owner;
    this.shapes = new Map(shapes);
  }
  private shapeOf(atom: Atom): Shape {
    // A name from outside may be one of the program's constants, such as a table.
    return ofAtom(atom, this.shapes, (each) => this.maker.shaper.ofFunction(each, this.shapes));
  }
  private name(of: string): Atom {
    const name = this.fresh(of);
    this.names.push(...namesInAtom(name));
    return name;
  }
  /** Another name for what this one is, to be declared elsewhere. */
  private fresh(of: string, shape = this.shapes.get(of)): Atom {
    const name = this.maker.fresh(of);
    if (shape !== undefined) this.shapes.set(name, shape);
    return variable(name);
  }
  /** Rewrite a part that declares the names for what is set in it. */
  private framed(part: () => Done): Done {
    const before = this.names;
    this.names = [];
    const done = part();
    const made = exists(this.names, done.made);
    this.names = before;
    return { ...done, made };
  }
  private inside(expression: Expression, here: Here): Expression {
    return this.framed(() => this.rewrite(expression, here)).made;
  }
  /** What these vars are after this, as `(x, y)`, and before that its value if somebody uses it. */
  private boxed(
    expression: Expression,
    here: Here,
    set: readonly string[],
    isUsed = true,
  ): Expression {
    return this.framed(() => {
      const { made: body, here: after } = this.rewrite(expression, here, isUsed);
      const vars = set.map((name) => valueOf(name, after));
      if (!isUsed) return { made: sequence(body, packed(vars)), here: after };
      const value = this.name("value");
      return { made: sequence(equation(value, body), tuple([value, ...vars])), here: after };
    }).made;
  }
  /** Take apart what `boxed` gives, here. */
  private unboxed(box: Expression, here: Here, set: readonly string[], isUsed = true): Done {
    const value = isUsed ? [this.name("value")] : [];
    const own = set.map((name) => [name, this.name(name)] as const);
    const parts = packed([...value, ...own.map(([, name]) => name)]);
    const last = value[0] ?? tuple([]);
    return {
      made: sequence(equation(parts, box), last),
      here: {
        ...here,
        vars: new Map([...here.vars, ...own]),
        known: new Set([...here.known, ...freeVariables(parts)]),
      },
    };
  }

  private atom(atom: Atom, here: Here): Atom {
    switch (atom.kind) {
      case "current":
        return valueOf(atom.name, here);
      case "tuple":
        return { ...atom, items: atom.items.map((item) => this.atom(item, here)) };
      case "lambda":
        if ([...freeVariables(atom)].some((name) => here.vars.has(name)))
          throw new Stays("a var that a function inside uses");
        return this.maker.inFunction(this.owner, atom);
      default:
        return atom;
    }
  }
  /** Rewrite an expression. Of a `for`, what it gives may be of no use. */
  rewrite(expression: Expression, here: Here, isUsed = true): Done {
    const { where } = here;
    const as = (made: Expression): Done => ({ made, here });
    const set = setIn(expression, here.vars);
    if (set.length > 0 && where === "many") throw new Stays("a var set for many answers");
    switch (expression.kind) {
      case "integer":
      case "char":
      case "variable":
      case "builtin":
      case "current":
      case "tuple":
      case "lambda":
        return as(this.atom(expression, here));
      case "fail":
        return as(expression);
      case "arithmetic":
      case "compare": {
        const left = this.atom(expression.left, here);
        return as({ ...expression, left, right: this.atom(expression.right, here) });
      }
      case "apply": {
        const callee = this.atom(expression.callee, here);
        const argument = this.atom(expression.argument, here);
        const made: Expression = { ...expression, callee, argument };
        return as(where === "single" ? this.withOneAnswer(made, callee, argument, here) : made);
      }
      case "ofType": {
        const value = this.atom(expression.value, here);
        return as({ ...expression, value, type: this.atom(expression.type, here) });
      }
      case "var":
        // The outermost var declares the names for all that is set in its scope.
        return here.vars.size === 0
          ? this.framed(() => this.declared(expression, here))
          : this.declared(expression, here);
      case "set": {
        const { made: value, here: after } = this.rewrite(expression.value, here);
        const own = this.name(expression.name);
        const first = equation(own, value);
        const vars = new Map(after.vars).set(expression.name, own);
        const made = sequence(first, tuple([]));
        return { made, here: this.maker.after(first, { ...after, vars }) };
      }
      case "exists": {
        const { name } = expression;
        if (here.vars.has(name)) throw new Stays("a name that hides a var");
        const known = new Set([...here.known].filter((each) => each !== name));
        const { made: body, here: after } = this.rewrite(expression.body, { ...here, known });
        return { made: { ...expression, body }, here: after };
      }
      case "sequence": {
        const first = this.rewrite(expression.first, here, false);
        const after = this.maker.after(first.made, first.here);
        const second = this.rewrite(expression.second, after, isUsed);
        return { ...second, made: { ...expression, first: first.made, second: second.made } };
      }
      case "equal": {
        const left = this.atom(expression.left, here);
        const { made: right, here: after } = this.rewrite(expression.right, here);
        return { made: { ...expression, left, right }, here: after };
      }
      case "ascription": {
        // Its type is asked inside, so a set there has to stay there.
        if (set.length > 0) throw new Stays("a var set in a value with a type");
        const type = this.atom(expression.type, here);
        return as({ ...expression, type, body: this.inside(expression.body, here) });
      }
      case "choice": {
        if (where === "single") throw new Stays("a choice beside a var");
        const { left, right } = expression;
        if (set.length === 0)
          return as({
            ...expression,
            left: this.inside(left, here),
            right: this.inside(right, here),
          });
        const [one, other] = [this.boxed(left, here, set), this.boxed(right, here, set)];
        return this.unboxed({ ...expression, left: one, right: other }, here, set);
      }
      case "if": {
        const tested = where === "many" ? "many" : "first";
        const { condition, here: after } = this.condition(expression.condition, here, tested);
        const then = { ...after, where };
        const { thenBody, elseBody } = expression;
        if (set.length === 0)
          return as({
            ...expression,
            condition,
            thenBody: this.inside(thenBody, then),
            elseBody: this.inside(elseBody, here),
          });
        const box: Expression = {
          ...expression,
          condition,
          thenBody: this.boxed(thenBody, then, set),
          elseBody: this.boxed(elseBody, here, set),
        };
        return this.unboxed(box, here, set);
      }
      case "one":
      case "check": {
        const isFirst = expression.kind === "one" && where !== "many";
        const within: Here = { ...here, where: isFirst ? "first" : where };
        if (set.length === 0) {
          const body = this.inside(expression.body, within);
          // `f(x)` is a claim like this already.
          const isClaimed = expression.body.kind === "apply" && body.kind === "check";
          return as({ ...expression, body: isClaimed ? body.body : body });
        }
        const body = this.boxed(expression.body, within, set);
        return this.unboxed({ ...expression, body }, here, set);
      }
      case "all": {
        if (set.length > 0) throw new Stays("a var set for many answers");
        return as({
          ...expression,
          body: this.inside(expression.body, { ...here, where: "many" }),
        });
      }
      case "for":
        return set.length === 0
          ? as(this.loop(expression, here))
          : this.loopThatSets(expression, here, set, isUsed);
    }
  }
  private declared(expression: Var, before: Here): Done {
    const { first, here } = this.begun(expression, before);
    const { made, here: last } = this.rewrite(expression.body, here);
    const vars = new Map(last.vars);
    vars.delete(expression.name);
    return { made: sequence(first, made), here: { ...last, vars } };
  }
  /** The step that gives a var its first value, and how things are where its scope begins. */
  begun(
    { name, value: start }: Var,
    before: Here,
  ): { readonly first: Expression; readonly here: Here } {
    if (before.vars.has(name)) throw new Stays("a var that hides another");
    const { made: value, here } = this.rewrite(start, before);
    const own = this.name(name);
    const first = equation(own, value);
    const vars = new Map(here.vars).set(name, own);
    return { first, here: this.maker.after(first, { ...here, vars }) };
  }
  /** What follows a condition sees the names that it declares. */
  private condition(
    expression: Expression,
    here: Here,
    where: Where,
  ): { readonly condition: Expression; readonly here: Here } {
    const done = this.framed(() => this.rewrite(expression, { ...here, where }));
    const { known, tuples } = this.maker.afterCondition(done.made, here);
    return { condition: done.made, here: { ...done.here, known, tuples } };
  }
  /** A loop that sets nothing. */
  private loop(expression: Loop, here: Here): Expression {
    const { input } = expression;
    const { condition, here: after } = this.condition(expression.condition, here, "many");
    const body = this.inside(expression.body, {
      ...after,
      where: here.where === "many" ? "many" : "single",
    });
    const own =
      input === undefined ? {} : { input: { ...input, argument: this.atom(input.argument, here) } };
    return { ...expression, ...own, condition, body };
  }
  /** First all that the condition finds, and then a round for each of these. */
  private loopThatSets(written: Loop, here: Here, set: readonly string[], isUsed: boolean): Done {
    if (written.input !== undefined) throw new Stays("a loop that is compared with a value");
    if (setIn(written.condition, here.vars).length > 0)
      throw new Stays("a loop whose condition sets something");
    const asking = this.askingInside(written, here, set, isUsed);
    const isAsking = asking !== null;
    const expression = asking ?? written;
    const { condition, here: after } = this.condition(expression.condition, here, "many");
    const used = freeVariables(expression.body);
    const found = namesOf(condition).filter((name) => used.has(name));
    const whole = wholeTuple(condition);
    const isWhole = whole !== null && found.every((name) => name === whole.name);
    const items = isWhole ? whole.tuple : this.name("items");
    const names = isWhole ? [whole.name] : found;
    const item = packed(names.map(variable));
    const collected = equation(items, { kind: "for", condition, body: item });
    const shape = isWhole
      ? this.shapeOf(items)
      : listOfAll(names.map((name) => this.shapeOf(variable(name))));
    const round = this.round(expression.body, after, set, isUsed, names, asList(shape), isAsking);
    const states = set.map((name) => valueOf(name, here));
    const done = this.unboxed(round.call(items, integer(0n), states), here, set, isUsed);
    return isWhole ? done : { ...done, made: sequence(collected, done.made) };
  }
  /**
   * `for (x: xs; n > 0) { set n = n - x }` asks for n before each round. So that is the loop
   * `for (x: xs) { if (n > 0) then { … } else { () } }`, as long as `n > 0` has one answer at most. If the
   * result is used, then each round gives `(result,)` or `()` here, to be joined.
   *
   * What asks for no var may be written like that as well, if all that it uses has a value. Then the round
   * knows that it holds. Null if there is nothing like that.
   */
  private askingInside(
    expression: Loop,
    here: Here,
    set: readonly string[],
    isUsed: boolean,
  ): Loop | null {
    const names: string[] = [];
    const steps: Expression[] = [];
    for (let rest: Expression | null = expression.condition; rest !== null;) {
      if (rest.kind === "exists") {
        names.push(rest.name);
        rest = rest.body;
      } else {
        steps.push(rest.kind === "sequence" ? rest.first : rest);
        rest = rest.kind === "sequence" ? rest.second : null;
      }
    }
    const isReading = steps.some((step) => reads(step, set));
    const from = isReading
      ? steps.findIndex((step) => reads(step, set))
      : this.testsFrom(names, steps, here);
    if (from === steps.length) return null;
    // The function for a round says nothing of a name whose type isn't known. Then the test stays here.
    const isUntyped = (name: string): boolean => {
      const isOutside = !names.includes(name) && !here.vars.has(name);
      const { functions, constants } = this.maker;
      if (!isOutside || functions.has(name) || constants.has(name)) return false;
      const type = typeOf(this.shapeOf(variable(name)));
      return type.kind === "builtin" && type.name === "any";
    };
    const moved = steps.slice(from);
    if (!isReading && moved.some((step) => [...freeVariables(step)].some(isUntyped))) return null;
    const searches = steps.slice(0, from);
    const [search, ...searchedToo] = searches;
    if (search === undefined) throw new Stays("a loop that only asks for what it sets");
    const searched = searches.reduce<ReadonlySet<string>>(
      (all, step) => new Set([...all, ...freeVariables(step)]),
      new Set(),
    );
    const isSearched = (name: string): boolean => searched.has(name);
    const condition = exists(names.filter(isSearched), sequence(search, ...searchedToo));
    let inside = this.maker.afterCondition(condition, here);
    const asked = moved.map((step) => {
      const one = this.withOneAnswerAtMost(step, inside);
      inside = this.maker.after(step, inside);
      return one;
    });
    const [first, ...others] = asked;
    if (first === undefined) return expression;
    const item = this.fresh("item");
    const body: Expression = {
      kind: "if",
      condition: exists(
        names.filter((name) => !isSearched(name)),
        sequence(first, ...others),
      ),
      thenBody: isUsed
        ? exists(namesInAtom(item), sequence(equation(item, expression.body), tuple([item])))
        : sequence(expression.body, tuple([])),
      elseBody: tuple([]),
    };
    return { ...expression, condition, body };
  }
  /** The index of the first step of a condition from which on all that is used has a value. */
  private testsFrom(names: readonly string[], steps: readonly Expression[], here: Here): number {
    for (let from = 1; from < steps.length; from++) {
      const [first = none, ...others] = steps.slice(0, from);
      let inside = this.maker.afterCondition(sequence(first, ...others), here);
      // In `i: int; x := xs[i]` the second step isn't a test, as i has its values from there.
      const given = new Set([first, ...others].flatMap(givenIn));
      const isFinding = (step: Expression): boolean => {
        const isDefinition = step.kind === "equal" && step.left.kind === "variable";
        const used = freeVariables(isDefinition ? step.right : step);
        return [...used].some((name) => names.includes(name) && !given.has(name));
      };
      const isTest = steps.slice(from).every((step) => {
        if (isFinding(step)) return false;
        for (const name of givenIn(step)) given.add(name);
        if (!isOneAtMost(step) || knownAfter(step, inside.known) === null) return false;
        inside = this.maker.after(step, inside);
        return true;
      });
      if (isTest) return from;
    }
    return steps.length;
  }
  /** A step of a condition, where each call claims to have one answer at most. */
  private withOneAnswerAtMost(step: Expression, here: Here): Expression {
    switch (step.kind) {
      case "equal":
        return { ...step, right: this.withOneAnswerAtMost(step.right, here) };
      case "apply":
        return this.withOneAnswer(step, step.callee, step.argument, here);
      case "check":
      case "integer":
      case "char":
      case "variable":
      case "tuple":
      case "current":
      case "compare":
      case "arithmetic":
      case "for":
      case "all":
      case "one":
        return step;
      case "exists":
        return { ...step, body: this.withOneAnswerAtMost(step.body, here) };
      case "sequence": {
        const first = this.withOneAnswerAtMost(step.first, here);
        const after = this.maker.after(step.first, here);
        return { ...step, first, second: this.withOneAnswerAtMost(step.second, after) };
      }
      default:
        throw new Stays("a loop that may find several answers after it asks for what it sets");
    }
  }
  /** Make the function that does this for each item, and say how it is called. */
  private round(
    expression: Expression,
    before: Here,
    set: readonly string[],
    isUsed: boolean,
    found: readonly string[],
    items: Shape,
    /** Whether a round gives the items of the result that come from it, as `(x,)` or `()`. */
    givesItems: boolean,
  ): { readonly call: (items: Atom, at: Atom, states: readonly Atom[]) => Expression } {
    const { maker } = this;
    const fresh = (name: string): Atom => this.fresh(name);
    const callee = fresh(`${this.owner}'loop`);
    const list = this.fresh("items", items);
    const [index, next] = [fresh("index"), fresh("next")];
    const [given, states, last] = [set.map(fresh), set.map(fresh), set.map(fresh)];
    const vars = new Map(before.vars);
    set.forEach((name, at) => vars.set(name, given[at] ?? valueOf(name, before)));
    const known = new Set([...before.known, ...found, ...given.flatMap(namesInAtom)]);
    const start: Here = { ...before, vars, known, where: "single" };
    const body = new Body(maker, this.owner, this.shapes).boxed(expression, start, set, isUsed);
    // What the loop uses from outside. The functions of the program are there anyway.
    const own = [...found, ...given.flatMap(namesInAtom)];
    const outer = [...freeVariables(body)].filter(
      (name) =>
        !maker.functions.has(name) &&
        !maker.constants.has(name) &&
        !maker.names.includes(name) &&
        !own.includes(name),
    );
    const isSure = !mayFail(expression);
    const typesOf = (names: readonly Atom[]): readonly Atom[] =>
      names.map((name) => typeOf(this.shapeOf(name)));
    const call = (of: Atom, at: Atom, values: readonly Atom[]): Expression => {
      const argument = tuple([...outer.map(variable), of, at, ...values]);
      const made: Expression = { kind: "apply", callee, argument };
      if (isSure) return { kind: "check", effect: "succeeds", body: made };
      // This loop may fail, and a value that its types refuse must not be taken for that.
      const test = (type: Atom, argument: Atom): Expression => {
        const body: Expression = { kind: "apply", callee: type, argument };
        return { kind: "check", effect: "succeeds", body };
      };
      const isAgain = of === list;
      const all = [...(isAgain ? [] : [...outer.map(variable), of]), ...values];
      const types = typesOf([...(isAgain ? [] : [...outer.map(variable), list]), ...given]);
      const tests = types.flatMap((type, which) => {
        const value = all[which];
        const isAny = type.kind === "builtin" && type.name === "any";
        return isAny || value === undefined ? [] : [test(type, value)];
      });
      const [first, ...others] = [...tests, made];
      return first === undefined ? made : sequence(first, ...others);
    };
    const [value, values, all] = [fresh("value"), fresh("values"), fresh("all")];
    const steps: readonly [Expression, ...Expression[]] = isUsed
      ? [
          equation(tuple([value, ...states]), body),
          equation(next, sum(index, integer(1n))),
          equation(tuple([values, ...last]), call(list, next, states)),
          equation(all, sum(givesItems ? value : tuple([value]), values)),
          tuple([all, ...last]),
        ]
      : [
          equation(packed(states), body),
          equation(next, sum(index, integer(1n))),
          call(list, next, states),
        ];
    const declared = [value, ...states, next, values, ...last, all].flatMap(namesInAtom);
    const from = packed(found.map(variable));
    const made: Expression = {
      kind: "if",
      condition: exists(found, equation(from, { kind: "apply", callee: list, argument: index })),
      thenBody: exists(isUsed ? declared : declared.slice(1, 2 + set.length), sequence(...steps)),
      elseBody: isUsed ? tuple([tuple([]), ...given]) : packed(given),
    };
    const range = this.rangeOf(expression, set, given, isUsed, givesItems);
    const typed = [...outer.map(variable), list, index, ...given];
    const types = typesOf(typed);
    const parameters = typed.flatMap((atom, at) =>
      namesInAtom(atom).map((name) => ({
        name,
        type: atom === index ? typeFrom("type{i: int where i >= 0}") : (types[at] ?? anything),
      })),
    );
    for (const name of namesInAtom(callee))
      maker.add(name, functionOf(parameters, made, isSure ? "succeeds" : "decides", range));
    return { call };
  }
  /**
   * What the function for a loop gives, where that isn't easily found by trying: a list of records, or a
   * var that is guessed to keep its type. Null if nobody has to say it.
   */
  private rangeOf(
    body: Expression,
    set: readonly string[],
    states: readonly Atom[],
    isUsed: boolean,
    givesItems: boolean,
  ): Atom | null {
    const { shaper } = this.maker;
    const gives = isUsed ? shaper.gives(body, this.shapes) : null;
    const item = gives !== null && givesItems ? itemOf(gives) : gives;
    const isRecord = item !== null && (item.kind === "tuple" || item.kind === "named");
    if (!(isRecord && isClear(item)) && !set.some((name) => shaper.varTypes.stays.has(name)))
      return null;
    const shapes = states.map((name) => this.shapeOf(name));
    const items: readonly Shape[] =
      item === null ? shapes : [asList({ kind: "list", item }), ...shapes];
    const [only] = items;
    return typeOf(items.length === 1 && only !== undefined ? only : { kind: "tuple", items });
  }
  /**
   * A call beside a var, which may have one answer at most: in the Machine a var keeps what it was set to
   * for an answer that didn't last. That can't be told from here, so it is claimed, and has to be proved.
   */
  private withOneAnswer(
    call: Expression,
    callee: Atom,
    argument: Atom,
    { known }: Here,
  ): Expression {
    if (callee.kind === "builtin") return call;
    if (!isKnown(argument, known)) throw new Stays("a search beside a var");
    return { kind: "check", effect: "decides", body: call };
  }
}

/** The names that may get a value from this step, and not only from one after it, as i in `i: int`. */
function givenIn(step: Expression): readonly string[] {
  switch (step.kind) {
    case "apply":
      return step.callee.kind === "builtin" ? [] : namesInAtom(step.argument);
    case "equal": {
      // `i: int` is `i = int[i']`.
      const isTest = step.right.kind === "apply" && step.right.callee.kind === "builtin";
      return isTest ? [] : [...namesInAtom(step.left), ...givenIn(step.right)];
    }
    case "variable":
    case "tuple":
      return namesInAtom(step);
    default:
      return [];
  }
}
/** Whether `withOneAnswerAtMost` takes this. */
function isOneAtMost(step: Expression): boolean {
  switch (step.kind) {
    case "equal":
      return isOneAtMost(step.right);
    case "exists":
      return isOneAtMost(step.body);
    case "sequence":
      return isOneAtMost(step.first) && isOneAtMost(step.second);
    default:
      return !["choice", "if", "fail", "lambda", "builtin", "ascription", "ofType"].includes(
        step.kind,
      );
  }
}

/** The program once more for each guess of which vars keep the type that they start with. */
export function withNarrowVars(written: Expression): readonly Expression[] {
  const left = new Set<string>();
  withoutVars(written, { stays: new Set(), left });
  const names = [...left];
  // All of them first. With more than these only that is tried.
  const some =
    names.length > mostNarrow ? [names] : subsetsOf(names).filter(({ length }) => length > 0);
  return [...some]
    .sort((one, other) => other.length - one.length)
    .map((stays) => withoutVars(written, { stays: new Set(stays), left }));
}
const mostNarrow = 3;
const subsetsOf = (names: readonly string[]): readonly (readonly string[])[] =>
  names.reduce<readonly (readonly string[])[]>(
    (all, name) => [...all, ...all.map((each) => [...each, name])],
    [[]],
  );

/** What has to keep its vars. */
interface Keeps {
  readonly functions: Set<string>;
  /** Functions inside of others. */
  locals: boolean;
  /** The program's own steps. */
  program: boolean;
}
/** The program without its vars. For `varTypes` see there. */
export function withoutVars(
  written: Expression,
  varTypes: VarTypes = { stays: new Set(), left: new Set() },
): Expression {
  const apart = constantsOutside(namesApart(written));
  const program = valuesFirst(apart, definitionsIn(apart));
  if (!mentionsReferences(program)) return program;
  const functions = definitionsIn(program);
  const keeps: Keeps = { functions: new Set(), locals: false, program: false };
  const attempt = (): Expression => {
    const isAll = !keeps.program;
    const maker = new Maker(program, functions, keeps, varTypes);
    const body = new Body(maker, "program", maker.shaper.inside(program));
    /** The program's own steps. If one of its vars has to stay, then only its functions change. */
    const inProgram = (part: Expression, here: Here): Expression => {
      const inTurn = (...steps: readonly Expression[]): Expression => {
        const [first, ...others] = steps;
        return first === undefined ? tuple([]) : sequence(first, ...others);
      };
      if (part.kind === "exists") return { ...part, body: inProgram(part.body, here) };
      if (part.kind === "sequence" && isFunction(part.first)) {
        const { first, second } = part;
        if (first.kind !== "equal" || first.right.kind !== "lambda") return part;
        const { left, right } = first;
        if (left.kind !== "variable") return part;
        if (isAll && [...freeVariables(right)].some((name) => here.vars.has(name)))
          throw new Stays("a var that a function uses");
        const made = { ...first, right: maker.inFunction(left.name, right) };
        return inTurn(...maker.withLoops(made), inProgram(second, here));
      }
      if (!isAll) {
        if (part.kind === "sequence") return { ...part, second: inProgram(part.second, here) };
        return part;
      }
      if (part.kind === "sequence") {
        const { made, here: after } = body.rewrite(part.first, here, false);
        const steps = maker.withLoops(made);
        return inTurn(...steps, inProgram(part.second, maker.after(made, after)));
      }
      if (part.kind === "var") {
        const { first, here: inside } = body.begun(part, here);
        return inTurn(...maker.withLoops(first), inProgram(part.body, inside));
      }
      const { made } = body.rewrite(part, here);
      return inTurn(...maker.withLoops(made));
    };
    const made = inProgram(program, {
      vars: new Map(),
      known: new Set(functions.keys()),
      tuples: new Map(),
      where: "single",
    });
    return exists([...maker.names, ...body.names], made);
  };
  for (;;) {
    const size = keeps.functions.size + Number(keeps.locals) + Number(keeps.program);
    try {
      const made = attempt();
      // A function whose vars are gone has to have a value for each parameter: see `started.ts`.
      const started = startedWithoutValue(made);
      if (started.isLocal) keeps.locals = true;
      for (const name of started.functions) {
        const owner = loopOf(name) ?? name;
        const own = functions.get(owner);
        if (own === undefined) keeps.program = true;
        else if (mentionsReferences(own)) keeps.functions.add(owner);
      }
      if (size === keeps.functions.size + Number(keeps.locals) + Number(keeps.program)) return made;
    } catch (error) {
      if (!(error instanceof Stays) || keeps.program) throw error;
      keeps.program = true;
    }
  }
}
