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
import {
  allKinds,
  builtin,
  isCounted,
  itemOf,
  kindOfAll,
  kindOfItems,
  kindOfResults,
  kindOfType,
  kindsAfter,
  kindsInside,
  listType,
  mayFail,
  typeOfKind,
} from "./kinds.ts";
import { startedWithoutValue } from "./started.ts";
import { namesApart } from "./apart.ts";
import type { Kind, Kinds } from "./kinds.ts";
import { givesBack, namesOf, typeFrom } from "./program.ts";
import type { Lambda } from "./program.ts";
import { wholeTuple } from "./types.ts";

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
  readonly kinds: Kinds;
  /** The names with a value by now. */
  readonly known: ReadonlySet<string>;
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
const tuple = (items: readonly Atom[]): Atom => ({ kind: "tuple", items });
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
/** `(p: t, q: u)<effect> => body`, as the parser writes it. */
function functionOf(
  parameters: readonly { readonly name: string; readonly type: Atom }[],
  body: Expression,
  effect: "succeeds" | "decides",
): Lambda {
  const given = parameters.map(({ name }) => `${name}'`);
  const matches = parameters.map(({ name, type }) =>
    equation(variable(name), {
      kind: "apply",
      callee: type,
      argument: variable(`${name}'`),
      typeCheck: true,
    }),
  );
  const names = parameters.map(({ name }) => name);
  return {
    kind: "lambda",
    parameter: { kind: "name", name: "'whole" },
    body: exists(
      [...names, ...given, "'again"],
      sequence(
        equation(variable("'whole"), tuple(given.map(variable))),
        ...matches,
        equation(variable("'again"), tuple(names.map(variable))),
        body,
      ),
    ),
    declared: { effect, domain: parameters.length + 2 },
  };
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
/** What this var is set to, here and further in. */
const valuesFor = (name: string, expression: Expression): readonly Expression[] => [
  ...(expression.kind === "set" && expression.name === name ? [expression.value] : []),
  ...subexpressions(expression).flatMap((part) => valuesFor(name, part)),
];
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

/** Names and functions for what is made. */
class Maker {
  private made = 0;
  private loops: Expression[] = [];
  /** The functions for loops, to be declared for the whole program. */
  readonly names: string[] = [];
  readonly functions: ReadonlyMap<string, Lambda>;
  private readonly isGivenBack = givesBack();
  /** Of which kind the results of the program's functions are. */
  readonly resultKinds = new Map<string, Kind>();
  private readonly keeps: Keeps;
  constructor(functions: ReadonlyMap<string, Lambda>, keeps: Keeps) {
    this.functions = functions;
    this.keeps = keeps;
    for (const [name, lambda] of functions) {
      const kind = kindOfResults(lambda, functions);
      if (kind !== undefined) this.resultKinds.set(itemOf(name), kind);
    }
  }
  fresh(name: string): string {
    return `${name}'${++this.made}`;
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
    const types = new Map<string, Atom>();
    const kinds = new Map(this.resultKinds);
    for (const name of own) kinds.delete(itemOf(name));
    for (const match of matches) {
      if (match.kind !== "equal" || match.left.kind !== "variable") continue;
      const { left, right } = match;
      if (right.kind !== "apply" || right.typeCheck !== true) continue;
      // A type that mentions another parameter means nothing where the loop's function is.
      const isOutside = [...freeVariables(right.callee)].every(
        (each) => this.functions.has(each) && !own.includes(each),
      );
      if (isOutside && this.isGivenBack(right.callee, this.functions))
        types.set(left.name, right.callee);
      const kind = kindOfType(right.callee, this.functions);
      if (kind !== undefined) kinds.set(left.name, kind);
      const kindOfEach = kindOfItems(right.callee, this.functions);
      if (kindOfEach !== undefined) kinds.set(itemOf(left.name), kindOfEach);
    }
    const here: Here = {
      vars: new Map(),
      kinds,
      known: new Set([...this.functions.keys(), ...own]),
      where: "single",
    };
    const before = this.loops;
    try {
      const { made } = new Body(this, name, types).rewrite(rest, here);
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
  /** What the function's parameters were declared to be. */
  private readonly types: ReadonlyMap<string, Atom>;
  /** Names for what is set, to be declared around the part that is rewritten now. */
  names: string[] = [];
  constructor(maker: Maker, owner: string, types: ReadonlyMap<string, Atom>) {
    this.maker = maker;
    this.owner = owner;
    this.types = types;
  }
  private name(of: string): Atom {
    const name = this.maker.fresh(of);
    this.names.push(name);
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
        const known = afterStep(first, after.known);
        return { made: sequence(first, tuple([])), here: { ...after, vars, known } };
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
        const known = afterStep(first.made, first.here.known);
        const second = this.rewrite(expression.second, { ...first.here, known }, isUsed);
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
    { name, value: start, body }: Var,
    before: Here,
  ): { readonly first: Expression; readonly here: Here } {
    if (before.vars.has(name)) throw new Stays("a var that hides another");
    const { made: value, here } = this.rewrite(start, before);
    const own = this.name(name);
    const first = equation(own, value);
    const values = [start, ...valuesFor(name, body)];
    // Only a guess: a loop tests it, and if it is wrong, then nothing is proved.
    const kinds = new Map(here.kinds);
    const found = allKinds.find((kind) => {
      const inside = kindsInside(body, new Map(here.kinds).set(name, kind));
      return kindOfAll(values, inside) === kind;
    });
    const kind = found ?? (isCounted(name, body) ? "int" : undefined);
    if (kind !== undefined) kinds.set(name, kind);
    const vars = new Map(here.vars).set(name, own);
    return { first, here: { ...here, vars, kinds, known: afterStep(first, here.known) } };
  }
  /** What follows a condition sees the names that it declares. */
  private condition(
    expression: Expression,
    here: Here,
    where: Where,
  ): { readonly condition: Expression; readonly here: Here } {
    const done = this.framed(() => this.rewrite(expression, { ...here, where }));
    const known = knownAfterCondition(done.made, here.known) ?? here.known;
    return { condition: done.made, here: { ...done.here, known } };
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
  private loopThatSets(
    expression: Loop,
    here: Here,
    set: readonly string[],
    isUsed: boolean,
  ): Done {
    if (expression.input !== undefined) throw new Stays("a loop that is compared with a value");
    if (reads(expression.condition, set) || setIn(expression.condition, here.vars).length > 0)
      throw new Stays("a loop whose condition depends on what it sets");
    const { condition, here: after } = this.condition(expression.condition, here, "many");
    const used = freeVariables(expression.body);
    const found = namesOf(condition).filter((name) => used.has(name));
    const whole = wholeTuple(condition);
    const isWhole = whole !== null && found.every((name) => name === whole.name);
    const items = isWhole ? whole.tuple : this.name("items");
    const names = isWhole ? [whole.name] : found;
    const item = packed(names.map(variable));
    const collected = equation(items, { kind: "for", condition, body: item });
    const kinds = kindsAfter(condition, after.kinds);
    const listed = isWhole ? undefined : listType(names.map((name) => kinds.get(name)));
    const before = { ...after, kinds };
    const round = this.round(expression.body, before, set, isUsed, names, items, listed);
    const states = set.map((name) => valueOf(name, here));
    const done = this.unboxed(round.call(items, integer(0n), states), here, set, isUsed);
    return isWhole ? done : { ...done, made: sequence(collected, done.made) };
  }
  /** Make the function that does this for each item, and say how it is called. */
  private round(
    expression: Expression,
    before: Here,
    set: readonly string[],
    isUsed: boolean,
    found: readonly string[],
    items: Atom,
    listed: Atom | undefined,
  ): { readonly call: (items: Atom, at: Atom, states: readonly Atom[]) => Expression } {
    const { maker } = this;
    const fresh = (name: string): Atom => variable(maker.fresh(name));
    const callee = fresh(`${this.owner}'loop`);
    const [list, index, next] = [fresh("items"), fresh("index"), fresh("next")];
    const [given, states, last] = [set.map(fresh), set.map(fresh), set.map(fresh)];
    const vars = new Map(before.vars);
    set.forEach((name, at) => vars.set(name, given[at] ?? valueOf(name, before)));
    const known = new Set([...before.known, ...found, ...given.flatMap(namesInAtom)]);
    const start: Here = { ...before, vars, known, where: "single" };
    const body = new Body(maker, this.owner, this.types).boxed(expression, start, set, isUsed);
    // What the loop uses from outside. The functions of the program are there anyway.
    const own = [...found, ...given.flatMap(namesInAtom)];
    const outer = [...freeVariables(body)].filter(
      (name) => !maker.functions.has(name) && !maker.names.includes(name) && !own.includes(name),
    );
    const isSure = !mayFail(expression);
    const kinds = set.map((name) => before.kinds.get(name));
    const call = (of: Atom, at: Atom, values: readonly Atom[]): Expression => {
      const argument = tuple([...outer.map(variable), of, at, ...values]);
      const made: Expression = { kind: "apply", callee, argument };
      if (isSure) return { kind: "check", effect: "succeeds", body: made };
      // This loop may fail, and a value that its types refuse must not be taken for that.
      const test = (type: Atom, argument: Atom): Expression => {
        const body: Expression = { kind: "apply", callee: type, argument };
        return { kind: "check", effect: "succeeds", body };
      };
      const tests = [
        ...(listed === undefined || of === list ? [] : [test(listed, of)]),
        ...values.flatMap((value, which) => {
          const kind = kinds[which];
          return kind === undefined ? [] : [test(typeOfKind(kind), value)];
        }),
      ];
      const [first, ...others] = [...tests, made];
      return first === undefined ? made : sequence(first, ...others);
    };
    const [value, values, all] = [fresh("value"), fresh("values"), fresh("all")];
    const steps: readonly [Expression, ...Expression[]] = isUsed
      ? [
          equation(tuple([value, ...states]), body),
          equation(next, sum(index, integer(1n))),
          equation(tuple([values, ...last]), call(list, next, states)),
          equation(all, sum(tuple([value]), values)),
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
    const typeOf = (atom: Atom): Atom | undefined =>
      atom.kind === "variable" ? this.types.get(atom.name) : undefined;
    const parameters = [
      ...outer.map((name) => ({ name, type: typeOf(variable(name)) ?? builtin("any") })),
      ...namesInAtom(list).map((name) => ({
        name,
        type: listed ?? typeOf(items) ?? builtin("tuple"),
      })),
      ...namesInAtom(index).map((name) => ({ name, type: typeFrom("type{i: int where i >= 0}") })),
      ...given.flatMap(namesInAtom).map((name, at) => ({ name, type: typeOfKind(kinds[at]) })),
    ];
    for (const name of namesInAtom(callee))
      maker.add(name, functionOf(parameters, made, isSure ? "succeeds" : "decides"));
    return { call };
  }
  /**
   * A call beside a var, which may have one answer at most: in the Machine a var keeps what it was set to
   * for an answer that didn't last. That is what an effect says of a function of the program. Of what
   * a local name means it isn't known, so there it is claimed, and has to be proved.
   */
  private withOneAnswer(
    call: Expression,
    callee: Atom,
    argument: Atom,
    { known }: Here,
  ): Expression {
    if (callee.kind === "builtin") return call;
    if (!isKnown(argument, known)) throw new Stays("a search beside a var");
    const lambda = callee.kind === "variable" ? this.maker.functions.get(callee.name) : undefined;
    if (lambda === undefined) return { kind: "check", effect: "decides", body: call };
    if (lambda.declared?.effect === "iterates") throw new Stays("a search beside a var");
    return call;
  }
}

/** What has to keep its vars. */
interface Keeps {
  readonly functions: Set<string>;
  /** Functions inside of others. */
  locals: boolean;
  /** The program's own steps. */
  program: boolean;
}
export function withoutVars(written: Expression): Expression {
  const program = namesApart(written);
  if (!mentionsReferences(program)) return program;
  const functions = definitionsIn(program);
  const keeps: Keeps = { functions: new Set(), locals: false, program: false };
  const attempt = (): Expression => {
    const isAll = !keeps.program;
    const maker = new Maker(functions, keeps);
    const body = new Body(maker, "program", new Map());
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
        const known = afterStep(made, after.known);
        const steps = maker.withLoops(made);
        return inTurn(...steps, inProgram(part.second, { ...after, known }));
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
      kinds: maker.resultKinds,
      known: new Set(functions.keys()),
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
