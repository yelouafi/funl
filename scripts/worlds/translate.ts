// Translate funl functions into the core language of experiments/checked-core/worlds.
//
// The subset: integers, tuples, equations, arithmetic, comparisons, choice,
// if, for, all, one, count checks, calls and tuple indexing. Function values,
// references, characters and strings are refused with an explanation.
import type { Atom, Expression } from "../../src/index.ts";
import { parse } from "../../src/index.ts";
import { bodySpine } from "../../src/ast.ts";
import type { Claim, Count, Goal, Term } from "./core.ts";

export class Unsupported extends Error {}
export type Lambda = Extract<Atom, { readonly kind: "lambda" }>;

export interface Definition {
  readonly name: string;
  readonly lambda: Lambda;
  /** Parameters; the place after them is the result. */
  readonly arity: number;
  readonly recursive: boolean;
  /**
   * Taken by its promises where it is called. As in Verse, that is a function
   * with a declared range; one that calls itself has to be too. The body of
   * any other function is run at the call.
   */
  readonly opaque: boolean;
  readonly body: Goal;
  /** What the parameters' types accept. */
  readonly needs: readonly Claim[];
  readonly count: Count;
  /** What the declared range says of the result. */
  readonly gives: readonly Claim[];
}
export interface Refused {
  readonly name: string;
  readonly unsupported: string;
}
export type Translated = Definition | Refused;
export const isDefinition = (each: Translated): each is Definition => "body" in each;

/** What a name in scope stands for: a place, or a definition. */
type Meaning = number | Translated;
type Scope = ReadonlyMap<string, Meaning>;
const bind = (scope: Scope, name: string, meaning: Meaning): Scope =>
  new Map(scope).set(name, meaning);
const all = (goals: readonly Goal[]): Goal => {
  const flat = goals.flatMap((goal) => (goal.kind === "and" ? goal.goals : [goal]));
  const [only] = flat;
  return flat.length === 1 && only !== undefined ? only : { kind: "and", goals: flat };
};

class Translator {
  private next: number;
  /** The function being translated, for its calls to itself. */
  private readonly self: { readonly name: string; readonly arity: number };
  /** Opaque definitions before this one, oldest first. */
  private readonly earlier: readonly Definition[];
  /** Functions whose bodies are being run at a call, to stop a cycle. */
  constructor(
    self: { readonly name: string; readonly arity: number },
    earlier: readonly Definition[],
    firstFree: number,
  ) {
    this.self = self;
    this.earlier = earlier;
    this.next = firstFree;
  }

  private fresh(): number {
    return this.next++;
  }

  /** The place of an atom's value, and the goals that compute it. */
  private place(atom: Expression, scope: Scope): [number, readonly Goal[]] {
    if (atom.kind === "variable") {
      const meaning = scope.get(atom.name);
      if (typeof meaning === "number") return [meaning, []];
      throw new Unsupported(`the function ${atom.name} as a value`);
    }
    const place = this.fresh();
    return [place, [this.define(atom, place, scope)]];
  }
  private places(atoms: readonly Expression[], scope: Scope): [readonly number[], readonly Goal[]] {
    const found = atoms.map((atom) => this.place(atom, scope));
    return [found.map(([place]) => place), found.flatMap(([, goals]) => goals)];
  }
  /** Names that a condition declares first are in scope in what follows it. */
  private condition(condition: Expression, scope: Scope): [Goal, Scope] {
    if (condition.kind === "exists")
      return this.condition(condition.body, bind(scope, condition.name, this.fresh()));
    return [this.define(condition, this.fresh(), scope), scope];
  }

  /** The goal that makes `target` the value of the expression. */
  define(expression: Expression, target: number, scope: Scope): Goal {
    switch (expression.kind) {
      case "variable": {
        const [place] = this.place(expression, scope);
        return { kind: "same", left: target, right: place };
      }
      case "integer":
        return { kind: "literal", place: target, value: expression.value };
      case "tuple": {
        const [items, goals] = this.places(expression.items, scope);
        return all([...goals, { kind: "pack", place: target, items }]);
      }
      case "exists":
        return this.define(expression.body, target, bind(scope, expression.name, this.fresh()));
      case "sequence":
        return all([
          this.define(expression.first, this.fresh(), scope),
          this.define(expression.second, target, scope),
        ]);
      case "equal": {
        const [left, goals] = this.place(expression.left, scope);
        return all([
          ...goals,
          this.define(expression.right, left, scope),
          { kind: "same", left: target, right: left },
        ]);
      }
      case "choice":
        return {
          kind: "or",
          left: this.define(expression.left, target, scope),
          right: this.define(expression.right, target, scope),
        };
      case "fail":
        return { kind: "no" };
      case "arithmetic": {
        const [[left = 0, right = 0], goals] = this.places(
          [expression.left, expression.right],
          scope,
        );
        const { operator } = expression;
        return all([...goals, { kind: "arithmetic", operator, left, right, result: target }]);
      }
      case "compare": {
        const [[left = 0, right = 0], goals] = this.places(
          [expression.left, expression.right],
          scope,
        );
        return all([
          ...goals,
          comparison(expression.operator, left, right),
          { kind: "same", left: target, right: left },
        ]);
      }
      case "if": {
        const own = this.next;
        const [condition, inside] = this.condition(expression.condition, scope);
        const thenGoal = this.define(expression.thenBody, target, inside);
        const elseGoal = this.define(expression.elseBody, target, scope);
        return { kind: "if", own, condition, thenGoal, elseGoal };
      }
      case "check":
        if (expression.effect !== "succeeds" && expression.effect !== "decides")
          throw new Unsupported(`check<${expression.effect}>`);
        return this.once(expression.effect === "decides", expression.body, target, scope);
      case "one": {
        const own = this.fresh();
        const condition = this.define(expression.body, own, scope);
        const thenGoal: Goal = { kind: "same", left: target, right: own };
        return { kind: "if", own, condition, thenGoal, elseGoal: { kind: "no" } };
      }
      case "all": {
        const own = this.fresh();
        const goal = this.define(expression.body, own, scope);
        return { kind: "all", own, goal, item: own, whole: target };
      }
      case "for": {
        const own = this.next;
        const { input } = expression;
        const [condition, inside] = this.condition(expression.condition, scope);
        const item = this.fresh();
        if (input === undefined) {
          const goal = this.define(expression.body, item, inside);
          return { kind: "for", own, condition, goal, item, whole: target };
        }
        // Matched against a value: each round gives one item of it.
        const goal = this.define(expression.body, this.fresh(), bind(inside, input.item, item));
        const [whole, goals] = this.place(input.argument, scope);
        return all([
          ...goals,
          { kind: "for", own, condition, goal, item, whole },
          { kind: "same", left: target, right: whole },
        ]);
      }
      case "ascription":
        // A run computes the value and checks it; both are in the body.
        return this.define(expression.body, target, scope);
      case "ofType":
        return this.apply(expression.type, expression.value, target, scope);
      case "apply":
        return this.apply(expression.callee, expression.argument, target, scope);
      case "lambda":
        throw new Unsupported("a function value");
      case "builtin":
        throw new Unsupported(`${expression.name} as a value`);
      case "char":
        throw new Unsupported("characters");
      case "current":
      case "var":
      case "set":
        throw new Unsupported("references");
    }
  }

  /** A check on the number of answers binds nothing outside it. */
  private once(mayFail: boolean, body: Expression, target: number, scope: Scope): Goal {
    const own = this.fresh();
    const goal = this.define(body, own, scope);
    return all([
      { kind: "once", mayFail, own, goal },
      { kind: "same", left: target, right: own },
    ]);
  }

  private apply(callee: Atom, argument: Atom, target: number, scope: Scope): Goal {
    if (callee.kind === "builtin") {
      const [place, goals] = this.place(argument, scope);
      const same: Goal = { kind: "same", left: target, right: place };
      const number: Goal = { kind: "number", place };
      switch (callee.name) {
        case "any":
          return all([...goals, same]);
        case "int":
          return all([...goals, number, same]);
        case "tuple": {
          const no: Goal = { kind: "no" };
          const yes: Goal = { kind: "yes" };
          const own = this.next;
          return all([
            ...goals,
            { kind: "if", own, condition: number, thenGoal: no, elseGoal: yes },
            same,
          ]);
        }
        default:
          throw new Unsupported(`the built-in ${callee.name}`);
      }
    }
    if (callee.kind !== "variable") {
      const [[tuple = 0, index = 0], goals] = this.places([callee, argument], scope);
      return all([...goals, { kind: "item", tuple, index, result: target }]);
    }
    const meaning = scope.get(callee.name);
    if (meaning === undefined) throw new Unsupported(`the name ${callee.name}`);
    if (typeof meaning === "number") {
      const [index, goals] = this.place(argument, scope);
      return all([...goals, { kind: "item", tuple: meaning, index, result: target }]);
    }
    if (!isDefinition(meaning)) {
      if (meaning.name !== this.self.name || meaning.unsupported !== "")
        throw new Unsupported(`${meaning.name}, which uses ${meaning.unsupported}`);
      return this.call("self", this.self.arity, argument, target, scope);
    }
    if (meaning.opaque) {
      const index = this.earlier.indexOf(meaning);
      const back = this.earlier.length - 1 - index;
      return this.call(back, meaning.arity, argument, target, scope);
    }
    const [args, goals] = this.arguments(meaning.arity, argument, scope);
    const offset = this.next;
    const { goal, places } = this.copy(meaning, args, target, offset);
    this.next = places;
    return all([...goals, goal]);
  }

  private call(
    callee: "self" | number,
    arity: number,
    argument: Atom,
    target: number,
    scope: Scope,
  ): Goal {
    const [args, goals] = this.arguments(arity, argument, scope);
    // As the Machine does, compare a known result after the call.
    const result = this.fresh();
    return all([
      ...goals,
      { kind: "call", callee, args: [...args, result] },
      { kind: "same", left: target, right: result },
    ]);
  }
  private arguments(
    arity: number,
    argument: Atom,
    scope: Scope,
  ): [readonly number[], readonly Goal[]] {
    if (arity !== 1 && argument.kind === "tuple" && argument.items.length === arity)
      return this.places(argument.items, scope);
    const [place, goals] = this.place(argument, scope);
    if (arity === 1) return [[place], goals];
    const items = Array.from({ length: arity }, () => this.fresh());
    return [items, [...goals, { kind: "pack", place, items }]];
  }

  /** The body of a definition, on these places and with its own locals. */
  private copy(
    { lambda, arity, name }: Definition,
    args: readonly number[],
    target: number,
    firstFree: number,
  ): { goal: Goal; places: number } {
    const scope = scopes.get(lambda);
    if (scope === undefined) throw new Error(`No scope for ${name}`);
    const inner = new Translator({ name, arity }, this.earlier, firstFree);
    const value = inner.fresh();
    const goal = inner.body(lambda, args, value, scope);
    return {
      goal: all([goal, { kind: "same", left: target, right: value }]),
      places: inner.next,
    };
  }

  body(lambda: Lambda, args: readonly number[], result: number, scope: Scope): Goal {
    if (lambda.parameter.kind !== "name") throw new Unsupported("a pattern as parameter");
    const parameter = lambda.parameter.name;
    const [only] = args;
    if (args.length === 1 && only !== undefined)
      return this.define(lambda.body, result, bind(scope, parameter, only));
    const whole = this.fresh();
    const goal = this.define(lambda.body, result, bind(scope, parameter, whole));
    return all([{ kind: "pack", place: whole, items: args }, goal]);
  }
}
/** The scope each function is defined in, for running its body at a call. */
const scopes = new WeakMap<Lambda, Scope>();

function comparison(operator: "<" | "<=" | ">" | ">=", left: number, right: number): Goal {
  switch (operator) {
    case "<":
      return { kind: "below", left, right };
    case "<=":
      return { kind: "at most", left, right };
    case ">":
      return { kind: "below", left: right, right: left };
    case ">=":
      return { kind: "at most", left: right, right: left };
  }
}

/** How many arguments a function takes, from the tuple its parameter equals. */
function arityOf(lambda: Lambda): number {
  if (lambda.parameter.kind !== "name") throw new Unsupported("a pattern as parameter");
  const { name } = lambda.parameter;
  const { matches } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  for (const match of matches)
    if (match.kind === "equal" && match.left.kind === "variable" && match.left.name === name)
      return match.right.kind === "tuple" && match.right.items.length !== 1
        ? match.right.items.length
        : 1;
  return 1;
}

/**
 * Read a type, or the matches of a parameter, as claims about a value. This
 * covers conjunctions: `nat(n: int)<decides> := { n >= 0; n }` says that n is
 * an integer and that 0 is at most n.
 */
class Reader {
  readonly claims: Claim[] = [];
  private readonly known = new Map<string, Term>();
  private readonly scope: Scope;
  constructor(scope: Scope, known: ReadonlyMap<string, Term> = new Map()) {
    this.scope = scope;
    for (const [name, term] of known) this.known.set(name, term);
  }
  get names(): ReadonlyMap<string, Term> {
    return this.known;
  }
  value(expression: Expression): Term {
    switch (expression.kind) {
      case "variable": {
        const term = this.known.get(expression.name);
        if (term === undefined) throw new Unsupported("this type");
        return term;
      }
      case "integer":
        return { kind: "constant", value: expression.value };
      case "tuple":
        return { kind: "tuple", items: expression.items.map((item) => this.value(item)) };
      case "exists":
        this.known.delete(expression.name);
        return this.value(expression.body);
      case "sequence":
        this.value(expression.first);
        return this.value(expression.second);
      case "equal":
        return this.equal(expression.left, expression.right);
      case "arithmetic": {
        const { operator } = expression;
        const [left, right] = [this.value(expression.left), this.value(expression.right)];
        return { kind: "arithmetic", operator, left, right };
      }
      case "compare": {
        const [left, right] = [this.value(expression.left), this.value(expression.right)];
        this.claims.push(compared(expression.operator, left, right));
        return left;
      }
      case "ascription":
      case "check":
        return this.value(expression.body);
      case "apply": {
        const { callee } = expression;
        const of = this.value(expression.argument);
        if (callee.kind === "builtin") {
          if (callee.name === "int") this.claims.push({ kind: "integer", of, truth: true });
          else if (callee.name === "tuple") this.claims.push({ kind: "integer", of, truth: false });
          else if (callee.name !== "any") throw new Unsupported(`the type ${callee.name}`);
          return of;
        }
        const type = callee.kind === "variable" ? this.scope.get(callee.name) : undefined;
        if (this.known.has(callee.kind === "variable" ? callee.name : "") || type === undefined)
          throw new Unsupported("a type that is computed");
        if (typeof type === "number" || !isDefinition(type) || type.recursive)
          throw new Unsupported("this type");
        const { lambda } = type;
        const inside = scopes.get(lambda);
        if (inside === undefined || lambda.parameter.kind !== "name")
          throw new Unsupported("this type");
        const reader = new Reader(inside, new Map([[lambda.parameter.name, of]]));
        const result = reader.value(lambda.body);
        this.claims.push(...reader.claims);
        return result;
      }
      default:
        throw new Unsupported("this type");
    }
  }
  private equal(left: Atom, right: Expression): Term {
    if (left.kind === "variable" && !this.known.has(left.name)) {
      const value = this.value(right);
      this.known.set(left.name, value);
      return value;
    }
    const known = this.value(left);
    if (right.kind === "tuple") return this.split(known, right.items);
    const value = this.value(right);
    this.claims.push({ kind: "equal", left: known, right: value, truth: true });
    return known;
  }
  private split(known: Term, items: readonly Atom[]): Term {
    if (known.kind !== "tuple") {
      const length: Term = { kind: "constant", value: BigInt(items.length) };
      this.claims.push(
        { kind: "integer", of: known, truth: false },
        { kind: "equal", left: { kind: "length", of: known }, right: length, truth: true },
      );
    } else if (known.items.length !== items.length) throw new Unsupported("this parameter");
    items.forEach((item, at) => {
      const part: Term | undefined =
        known.kind === "tuple"
          ? known.items[at]
          : { kind: "part", tuple: known, index: { kind: "constant", value: BigInt(at) } };
      if (part === undefined) return;
      if (item.kind === "variable" && !this.known.has(item.name)) this.known.set(item.name, part);
      else {
        const right = this.value(item);
        this.claims.push({ kind: "equal", left: part, right, truth: true });
      }
    });
    return known;
  }
}
function compared(operator: "<" | "<=" | ">" | ">=", left: Term, right: Term): Claim {
  switch (operator) {
    case "<":
      return { kind: "at most", left: right, right: left, truth: false };
    case "<=":
      return { kind: "at most", left, right, truth: true };
    case ">":
      return { kind: "at most", left, right, truth: false };
    case ">=":
      return { kind: "at most", left: right, right: left, truth: true };
  }
}

function countOf(lambda: Lambda): Count {
  const effect = lambda.declared?.effect ?? "succeeds";
  return effect === "fails" ? "never" : effect;
}

/** Whether a goal calls the function itself. */
function callsItself(goal: Goal): boolean {
  switch (goal.kind) {
    case "call":
      return goal.callee === "self";
    case "or":
      return callsItself(goal.left) || callsItself(goal.right);
    case "and":
      return goal.goals.some(callsItself);
    case "if":
      return [goal.condition, goal.thenGoal, goal.elseGoal].some(callsItself);
    case "once":
    case "all":
      return callsItself(goal.goal);
    case "for":
      return callsItself(goal.condition) || callsItself(goal.goal);
    default:
      return false;
  }
}

/** The top-level functions of a program, oldest first. */
export function translate(source: string): readonly Translated[] {
  const translated: Translated[] = [];
  let scope: Scope = new Map();
  let rest: Expression = parse(source);
  for (;;) {
    if (rest.kind === "exists") rest = rest.body;
    if (rest.kind !== "sequence") break;
    const { first, second }: { first: Expression; second: Expression } = rest;
    rest = second;
    if (first.kind !== "equal" || first.left.kind !== "variable") continue;
    if (first.right.kind !== "lambda") continue;
    const { name } = first.left;
    const each = one(name, first.right, scope, translated.filter(isDefinition));
    translated.push(each);
    scope = bind(scope, name, each);
  }
  return translated;
}

function one(
  name: string,
  lambda: Lambda,
  outer: Scope,
  before: readonly Definition[],
): Translated {
  try {
    const arity = arityOf(lambda);
    const itself: Refused = { name, unsupported: "" };
    const scope = bind(outer, name, itself);
    scopes.set(lambda, scope);
    const earlier = before.filter(({ opaque }) => opaque);
    const args = Array.from({ length: arity }, (_, place) => place);
    const translator = new Translator({ name, arity }, earlier, arity + 1);
    const body = translator.body(lambda, args, arity, scope);
    const recursive = callsItself(body);

    if (lambda.parameter.kind !== "name") throw new Unsupported("a pattern as parameter");
    const places = args.map((place): Term => ({ kind: "place", place }));
    const [only] = places;
    const whole: Term = arity === 1 && only !== undefined ? only : { kind: "tuple", items: places };
    const reader = new Reader(scope, new Map([[lambda.parameter.name, whole]]));
    const { matches } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
    for (const match of matches) reader.value(match);
    const needs = [...reader.claims];
    let gives: readonly Claim[] = [];
    if (lambda.range !== undefined) {
      const known = new Map(reader.names);
      known.set(lambda.range.input, { kind: "place", place: arity });
      const range = new Reader(scope, known);
      range.value(lambda.range.check);
      gives = range.claims;
    }
    const opaque = recursive || lambda.range !== undefined;
    return { name, lambda, arity, recursive, opaque, body, needs, count: countOf(lambda), gives };
  } catch (error) {
    if (error instanceof Unsupported) return { name, unsupported: error.message };
    throw error;
  }
}
