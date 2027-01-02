// Translate funl functions into the core language of experiments/checked-core/worlds.
//
// The core has integers, tuples, equations, arithmetic, comparisons, choice,
// if, for, all, count checks and calls. A function is not a value there: each
// one has to be known while translating, and runs at its calls or becomes a
// relation. References are refused.
import { bodySpine, contractCall, freeVariables, subexpressions } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import type { SourceRange } from "../../src/source.ts";
import { hasLetters } from "./core.ts";
import type { Count, Goal, Origin, Term } from "./core.ts";
import { outsideBy, same } from "./claims.ts";
import { connected } from "./groups.ts";
import {
  choicesIn,
  all,
  callsIn,
  joined,
  lower,
  marked,
  move,
  placesIn,
  settledBy,
  sizeOf,
  unguarded,
} from "./loops.ts";
import { isTable } from "./tables.ts";
import type { Backwards, CallOrder, Orders, Tests } from "./loops.ts";
import {
  alike,
  argumentNames,
  askedFor,
  bind,
  closureOf,
  conditionsOf,
  matchesOf,
  moveScope,
  namesIn,
  isFunction,
  isMadeType,
  onlyTypes,
  nameIn,
  numbersOf,
  parameterName,
  scopeOf,
  scopes,
  staticOf,
  typesIn,
  valueOf,
} from "./meaning.ts";
import type {
  Assumed,
  Closure,
  Conditions,
  Definition,
  Direction,
  Lambda,
  Outside,
  Places,
  Scope,
  Static,
  Refused,
  Translated,
  Value,
} from "./meaning.ts";
import {
  nothingSaid,
  rangeOf,
  read,
  readMatches,
  readSome,
  returnsArgument,
  TooMany,
} from "./types.ts";
import type { TypeOf } from "./types.ts";
import { wholeTuple } from "./program.ts";
import { holdsChoices, isOrderless } from "./orderless.ts";
import { locating, Unsupported } from "./unsupported.ts";

export type { Definition, Translated } from "./meaning.ts";
export const isDefinition = (each: Translated): each is Definition => each.kind === "definition";

/** What is known of a place before the program runs. */
type Fixed = Static | { readonly kind: "tuple"; readonly places: readonly number[] };

/** A parameter of the function being translated that is a known function. */
interface Given {
  readonly parameter: number;
  readonly value: Static;
  /** What its type makes of it: a function that also checks each call. */
  readonly wrapper?: Lambda;
}
/** A function to be run apart for the functions that it is given. */
interface WithFunctions {
  readonly kind: "given";
  readonly name: string;
  readonly of: Definition;
  readonly given: ReadonlyMap<number, Static>;
  readonly captured: number;
}
/**
 * A function that is made while another one runs, and calls itself: a local
 * one, or `list[int]` where `list(t)` gives a function. In its scope are its
 * own places: those after its arguments are the values that it mentions.
 */
interface Made {
  readonly kind: "made";
  readonly name: string;
  /** The function that it is written in. */
  readonly of: string;
  readonly closure: Closure;
  readonly captured: number;
}
type Wanted = WithFunctions | Made;
/** A function is called with nothing known, where no promise says anything, so it has to be run. */
class NothingKnown extends Error {
  readonly callee: string;
  constructor(callee: string) {
    super(`${callee} is called with nothing known`);
    this.callee = callee;
  }
}
/** In a longer tuple, a search stays a search. The checker tells apart as many items. */
const mostRows = 40;
/** A list of lists of lists is as deep as types are run. */
const mostWithin = 3;
/** A function turned out to call itself, so it has to be a relation. */
class CallsItself extends Error {
  readonly lambda: Lambda;
  constructor(lambda: Lambda) {
    super("A function that calls itself is run at a call.");
    this.lambda = lambda;
  }
}

/** No fault: such a function is checked at each call. */
export const givesFunction = "it gives a function, which is checked where it is used";

const yes: Goal = { kind: "yes" };
const no: Goal = { kind: "no" };

/**
 * A loop over a tuple that is only a test, as in `for (e: es) { e[0] < 5 }; …`. Nobody uses what it
 * gives, so it may as well give the items. What a test says of each item is then known of the tuple.
 */
function givingItems(expression: Expression): Expression {
  if (expression.kind !== "for" || expression.input !== undefined) return expression;
  const items = wholeTuple(expression.condition);
  if (items === null) return expression;
  // `for (e: es) { test[e] }` gives them already, as a test gives back its argument.
  const { body } = expression;
  const tested = body.kind === "apply" ? body.argument : null;
  if (tested?.kind === "variable" && tested.name === items.name) return expression;
  const item: Expression = { kind: "variable", name: items.name };
  return { ...expression, body: { kind: "sequence", first: body, second: item } };
}

class Translator {
  private next: number;
  private fixed: ReadonlyMap<number, Fixed> = new Map();
  /** Functions whose bodies are being run at a call, to stop a cycle. */
  private running: readonly Closure[] = [];
  /** How many levels of calls are still run that would be taken by their promise. */
  private levels: number;
  /** The function's own parameters that are functions. */
  private readonly parameters: readonly Given[];
  /** Inputs that every call of the function itself passes on. */
  private readonly captured: readonly number[];
  private readonly name: string;
  private readonly context: Context;
  constructor(
    name: string,
    firstFree: number,
    parameters: readonly Given[],
    captured: readonly number[],
    context: Context,
  ) {
    this.name = name;
    this.next = firstFree;
    this.parameters = parameters;
    this.captured = captured;
    this.context = context;
    this.levels = context.callsRun;
    for (const { parameter, value } of parameters) this.fix(parameter, value);
  }

  private fresh(): number {
    const place = this.next++;
    // Places are used again after a part that is translated twice.
    this.unused.delete(place);
    this.settled.delete(place);
    return place;
  }
  /** Every place that was a function, or had one in it, at some time. */
  private readonly functions = new Set<number>();
  private fix(place: number, value: Fixed): Goal {
    if (value.kind === "tuple" && value.places.some((item) => this.contains(item, place)))
      throw new Unsupported("a tuple that contains itself");
    this.fixed = new Map(this.fixed).set(place, value);
    if (this.hasFunction(place)) this.functions.add(place);
    return yes;
  }
  private contains(place: number, wanted: number): boolean {
    if (place === wanted) return true;
    const known = this.fixed.get(place);
    return known?.kind === "tuple" && known.places.some((item) => this.contains(item, wanted));
  }
  /** Whether the place holds a function, or a tuple with one inside. */
  hasFunction(place: number): boolean {
    const known = this.fixed.get(place);
    if (known === undefined) return false;
    return known.kind !== "tuple" || known.places.some((item) => this.hasFunction(item));
  }
  /** Places of results that nobody uses. */
  private readonly unused = new Set<number>();
  private ignored(): number {
    const place = this.fresh();
    this.unused.add(place);
    return place;
  }
  /** Places that surely have a value here, as a condition before this has ended. */
  private readonly settled = new Set<number>();
  /**
   * A condition ends with nothing waiting, and in the core each step waits that mentions a place without a
   * value. So in what runs after it, all that its steps mention has one. That goes for a function that is
   * run inside it too. Of a relation that it calls, a choice or an inner condition it isn't known.
   */
  private afterCondition<Result>(condition: Goal, part: () => Result): Result {
    const added = settledBy(condition).filter((place) => !this.settled.has(place));
    for (const place of added) this.settled.add(place);
    const result = part();
    for (const place of added) this.settled.delete(place);
    return result;
  }
  /**
   * What `left <= right` gives is left, but only once both have a value. In `u: int; 3 = (u <= 4)` the
   * equation waits for the comparison, and that for u, so it gives u no value. That is how the core
   * adds, so this is `left + 0 * right`.
   */
  private comparedValue(
    atoms: { readonly left: Atom; readonly right: Atom },
    left: number,
    right: number,
    result: number,
  ): readonly Goal[] {
    if (this.unused.has(result)) return [];
    const hasValue = (atom: Atom, place: number) =>
      atom.kind === "integer" || this.settled.has(place);
    if (hasValue(atoms.left, left) && hasValue(atoms.right, right))
      return [this.same(result, left)];
    const [zero, nothing] = [this.fresh(), this.fresh()];
    return [
      { kind: "literal", place: zero, value: 0n },
      { kind: "arithmetic", operator: "*", left: zero, right, result: nothing },
      { kind: "arithmetic", operator: "+", left, right: nothing, result },
    ];
  }
  /** Names that `exists` has made and nothing has mentioned so far. */
  private readonly untouched = new Set<number>();
  /** Whether the value is any integer still, as that of `i: int`, which is `i = int[i']`. */
  private isOpen(expression: Expression, scope: Scope): boolean {
    switch (expression.kind) {
      case "variable": {
        const meaning = scope.get(expression.name);
        return typeof meaning === "number" && this.untouched.has(meaning);
      }
      case "apply":
        return (
          expression.callee.kind === "builtin" &&
          expression.callee.name === "int" &&
          this.isOpen(expression.argument, scope)
        );
      case "equal":
        return this.isOpen(expression.left, scope) && this.isOpen(expression.right, scope);
      default:
        return false;
    }
  }
  /** Whether this is a part that may have several answers, as the condition of an `if`. */
  private mayHaveMany = false;
  private many<Result>(part: () => Result): Result {
    const before = this.mayHaveMany;
    this.mayHaveMany = true;
    const result = part();
    this.mayHaveMany = before;
    return result;
  }
  /** Translate a part that may not run, or may run more than once. */
  private aside<Result>(part: () => Result): Result {
    const { fixed: before, next } = this;
    const result = part();
    for (const [place, value] of this.fixed)
      if (place < next && before.get(place) !== value && this.hasFunction(place))
        throw new Unsupported("a function chosen while the program runs");
    this.fixed = before;
    return result;
  }

  /**
   * After a search only its result has a value, and not the places of the result's
   * items. Functions in a tuple are known by these places, so they stay.
   */
  private forgetItems(before: ReadonlyMap<number, Fixed>): void {
    this.fixed = new Map(
      [...this.fixed].filter(
        ([place, value]) =>
          value.kind !== "tuple" || before.get(place) === value || this.hasFunction(place),
      ),
    );
  }

  /** The place of an atom's value, and the goals that compute it. */
  private place(atom: Expression, scope: Scope): [number, readonly Goal[]] {
    if (atom.kind === "variable") {
      const meaning = scope.get(atom.name);
      if (typeof meaning === "number") {
        this.untouched.delete(meaning);
        return [meaning, []];
      }
    }
    const place = this.fresh();
    return [place, [this.define(atom, place, scope)]];
  }
  private places(atoms: readonly Expression[], scope: Scope): [readonly number[], readonly Goal[]] {
    const found = atoms.map((atom) => this.place(atom, scope));
    return [found.map(([place]) => place), found.flatMap(([, goals]) => goals)];
  }
  /** Two operands, which have to be data. */
  private operands(
    { left, right }: { readonly left: Atom; readonly right: Atom },
    scope: Scope,
  ): { left: number; right: number; goals: readonly Goal[] } {
    const [first, before] = this.place(left, scope);
    const [second, after] = this.place(right, scope);
    if (this.hasFunction(first) || this.hasFunction(second))
      throw new Unsupported("an operator on a function");
    return { left: first, right: second, goals: [...before, ...after] };
  }
  /** Names that a condition declares are in scope in what follows it. */
  private condition(condition: Expression, scope: Scope): [Goal, Scope] {
    if (condition.kind === "exists")
      return this.condition(condition.body, bind(scope, condition.name, this.fresh()));
    if (condition.kind === "sequence") {
      const first = this.define(condition.first, this.ignored(), scope);
      const [second, inside] = this.condition(condition.second, scope);
      return [all([first, second]), inside];
    }
    return [this.define(condition, this.ignored(), scope), scope];
  }

  private same(left: number, right: number): Goal {
    if (left === right) return yes;
    const [first, second] = [this.fixed.get(left), this.fixed.get(right)];
    // Tuples whose items are known apart are compared item by item, so that an
    // unknown item on either side gets its value: (a, 2) = (1, b).
    if (first?.kind === "tuple" && second?.kind === "tuple") return this.pack(left, second.places);
    if (!this.hasFunction(left) && !this.hasFunction(right)) {
      if (first === undefined && second !== undefined) this.fix(left, second);
      return { kind: "same", left, right };
    }
    if (first === undefined && second !== undefined) return this.fix(left, second);
    if (second === undefined && first !== undefined) return this.fix(right, first);
    if (first?.kind === "tuple") return this.pack(right, first.places);
    if (first === second) return yes;
    throw new Unsupported("a comparison of functions");
  }
  private pack(place: number, items: readonly number[]): Goal {
    const known = this.fixed.get(place);
    if (known === undefined) {
      this.fix(place, { kind: "tuple", places: items });
      return this.hasFunction(place) ? yes : { kind: "pack", place, items };
    }
    if (known.kind !== "tuple" || known.places.length !== items.length) return no;
    return all(known.places.map((item, at) => this.same(items[at] ?? item, item)));
  }

  /** The calls whose bodies are being run, and where they were made. */
  private calls: Origin = [];
  /** The goal that makes `target` the value of the expression. */
  define(expression: Expression, target: number, scope: Scope): Goal {
    const { source } = expression;
    const goal = locating(source, () => this.translated(expression, target, scope));
    return source === undefined ? goal : marked(goal, [...this.calls, source]);
  }
  private translated(expression: Expression, target: number, scope: Scope): Goal {
    switch (expression.kind) {
      case "variable": {
        const meaning = scope.get(expression.name);
        if (meaning === undefined) throw new Unsupported(`the name ${expression.name}`);
        if (typeof meaning === "number") {
          this.untouched.delete(meaning);
          return this.same(target, meaning);
        }
        if (meaning.kind === "constant") return this.define(meaning.value, target, meaning.scope);
        if (meaning.kind === "outside") return this.outside(meaning, target);
        if (meaning.kind === "value") throw new Error("A value that is only in claims.");
        return this.function(target, meaning);
      }
      case "lambda":
        return this.function(target, { kind: "closure", lambda: expression, scope });
      case "builtin":
        return this.function(
          target,
          staticOf(expression, scope) ?? { kind: "builtin", name: expression.name },
        );
      case "integer":
        if (this.hasFunction(target)) return no;
        return { kind: "literal", place: target, value: expression.value };
      case "tuple": {
        const [items, goals] = this.places(expression.items, scope);
        return all([...goals, this.pack(target, items)]);
      }
      case "exists": {
        const own = this.fresh();
        this.untouched.add(own);
        return this.define(expression.body, target, bind(scope, expression.name, own));
      }
      case "sequence":
        return all([
          this.define(givingItems(expression.first), this.ignored(), scope),
          this.define(expression.second, target, scope),
        ]);
      case "equal": {
        const isOpen = this.isOpen(expression, scope);
        const [left, goals] = this.place(expression.left, scope);
        const right = this.define(expression.right, left, scope);
        if (isOpen) this.untouched.add(left);
        return all([...goals, right, this.same(target, left)]);
      }
      case "choice":
        return {
          kind: "or",
          left: this.aside(() => this.define(expression.left, target, scope)),
          right: this.aside(() => this.define(expression.right, target, scope)),
        };
      case "fail":
        return no;
      case "arithmetic": {
        const { left, right, goals } = this.operands(expression, scope);
        const { operator } = expression;
        return all([...goals, { kind: "arithmetic", operator, left, right, result: target }]);
      }
      case "compare": {
        const { left, right, goals } = this.operands(expression, scope);
        return all([
          ...goals,
          comparison(expression.operator, left, right),
          ...this.comparedValue(expression, left, right, target),
        ]);
      }
      case "if": {
        const own = this.next;
        return this.aside(() => {
          const { fixed } = this;
          const [condition, inside] = this.many(() => this.condition(expression.condition, scope));
          const thenGoal = this.afterCondition(condition, () =>
            this.aside(() => this.define(expression.thenBody, target, inside)),
          );
          // The condition says nothing where it fails.
          this.fixed = fixed;
          const elseGoal = this.aside(() => this.define(expression.elseBody, target, scope));
          return { kind: "if", own, condition, thenGoal, elseGoal };
        });
      }
      case "check": {
        if (expression.effect !== "succeeds" && expression.effect !== "decides")
          throw new Unsupported(`check<${expression.effect}>`);
        // The count of a call to a known function is checked by running it.
        const own = this.fresh();
        const goal = this.define(expression.body, own, scope);
        const mayFail = expression.effect === "decides";
        return all([{ kind: "once", mayFail, own, goal }, this.same(target, own)]);
      }
      case "one": {
        const own = this.fresh();
        const { fixed } = this;
        const condition = this.many(() => this.define(expression.body, own, scope));
        this.forgetItems(fixed);
        return { kind: "if", own, condition, thenGoal: this.same(target, own), elseGoal: no };
      }
      case "all": {
        const own = this.fresh();
        const goal = this.aside(() =>
          this.collected(
            own,
            this.many(() => this.define(expression.body, own, scope)),
          ),
        );
        return { kind: "all", own, goal, item: own, whole: target };
      }
      case "for": {
        const own = this.next;
        const { input } = expression;
        const [whole, goals] =
          input === undefined ? [target, []] : this.place(input.argument, scope);
        const loop = this.aside((): Goal => {
          const [condition, inside] = this.many(() => this.condition(expression.condition, scope));
          const item = this.fresh();
          // Matched against a value, each round gives one item of it.
          const goal = this.afterCondition(condition, () =>
            input === undefined
              ? this.define(expression.body, item, inside)
              : this.define(expression.body, this.fresh(), bind(inside, input.item, item)),
          );
          return { kind: "for", own, condition, goal: this.collected(item, goal), item, whole };
        });
        return input === undefined ? loop : all([...goals, loop, this.same(target, whole)]);
      }
      case "ascription":
        // A run computes the value and checks it; both are in the body.
        return this.define(expression.body, target, scope);
      case "ofType":
        return this.apply(expression.type, expression.value, target, scope, expression.source);
      case "apply":
        return this.apply(expression.callee, expression.argument, target, scope, expression.source);
      case "char":
        if (this.hasFunction(target)) return no;
        return { kind: "letter", place: target, letter: { letter: expression.value } };
      case "current":
      case "var":
      case "set":
        throw new Unsupported("references");
    }
  }
  /** The body of the function being translated, on its own places. */
  whole(lambda: Lambda, args: readonly number[], result: number, scope: Scope): Goal {
    const [only] = args;
    const argument = args.length === 1 && only !== undefined ? only : this.fresh();
    const pack = args.length === 1 ? yes : this.pack(argument, args);
    const inside = bind(scope, parameterName(lambda), argument);
    const goal = all([pack, this.define(lambda.body, result, inside)]);
    // No goal is about a function. A place in one that was also taken for a
    // function may hold data, and then those two have to be compared.
    const given = this.parameters.map(({ parameter }) => parameter);
    const data = [...placesIn(goal), ...args.filter((at) => !given.includes(at)), ...this.captured];
    if (data.some((at) => this.functions.has(at)))
      throw new Unsupported("a function compared with data");
    return goal;
  }
  private function(target: number, known: Static): Goal {
    const before = this.fixed.get(target);
    if (before === undefined) return this.fix(target, known);
    if (before === known) return yes;
    throw new Unsupported("a comparison of functions");
  }
  /** Put a tuple from outside together again. */
  private outside({ items }: Outside, target: number): Goal {
    const goals: Goal[] = [];
    const places = items.map((item) => {
      if (typeof item === "number") return item;
      const own = this.fresh();
      goals.push(item.kind === "outside" ? this.outside(item, own) : this.function(own, item));
      return own;
    });
    return all([...goals, this.pack(target, places)]);
  }
  private collected(item: number, goal: Goal): Goal {
    if (this.hasFunction(item)) throw new Unsupported("a tuple of functions from a loop");
    return goal;
  }

  private apply(
    callee: Atom,
    argument: Atom,
    target: number,
    scope: Scope,
    source: SourceRange | undefined,
  ): Goal {
    const [called, before] = this.place(callee, scope);
    const isOpen = this.isOpen(argument, scope);
    const [given, after] = this.place(argument, scope);
    const goals = [...before, ...after];
    const known = this.fixed.get(called);
    if (known === undefined || known.kind === "tuple")
      return all([
        ...goals,
        (isOpen ? this.searched(called, given, target) : null) ??
          this.item(called, argument, given, target),
      ]);
    if (known.kind === "builtin") return all([...goals, this.builtin(known.name, given, target)]);
    if (known.kind === "assumed") {
      const { name, arity } = known;
      return all([...goals, this.call(name, arity, [], given, target)]);
    }
    const isOwn = known.kind === "self" && known.name === this.name;
    if (known.kind === "self" && (isOwn || this.context.isRelation(known.name))) {
      const arity = argumentNames(known.lambda).length;
      const [parameters, captured] = isOwn ? [this.parameters, this.captured] : [[], []];
      return all([...goals, this.call(known.name, arity, parameters, given, target, captured)]);
    }
    const isCalled =
      known.kind === "definition" &&
      !this.context.runAnyway.has(known.name) &&
      (this.isPromised(known, given) || this.context.asTypes.has(known.name));
    if (isCalled && known.assumed.length === 0)
      return all([...goals, this.call(known.name, known.arity, [], given, target)]);
    // A function that has no relation, as its group was refused, runs here.
    const closure =
      known.kind === "self"
        ? { lambda: known.lambda, scope: scopeOf(known.lambda) }
        : closureOf(known);
    if (closure === null && known.kind === "definition")
      return all([...goals, this.callSpecial(known, given, target)]);
    if (closure === null) throw new Unsupported("this use of a function as an argument");
    if (this.context.callsItself.has(closure.lambda) || this.isMadeType(closure))
      return all([...goals, this.callMade(closure, given, target)]);
    const { calls, levels } = this;
    this.calls = source === undefined ? calls : [...calls, source];
    // It is run at least as deep as it had to be where it was proved.
    if (known.kind === "definition" && known.opaque)
      this.levels = Math.max(levels - 1, callsRun.get(known.lambda) ?? 0);
    const body = this.runBody(closure, given, target);
    this.calls = calls;
    this.levels = levels;
    return all([...goals, body]);
  }

  /**
   * Whether a call of a function is taken by what is promised of it. Nothing is
   * promised for a function as argument, so such a call is run if that is possible.
   */
  private isPromised({ name, opaque, recursive }: Definition, argument: number): boolean {
    const isRun = this.levels > 0 || this.context.usedByTypes.has(name);
    return opaque && (recursive || (!isRun && !this.hasFunction(argument)));
  }

  /** Run a function's body here, on a place that holds its argument. */
  private runBody(closure: Closure, argument: number, target: number): Goal {
    const { lambda, scope } = closure;
    const before = this.running;
    // `list(list(int))` runs the same text for another type, which ends.
    const again = before.filter((each) => each.lambda === lambda);
    const isAnother = ({ scope: other }: Closure): boolean =>
      returnsArgument(lambda) &&
      !alike({ kind: "closure", lambda, scope: other }, { kind: "closure", lambda, scope });
    if (again.length >= mostWithin || !again.every(isAnother)) throw new CallsItself(lambda);
    this.running = [...before, closure];
    const value = this.fresh();
    const goal = this.define(lambda.body, value, bind(scope, parameterName(lambda), argument));
    this.running = before;
    return all([{ kind: "called" }, goal, this.same(target, value)]);
  }

  private item(tuple: number, argument: Atom, index: number, target: number): Goal {
    if (!this.hasFunction(tuple)) return { kind: "item", tuple, index, result: target };
    const known = this.fixed.get(tuple);
    if (known?.kind !== "tuple" || argument.kind !== "integer")
      throw new Unsupported("a search through functions");
    const found = known.places[Number(argument.value)];
    // The Machine does not look into this either.
    return found === undefined ? no : all([{ kind: "called" }, this.same(target, found)]);
  }

  /**
   * A search through a tuple that is written out, as `digits[i] = c` for an i that has no value yet.
   * Where one answer is expected, the checker has to see that no two items fit. It compares the sides
   * of a choice, but not two rounds of a search, so the search is written as a choice here.
   */
  private searched(tuple: number, index: number, target: number): Goal | null {
    const known = this.fixed.get(tuple);
    if (known?.kind !== "tuple" || this.mayHaveMany || this.hasFunction(tuple)) return null;
    if (known.places.length > mostRows) return null;
    // With no item this is still a choice: the Machine waits with it until it may choose.
    if (known.places.length === 0) return { kind: "or", left: no, right: no };
    return known.places
      .map((item, at) =>
        this.aside(() =>
          all([{ kind: "literal", place: index, value: BigInt(at) }, this.same(target, item)]),
        ),
      )
      .reduceRight<Goal>((right, left) => ({ kind: "or", left, right }), no);
  }

  private builtin(name: string, place: number, target: number): Goal {
    const known = this.fixed.get(place);
    const isFunction = known !== undefined && known.kind !== "tuple";
    const number: Goal = { kind: "number", place };
    switch (name) {
      case "any":
        return this.same(target, place);
      case "int":
        return this.hasFunction(place) ? no : all([number, this.same(target, place)]);
      case "char":
        return this.hasFunction(place)
          ? no
          : all([{ kind: "character", place }, this.same(target, place)]);
      case "tuple": {
        if (isFunction) return no;
        const same = this.same(target, place);
        if (known !== undefined) return same;
        const own = this.next;
        const unless = (condition: Goal): Goal => ({
          kind: "if",
          own,
          condition,
          thenGoal: no,
          elseGoal: yes,
          isTest: true,
        });
        // What is no integer may be a character.
        const others = hasLetters() ? [unless({ kind: "character", place })] : [];
        return all([unless(number), ...others, same]);
      }
      case "type":
        // Only a function is a type, and not one that iterates.
        return isFunction && !iterates(known) ? this.same(target, place) : no;
      default:
        throw new Unsupported(`the built-in ${name}`);
    }
  }

  /** Call a recursive function that is given functions. */
  private callSpecial(known: Definition, argument: number, target: number): Goal {
    const fixed = this.fixed.get(argument);
    const args =
      known.arity === 1 ? [argument] : fixed?.kind === "tuple" ? fixed.places : undefined;
    if (args?.length !== known.arity)
      throw new Unsupported("a tuple with functions passed to a recursive function");
    const { captured, places } = this.capturing(known.arity);
    const given = new Map<number, Static>();
    for (const { parameter } of known.assumed) {
      const place = args[parameter];
      const value = place === undefined ? undefined : this.fixed.get(place);
      if (value === undefined || value.kind === "tuple")
        throw new Unsupported("an unknown function passed to a recursive function");
      if (value.kind === "assumed")
        throw new Unsupported("a parameter passed to another recursive function");
      const isMoved = value.kind === "closure";
      given.set(parameter, isMoved ? { ...value, scope: moveScope(value, places) } : value);
    }
    const name = this.context.withFunctions(known, given, captured.length);
    const parameters = known.assumed.flatMap(({ parameter }): readonly Given[] => {
      const value = this.fixed.get(args[parameter] ?? -1);
      return value === undefined || value.kind === "tuple" ? [] : [{ parameter, value }];
    });
    return this.call(name, known.arity, parameters, argument, target, captured);
  }
  /** Call a function that is made here and calls itself. */
  /** Whether what is claimed speaks of this function, as `list[nat]`, by its name as a type. */
  private isMadeType(closure: Closure): boolean {
    if (!returnsArgument(closure.lambda)) return false;
    const { places } = this.capturing(argumentNames(closure.lambda).length);
    const { lambda } = closure;
    const name = this.context.madeBefore({ lambda, scope: moveScope(closure, places) });
    const { asTypes, runAnyway } = this.context;
    return name !== null && asTypes.has(name) && !runAnyway.has(name);
  }
  private callMade(closure: Closure, argument: number, target: number): Goal {
    const arity = argumentNames(closure.lambda).length;
    const { captured, places } = this.capturing(arity);
    const { lambda } = closure;
    const moved = { lambda, scope: moveScope(closure, places) };
    const name = this.context.made(moved, captured.length);
    // Where the relation has no answer for a tuple, the function gets stuck.
    // So say here that these are integers: that then has to be proved.
    const numbers = numbersOf(moved).flatMap((at) => captured[at - arity] ?? []);
    return all([
      // Only integers can be compared: `n + n` would let a tuple through.
      ...numbers.map((place): Goal => ({ kind: "at most", left: place, right: place })),
      this.call(name, arity, [], argument, target, captured),
    ]);
  }
  /** Collects the places that a function uses, which come after its arguments. */
  private capturing(arity: number): { captured: readonly number[]; places: Places } {
    const captured: number[] = [];
    const to = (place: number): number => {
      if (!captured.includes(place)) captured.push(place);
      return arity + captured.indexOf(place);
    };
    const at = (place: number): Static | readonly number[] | null => {
      const known = this.fixed.get(place);
      return known?.kind === "tuple" ? known.places : (known ?? null);
    };
    const value = (): never => {
      throw new Error("A value that is only in claims.");
    };
    return { captured, places: { at, to, value } };
  }

  /**
   * Call a relation. `functions` are the parameters that it has already, and
   * `captured` what it needs besides its arguments.
   */
  private call(
    callee: string,
    arity: number,
    functions: readonly Given[],
    argument: number,
    target: number,
    captured: readonly number[] = [],
  ): Goal {
    const goals: Goal[] = [];
    let args: readonly number[] = [argument];
    if (arity !== 1) {
      const known = this.fixed.get(argument);
      if (known?.kind === "tuple") {
        if (known.places.length !== arity) return no;
        args = known.places;
      } else {
        args = Array.from({ length: arity }, () => this.fresh());
        goals.push({ kind: "pack", place: argument, items: args });
      }
    }
    args = args.map((place, at) => {
      if (!this.hasFunction(place)) return place;
      // The function goes along unchanged, so any value can stand for it.
      const own = functions.find(({ parameter }) => parameter === at);
      if (own === undefined || !this.stillThe(own, place))
        throw new Unsupported("this use of a function as an argument");
      const stand = this.fresh();
      goals.push({ kind: "literal", place: stand, value: 0n });
      return stand;
    });
    // As the Machine does, compare a known result after the call.
    const result = this.fresh();
    goals.push({ kind: "call", callee, args: [...args, ...captured, result] });
    return all([...goals, this.same(target, result)]);
  }
  /** Whether a place holds the parameter, as given or as its type wraps it. */
  private stillThe(parameter: Given, place: number): boolean {
    const known = this.fixed.get(place);
    if (known === parameter.value) return true;
    return known?.kind === "closure" && known.lambda === parameter.wrapper;
  }
}

function iterates(known: Static): boolean {
  switch (known.kind) {
    case "closure":
    case "definition":
    case "refused":
      return known.lambda.declared?.effect === "iterates";
    default:
      return false;
  }
}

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

/** Whether this is written as `type{…}`. The parser names the parameter of that, as no program can. */
const isTypeTerm = ({ parameter }: Lambda): boolean =>
  parameter.kind === "name" && parameter.name.startsWith("'u");
const countOf = (lambda: Lambda): Count => {
  const { declared } = lambda;
  // It declares nothing, and everybody knows that it may refuse a value.
  if (declared === undefined && isTypeTerm(lambda)) return "decides";
  const effect = declared?.effect ?? "succeeds";
  return effect === "fails" ? "never" : effect;
};
const place = (at: number): Term => ({ kind: "place", place: at });
const wholeOf = (arity: number): Term => {
  const items = Array.from({ length: arity }, (_, at) => place(at));
  const [only] = items;
  return arity === 1 && only !== undefined ? only : { kind: "tuple", items };
};

/** Each is proved apart. */
const mostReadings = 8;
/** What the matches of a parameter accept, and what they name. */
function acceptedBy(
  lambda: Lambda,
  scope: Scope,
  arity: number,
  functions: ReadonlyMap<string, Term>,
  typeOf: TypeOf,
  readAll = readMatches,
) {
  // Values from outside the function are places in its scope.
  const outer = [...scope].flatMap(([name, meaning]) => {
    const value = valueOf(meaning);
    return value === null ? [] : [[name, value.term] as const];
  });
  const { names: declared } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  if (outer.some(([name]) => declared.includes(name)))
    throw new Unsupported("an outer name that a parameter declares again");
  const known = new Map([...outer, ...functions, [parameterName(lambda), wholeOf(arity)]]);
  const matches = matchesOf(lambda).filter(
    (match) =>
      match.kind !== "equal" || match.left.kind !== "variable" || !functions.has(match.left.name),
  );
  const inside = new Map([...scope].filter(([name]) => !declared.includes(name)));
  const start = nothingSaid(known, typeOf, [...functions.values()]);
  const readApart = () => {
    try {
      return readAll(matches, inside, start);
    } catch (error) {
      if (error instanceof TooMany) return null;
      throw error;
    }
  };
  const readWhole = () => readAll(matches, inside, { ...start, single: true });
  const apart = readApart();
  // A type with alternatives is taken as a whole, as in a declared range: then
  // the one says of a value just what the other does. Two parameters with four
  // alternatives each would have sixteen together, and what they reject far more.
  const whole = apart === null || apart.length > 1 ? readWhole() : apart;
  const readings = apart === null || whole.length < apart.length ? whole : apart;
  if (readings.length > mostReadings)
    throw new Unsupported("this many alternatives in a parameter");
  return readings;
}

/**
 * The same where some condition can't be read, as `n <= length[xs]`. All of
 * them together are then a type that the arguments have to be accepted by.
 */
function askedBy(
  { name, lambda }: Function,
  scope: Scope,
  arity: number,
  { functions, typeOf }: Context,
): ReturnType<typeof acceptedBy> {
  const none = new Map<string, Term>();
  try {
    return acceptedBy(lambda, scope, arity, none, typeOf);
  } catch (error) {
    if (!(error instanceof Unsupported)) throw error;
    const asked = conditionsOf(name, lambda);
    const usesItself = functions.some((each) => freeVariables(asked).has(each.name));
    const type = usesItself ? null : typeOf({ lambda: asked, scope }, 0);
    if (type === null || type.captured.length > 0) throw error;
    const claim = { kind: "accepted", by: type.by, args: [wholeOf(arity)], truth: true } as const;
    return clearlyAskedBy(lambda, scope, typeOf).map((reading) => ({
      ...reading,
      claims: [...reading.claims, claim],
    }));
  }
}

/** What can be read of the parameters' types, leaving out what can't be. */
const clearlyAskedBy = (lambda: Lambda, scope: Scope, typeOf: TypeOf) =>
  acceptedBy(lambda, scope, argumentNames(lambda).length, new Map(), typeOf, readSome);

/** The parameters that are functions, by the type they are matched with. */
const anyFunction = (name: string, parameter: number): Assumed => ({
  kind: "assumed",
  name,
  parameter,
  arity: 1,
  accepts: [[]],
  count: "decides",
  gives: [[]],
});
/** What `type` makes of a function, if it is a function type or a name for one. */
function asFunctionType(type: Expression, scope: Scope, given: Assumed) {
  const argument = wrappedBy(type);
  const found = argument === null ? null : staticOf(type, bind(scope, argument, given));
  return found?.kind === "closure" && found.lambda.declared?.contract === true ? found : null;
}
/** Whether a declared range is a function type. The function that is given is checked where it is used. */
const hasFunctionRange = ({ range }: Lambda, scope: Scope): boolean =>
  range !== undefined && asFunctionType(range.check, scope, anyFunction("the result", 0)) !== null;
function functionParameters(
  name: string,
  lambda: Lambda,
  scope: Scope,
  typeOf: TypeOf,
): { assumed: readonly Assumed[]; names: ReadonlyMap<string, Term> } {
  const assumed: Assumed[] = [];
  const names = new Map<string, Term>();
  argumentNames(lambda).forEach((argument, parameter) => {
    if (argument === null) return;
    for (const match of matchesOf(lambda)) {
      if (match.kind !== "equal" || match.left.kind !== "variable") continue;
      const { right } = match;
      if (wrappedBy(right) !== argument) continue;
      const own = `${name}.${match.left.name}`;
      const plain = anyFunction(own, parameter);
      const type = right.kind === "apply" ? staticOf(right.callee, scope) : null;
      const found = asFunctionType(right, scope, plain);
      if (type?.kind === "builtin" && type.name === "type") assumed.push(plain);
      else if (found !== null) assumed.push(fromContract(plain, found, typeOf));
      else continue;
      names.set(argument, place(parameter)).set(match.left.name, place(parameter));
      return;
    }
  });
  return { assumed, names };
}
const givenOf = (assumed: readonly Assumed[]): readonly Given[] =>
  assumed.map((value) => ({
    parameter: value.parameter,
    value,
    ...(value.wrapper === undefined ? {} : { wrapper: value.wrapper }),
  }));
/** The argument that a match wraps: `t[f]`, or `(x: int) => f[x]`. */
function wrappedBy(match: Expression): string | null {
  if (match.kind === "apply" && match.argument.kind === "variable") return match.argument.name;
  const wrapped = match.kind === "lambda" ? contractCall(match)?.wrapped : undefined;
  return wrapped?.kind === "variable" ? wrapped.name : null;
}
/** What `type{(:int) => :int}` says of a function. */
function fromContract(
  plain: Assumed,
  { lambda: wrapper, scope }: Closure,
  typeOf: TypeOf,
): Assumed {
  const arity = argumentNames(wrapper).length;
  const readings = acceptedBy(wrapper, scope, arity, new Map(), typeOf);
  const range = contractCall(wrapper);
  const [only] = readings;
  let gives: Assumed["gives"] = [[]];
  if (range !== null && only !== undefined) {
    const known = new Map(only.known).set(range.input, place(arity));
    gives = read(range.check, scope, nothingSaid(known, typeOf)).map(({ claims }) => claims);
  }
  const accepts = readings.map(({ claims }) => claims);
  return { ...plain, arity, accepts, count: countOf(wrapper), gives, wrapper };
}

/** Added to the name of a function after a `var`, if another one before it has the same. */
export const afterVar = " (after a var)";
/** The name of what a program does after its definitions. */
export const mainName = "(program)";
/** A top-level match of a name that nothing before it matches. */
interface Definer {
  readonly name: string;
  readonly value: Expression;
  /** Its number among the statements of the program. */
  readonly at: number;
}
/** Something else than was read of a type, to test that nothing relies on it. */
export type Misread = (accepts: Conditions, arity: number) => Conditions;
/**
 * The top-level functions of a program, in groups that call each other, each
 * after those it uses. The program itself comes last, as a function that
 * ignores its argument.
 */
export function translate(
  program: Expression,
  misread: Misread = (accepts) => accepts,
): readonly (readonly Translated[])[] {
  const names: string[] = [];
  const statements: Expression[] = [];
  let rest: Expression = program;
  for (;;) {
    while (rest.kind === "exists") {
      names.push(rest.name);
      rest = rest.body;
    }
    if (rest.kind !== "sequence") break;
    statements.push(rest.first);
    rest = rest.second;
  }
  // A program may end with a definition, whose value is the function.
  const last = rest;
  const endsWithDefinition =
    last.kind === "equal" && last.left.kind === "variable" && last.right.kind === "lambda";
  if (last.kind === "equal" && endsWithDefinition) {
    statements.push(last);
    rest = last.left;
  }
  // A second match of a name is a test, not a definition.
  const definers = new Map<string, Definer>();
  for (const [at, statement] of statements.entries())
    if (statement.kind === "equal" && statement.left.kind === "variable") {
      const { name } = statement.left;
      if (!definers.has(name)) definers.set(name, { name, value: statement.right, at });
    }

  const groups: (readonly Translated[])[] = [];
  const written = [...definers.values()].flatMap(({ name, value }) =>
    value.kind === "lambda" ? [{ name, lambda: value }] : [],
  );
  const versions: Versions = {
    wanted: [],
    written,
    misread,
    usedByTypes: (functions) => inTypes(functions, definers),
  };
  const defined = new Set<number>();
  const usedInFunctions = new Set(written.flatMap(({ lambda }) => [...freeVariables(lambda)]));
  // A set also goes through what is added to it on the way.
  for (const name of usedInFunctions) {
    const value = definers.get(name)?.value;
    if (value !== undefined) for (const each of freeVariables(value)) usedInFunctions.add(each);
  }
  let scope: Scope = new Map();
  for (const group of groupsOf(definers)) {
    const lambdas = group.flatMap(({ name, value }) =>
      value.kind === "lambda" ? [{ name, lambda: value }] : [],
    );
    const [first] = group;
    if (first === undefined) continue;
    if (lambdas.length === group.length) {
      const before = callable(groups);
      const functions = together(lambdas, scope, before, versions);
      groups.push(...inOrder(functions));
      // The versions that they needed have no name in the program.
      for (const each of functions)
        if (lambdas.some(({ name }) => name === each.name)) scope = bind(scope, each.name, each);
    } else {
      const known = staticOf(first.value, scope);
      if (group.length > 1) {
        const values = group.filter(({ value }) => value.kind !== "lambda").map(({ name }) => name);
        const unsupported = `a function that is needed for the value of ${values.join(", ")}, and needs it`;
        for (const each of lambdas) groups.push([{ kind: "refused", ...each, unsupported }]);
        continue;
      }
      if (known !== null) scope = bind(scope, first.name, known);
      else if (isLiteral(first.value, scope))
        scope = bind(scope, first.name, { kind: "constant", value: first.value, scope });
      else {
        // The statement stays in the program, where its value has to be found as well.
        if (usedInFunctions.has(first.name) && comesOutOneWay(first.value, scope))
          scope = bind(scope, first.name, { kind: "constant", value: first.value, scope });
        continue;
      }
    }
    for (const { at } of group) defined.add(at);
  }

  if (rest.kind === "var")
    for (const { name, lambda } of functionsAfter(rest.body)) {
      const unsupported = "what is defined after a var";
      // It may have the name of a function before it, which is another one.
      const shown = definers.has(name) ? `${name}${afterVar}` : name;
      groups.push([{ kind: "refused", name: shown, lambda, unsupported }]);
    }

  const others = statements.filter((_, at) => !defined.has(at));
  if (endsWithDefinition && others.length === 0) return groups;
  const sequence = others.reduceRight<Expression>(
    (second, first) => ({ kind: "sequence", first, second }),
    rest,
  );
  const body = names
    .filter((name) => !scope.has(name))
    .reduceRight<Expression>((inner, name) => ({ kind: "exists", name, body: inner }), sequence);
  const main: Lambda = mains.get(rest) ?? {
    kind: "lambda",
    parameter: { kind: "name", name: "'program" },
    body,
    declared: { effect: "iterates", domain: 0 },
  };
  mains.set(rest, main);
  // A statement before a definition that it uses waits for it, and its
  // answers come in another order.
  for (const [at, statement] of statements.entries())
    if (!defined.has(at))
      for (const { name, at: later } of usedBy(statement, definers))
        if (later > at && defined.has(later)) {
          const unsupported = `the use of ${name} before its definition`;
          return [...groups, [{ kind: "refused", name: mainName, lambda: main, unsupported }]];
        }
  const before = callable(groups);
  const whole = together([{ name: mainName, lambda: main }], scope, before, versions);
  return [...groups, ...inOrder(whole)];
}

/**
 * Types that were made for these functions, as `list[int]`, come before them:
 * what a type accepts has to be known first. Other versions of functions stay
 * together with their callers, which show what they are called with.
 */
function inOrder(functions: readonly Translated[]): readonly (readonly Translated[])[] {
  const definitions = functions.filter(isDefinition);
  if (definitions.length < functions.length) return [functions];
  const uses = (each: Definition): ReadonlySet<string> => {
    const bodies = [each, ...each.helpers].flatMap(({ body }) => [...callsIn(body)]);
    return new Set([...bodies, ...typesIn([each])]);
  };
  const types = new Set(typesIn(definitions));
  for (let size = 0; size < types.size;) {
    size = types.size;
    for (const each of definitions)
      if (types.has(each.name)) for (const name of uses(each)) types.add(name);
  }
  const made = definitions.filter(({ name, special }) => types.has(name) && special !== undefined);
  const others = definitions.filter((each) => !made.includes(each));
  const isApart = made.every((each) => others.every(({ name }) => !uses(each).has(name)));
  return isApart ? [...connected(made, uses), others] : [functions];
}

/** The definitions that an expression uses, and those that they use. */
function usedBy(
  expression: Expression,
  definers: ReadonlyMap<string, Definer>,
): ReadonlySet<Definer> {
  const found = new Set<Definer>();
  const visit = (each: Expression): void => {
    for (const name of freeVariables(each)) {
      const definer = definers.get(name);
      if (definer === undefined || found.has(definer)) continue;
      found.add(definer);
      visit(definer.value);
    }
  };
  visit(expression);
  return found;
}
/**
 * The definitions that the types and conditions of these functions use, and of what they use. A type has
 * to be known to reject what it doesn't accept, and what a function promises is too little for that. What
 * is defined later must not matter, or a proof could be lost by adding a function.
 */
function inTypes(
  functions: readonly Function[],
  definers: ReadonlyMap<string, Definer>,
): ReadonlySet<string> {
  const names = new Set<string>();
  const visit = (each: Expression): void => {
    if (each.kind === "lambda")
      for (const { name } of usedBy(onlyTypes(each), definers)) names.add(name);
    subexpressions(each).forEach(visit);
  };
  for (const { lambda } of functions) {
    visit(lambda);
    for (const { value } of usedBy(lambda, definers)) visit(value);
  }
  return names;
}
/** Definitions that use each other, each group after those that it uses. */
function groupsOf(definers: ReadonlyMap<string, Definer>): readonly (readonly Definer[])[] {
  const uses = new Map(
    [...definers.values()].map((definer) => [definer, usedBy(definer.value, definers)]),
  );
  const groups: Definer[][] = [];
  const done = new Set<Definer>();
  const visit = (definer: Definer): void => {
    if (done.has(definer)) return;
    const used = uses.get(definer) ?? new Set();
    const group = [...definers.values()].filter(
      (other) => other === definer || (used.has(other) && uses.get(other)?.has(definer) === true),
    );
    for (const each of group) done.add(each);
    for (const each of group)
      for (const other of uses.get(each) ?? []) if (!group.includes(other)) visit(other);
    groups.push(group);
  };
  [...definers.values()].forEach(visit);
  return groups;
}

/** The functions that are defined after a `var`, which the checker doesn't look at. */
function functionsAfter(program: Expression): readonly Function[] {
  const found = new Map<string, Lambda>();
  for (let rest = program; ;) {
    if (rest.kind === "exists" || rest.kind === "var") rest = rest.body;
    else {
      const first = rest.kind === "sequence" ? rest.first : rest;
      if (first.kind === "equal" && first.left.kind === "variable" && first.right.kind === "lambda")
        if (!found.has(first.left.name)) found.set(first.left.name, first.right);
      if (rest.kind !== "sequence") break;
      rest = rest.second;
    }
  }
  return [...found].map(([name, lambda]) => ({ name, lambda }));
}
/**
 * Whether a value has no choice in it, and nothing that may stay unknown, as `double(5) + 1`. Then it
 * makes no difference whether it is computed once or at each use, as `limit` in
 * `limit := double(5) + 1; f(n: int): int := n + limit`. It may still fail or get stuck.
 */
function comesOutOneWay(expression: Expression, scope: Scope, found = new Set<string>()): boolean {
  const isFound = (each: Expression): boolean => comesOutOneWay(each, scope, found);
  switch (expression.kind) {
    case "integer":
    case "char":
      return true;
    case "variable":
      return found.has(expression.name) || scope.has(expression.name);
    case "tuple":
      return expression.items.every(isFound);
    case "exists":
      return !scope.has(expression.name) && isFound(expression.body);
    case "sequence":
      return isFound(expression.first) && isFound(expression.second);
    case "equal": {
      if (!isFound(expression.right)) return false;
      if (expression.left.kind === "variable") found.add(expression.left.name);
      return isFound(expression.left);
    }
    case "arithmetic":
      return isFound(expression.left) && isFound(expression.right);
    case "check": {
      const { body, effect } = expression;
      const isOne = effect === "succeeds" || effect === "decides";
      return (
        isOne &&
        (body.kind === "apply" ? isFound(body.callee) && isFound(body.argument) : isFound(body))
      );
    }
    default:
      return false;
  }
}
/** Whether it is made of integers and names that are known already. */
const isLiteral = (expression: Expression, scope: Scope): boolean =>
  expression.kind === "integer" ||
  expression.kind === "char" ||
  (expression.kind === "variable" && scope.has(expression.name)) ||
  (expression.kind === "tuple" && expression.items.every((item) => isLiteral(item, scope)));

interface Function {
  readonly name: string;
  readonly lambda: Lambda;
}
/**
 * Functions that call each other, after the backwards relations that they
 * need. Where one is refused, all are.
 */
function together(
  functions: readonly Function[],
  outer: Scope,
  before: readonly Definition[],
  { wanted: versions, written, misread, usedByTypes }: Versions,
): readonly Translated[] {
  let scope = outer;
  for (const { name, lambda } of functions)
    scope = bind(scope, name, { kind: "self", name, lambda });
  // More relations that these functions turn out to need. Each of those may
  // need others, so the list grows while it is worked through.
  const needed: (() => Translated)[] = [];
  const need = (make: () => Translated): void => {
    if (needed.length >= mostNeeded) throw new Unsupported("this many versions of a function");
    needed.push(make);
  };
  const special: Wanted[] = [];
  const directions = new Set(before.map(({ name }) => name));
  const add = (wanted: Wanted): string => {
    need(() => (wanted.kind === "given" ? oneGiven(wanted, context) : oneMade(wanted, context)));
    special.push(wanted);
    versions.push(wanted);
    return wanted.name;
  };
  /** A version of this group, or one that an earlier group could prove. */
  const usable = (): readonly Wanted[] =>
    versions.filter((each) => special.includes(each) || directions.has(each.name));
  const madeBefore = (closure: Closure): string | null =>
    usable().find(
      (each) =>
        each.kind === "made" &&
        alike({ kind: "closure", ...each.closure }, { kind: "closure", ...closure }),
    )?.name ?? null;
  const made = (closure: Closure, captured: number): string => {
    const known = madeBefore(closure);
    if (known !== null) return known;
    const { of, title } = titleOf(closure, written);
    const isTaken = versions.some(({ name }) => name === title);
    const name = title === null || isTaken ? `${title ?? of}<${versions.length + 1}>` : title;
    return add({ kind: "made", name, of, closure, captured });
  };
  const context: Context = {
    functions,
    before,
    special,
    usable,
    callsItself: new Set(),
    runAnyway: new Set(),
    asTypes: new Set(),
    callsRun: 0,
    usedByTypes: usedByTypes(functions),
    misread,
    isRelation: (name) => functions.some((each) => each.name === name) || directions.has(name),
    withFunctions: (of, given, captured) => {
      const known = usable().find(
        (each) =>
          each.kind === "given" &&
          each.of === of &&
          [...given].every(([at, value]) => alike(each.given.get(at), value)),
      );
      if (known !== undefined) return known.name;
      const name = `${of.name}<${versions.length + 1}>`;
      return add({ kind: "given", name, of, given, captured });
    },
    made,
    madeBefore,
    typeOf: (closure, depth) => {
      const { lambda } = closure;
      if (countOf(lambda) === "iterates") return null;
      const arity = argumentNames(lambda).length;
      const captured: Term[] = [];
      // The same as `capturing`, for terms.
      const value = ({ term, depth: before }: Value): number => {
        const here = outsideBy(depth - before, term);
        const known = captured.findIndex((other) => same(other, here));
        if (known < 0) captured.push(here);
        return arity + (known < 0 ? captured.length - 1 : known);
      };
      const to = (at: number): number => value({ kind: "value", term: place(at), depth: 0 });
      const moved = { lambda, scope: moveScope(closure, { at: () => null, to, value }) };
      const by = made(moved, captured.length);
      const numbers = numbersOf(moved).flatMap((at) => captured[at - arity] ?? []);
      return { by, arity, lambda, captured, numbers };
    },
    backwards: (of, known, ahead) => {
      // Without anything to start from there is nothing to get smaller.
      if (!known.includes(true)) {
        const callee = before.find(({ name }) => name === of);
        if (callee === undefined || callee.recursive) return null;
        throw new NothingKnown(of);
      }
      const name = `${of}${ahead ? aheadMark : "<-"}${known.map((is) => (is ? "+" : "-")).join("")}`;
      if (directions.has(name)) return name;
      const source = [...functions, ...before].find((each) => each.name === of);
      if (source === undefined || versions.some((each) => each.name === of))
        throw new Unsupported("a function with functions as arguments run backwards");
      need(() => oneBackwards(name, source.lambda, { of, known, ahead }, context));
      directions.add(name);
      return name;
    },
  };
  const translated = functions.map((each) => withTypes(one(each, scope, context), scope, context));
  const turned: Translated[] = [];
  for (const make of needed) turned.push(make());
  const group = [...turned, ...translated];
  const refused = group.find((each) => each.kind === "refused");
  if (refused === undefined) return group;
  // The reason belongs to the function that needs another in this way.
  return translated.map((each) =>
    each.kind === "refused"
      ? each
      : { ...each, kind: "refused", unsupported: refused.unsupported, at: refused.at },
  );
}
/** Functions that have a relation: where one takes functions, none has. */
const callable = (groups: readonly (readonly Translated[])[]): readonly Definition[] =>
  groups
    .map((group) => group.filter(isDefinition))
    .filter((group) => group.every(({ assumed }) => assumed.length === 0))
    .flat();
/** Specialising may go on forever, when each version needs another. */
const mostNeeded = 20;
/**
 * Functions that weren't proved with what those that they call promise, and how deep
 * to run calls in them instead: 1 is for those in the function itself. Each level may make
 * the body many times larger.
 */
export const callsRun = new WeakMap<Lambda, number>();
/** Functions whose bodies would get too large if calls were run deeper in them. */
export const runsNoDeeper = new WeakSet<Lambda>();
/**
 * With more goals than this a proof takes minutes, and none was found so far that needs it.
 * The largest that did had about 700.
 */
const mostGoals = 800;
/** A body in which calls are run as deep as was learnt, or less if it is too large. */
function bodyOf(lambda: Lambda, translated: (levels: number) => Goal): Goal {
  const levels = callsRun.get(lambda) ?? 0;
  const body = translated(levels);
  if (levels === 0 || sizeOf(body) <= mostGoals) return body;
  callsRun.set(lambda, levels - 1);
  runsNoDeeper.add(lambda);
  return bodyOf(lambda, translated);
}
/** A function with more ways through its choices is taken by its promise. */
const mostChoices = 20;
/** What is left of a program without its definitions: one function in every round of a search. */
const mains = new WeakMap<Expression, Lambda>();
interface Context {
  readonly functions: readonly Function[];
  readonly before: readonly Definition[];
  readonly backwards: Backwards;
  /** The versions of functions that this group needed so far. */
  readonly special: readonly Wanted[];
  /** Those, and the ones that earlier groups made. */
  readonly usable: () => readonly Wanted[];
  /** Functions without a name that were found to call themselves. */
  readonly callsItself: Set<Lambda>;
  /** Functions that are called with nothing known, as in `one { c: colour; c > 1; c }`. */
  readonly runAnyway: Set<string>;
  /** Functions of the program that the function's claims mention as types. */
  readonly asTypes: ReadonlySet<string>;
  /** How deep calls are run that would be taken by their promise. */
  readonly callsRun: number;
  /** Functions that say what a type means for the functions of this group. Calls of them are always run. */
  readonly usedByTypes: ReadonlySet<string>;
  readonly misread: Misread;
  /** Whether a function of this group can be called as a relation. */
  readonly isRelation: (name: string) => boolean;
  /** The relation of a function for these functions as arguments. */
  readonly withFunctions: (
    of: Definition,
    given: ReadonlyMap<number, Static>,
    captured: number,
  ) => string;
  /** The relation of a function that is made while another one runs. */
  readonly made: (closure: Closure, captured: number) => string;
  /** The name of that relation, if there is one already. */
  readonly madeBefore: (closure: Closure) => string | null;
  readonly typeOf: TypeOf;
}
/** Versions of functions that some group needed, and the functions of the program. */
interface Versions {
  readonly wanted: Wanted[];
  readonly written: readonly Function[];
  readonly misread: Misread;
  readonly usedByTypes: (functions: readonly Function[]) => ReadonlySet<string>;
}
/** The name that a term gives to a function in it, if the function is there. */
function placeOf(lambda: Lambda, term: unknown): { readonly name: string | null } | null {
  if (term === lambda) return { name: null };
  if (typeof term !== "object" || term === null) return null;
  for (const part of Object.values(term)) {
    const found = placeOf(lambda, part);
    if (found === null) continue;
    // `go(x) := …` is an equation of the name and the function.
    const isNamed = "left" in term && "right" in term && term.right === lambda;
    return isNamed ? { name: nameIn(term.left) } : found;
  }
  return null;
}
/**
 * The function that another one is written in, or the program, and what to
 * call the inner one: `sum/go`, or `list<list<int>>` if it is made by
 * `list[list[int]]`. This is for the reader only, so it may find no title.
 */
function titleOf(
  closure: Closure,
  written: readonly Function[],
  inside: readonly Closure[] = [],
): { readonly of: string; readonly title: string | null } {
  const { lambda, scope } = closure;
  const asking = askedFor.get(lambda);
  if (asking !== undefined) return { of: asking.name, title: `${asking.name}'s conditions` };
  const maker = written.find((each) => placeOf(lambda, each.lambda) !== null);
  if (maker === undefined || inside.includes(closure))
    return { of: maker?.name ?? mainName, title: null };
  const of = maker.name;
  const local = placeOf(lambda, maker.lambda)?.name ?? null;
  if (local !== null) return { of, title: `${of}/${local}` };
  const outer = scopeOf(maker.lambda);
  const names = [...scope]
    .filter(([name, meaning]) => outer.get(name) !== meaning)
    .map(([name, meaning]) => {
      if (typeof meaning === "number" || valueOf(meaning) !== null) return name;
      if (meaning.kind === "closure") return titleOf(meaning, written, [...inside, closure]).title;
      return "name" in meaning ? meaning.name : null;
    });
  const isNamed = names.length > 0 && !names.includes(null);
  return { of, title: isNamed ? `${of}<${names.join(", ")}>` : null };
}
function severalIn(
  { functions, before, special }: Context,
  assumed: readonly Assumed[],
): ReadonlySet<string> {
  return new Set(
    [
      ...[...before, ...assumed].filter(({ count }) => count === "iterates"),
      ...functions.filter((each) => countOf(each.lambda) === "iterates"),
      ...special.filter((each) => countOf(lambdaOf(each)) === "iterates"),
    ].map((each) => each.name),
  );
}
const lambdaOf = (wanted: Wanted): Lambda =>
  wanted.kind === "given" ? wanted.of.lambda : wanted.closure.lambda;
/** Functions that give back one of their arguments, and which. */
function testsIn({ functions, before, special }: Context): Tests {
  const tests = new Map<string, number | "all">();
  const made = special.map((each) => ({ name: each.name, lambda: lambdaOf(each) }));
  for (const { name, lambda } of [...before, ...functions, ...made]) {
    if (countOf(lambda) === "iterates") continue;
    for (const at of argumentNames(lambda).keys())
      if (returnsArgument(lambda, at)) tests.set(name, at);
    if (!tests.has(name) && returnsArgument(lambda)) tests.set(name, "all");
  }
  return tests;
}
/** See `orderless.ts`. */
function ordersIn({ functions, before, usable }: Context): Orders {
  const orders = new Map<string, CallOrder>();
  const look = (name: string, lambda: Lambda, scope: Scope): void => {
    if (countOf(lambda) === "iterates") orders.set(name, "may choose");
    else if (isOrderless(lambda, scope))
      orders.set(name, holdsChoices(lambda, scope) ? "holds choices" : "free");
  };
  for (const { name, lambda } of [...before, ...functions]) {
    const scope = scopes.get(lambda);
    if (scope !== undefined) look(name, lambda, scope);
  }
  for (const each of usable())
    if (each.kind === "made") look(each.name, each.closure.lambda, each.closure.scope);
  return orders;
}
/** What a declared range says, which has to be the same for each reading of the parameters. */
function rangeFor(
  lambda: Lambda,
  scope: Scope,
  readings: ReturnType<typeof acceptedBy>,
  result: Term,
): readonly Conditions[] {
  const [first, ...others] = readings.map((reading) => rangeOf(lambda, scope, reading, result));
  if (first === undefined) throw new Unsupported("a parameter that accepts nothing");
  /** Whether all claims of one are among those of the other, in any order. */
  const isWithin = (some: Conditions, all: Conditions): boolean =>
    some.every((claim) => all.some((other) => same(claim, other)));
  const isSame = (other: readonly Conditions[]): boolean =>
    other.length === first.length &&
    other.every((claims, at) => {
      const known = first[at] ?? [];
      return isWithin(claims, known) && isWithin(known, claims);
    });
  if (!others.every(isSame))
    throw new Unsupported("a declared range that differs for alternatives in a parameter");
  return first;
}
function one({ name, lambda }: Function, scope: Scope, context: Context): Translated {
  let read: readonly Conditions[] = [];
  const made = attempt({ name, lambda }, context, () => {
    scopes.set(lambda, scope);
    const { functions, backwards, typeOf } = context;
    const arity = argumentNames(lambda).length;
    const { assumed, names } = functionParameters(name, lambda, scope, typeOf);
    const readings =
      assumed.length > 0 || name === mainName
        ? acceptedBy(lambda, scope, arity, names, typeOf)
        : askedBy({ name, lambda }, scope, arity, context);
    // The program itself has no types to read.
    const isRead = name !== mainName;
    const accepts = readings.map(({ claims }) =>
      isRead ? context.misread(claims, arity) : claims,
    );
    if (assumed.length === 0) read = accepts;
    if (hasFunctionRange(lambda, scope)) throw new Unsupported(givesFunction);
    const gives = rangeFor(lambda, scope, readings, place(arity));
    // A type that is not taken apart is called, so that the call says of a
    // value just what is claimed of it.
    const asTypes = namesIn([...accepts, ...gives].flat());
    const args = Array.from({ length: arity }, (_, at) => at);
    const body = bodyOf(lambda, (levels) => {
      const own = { ...context, asTypes, callsRun: levels };
      const translator = new Translator(name, arity + 1, givenOf(assumed), [], own);
      const goal = translator.whole(lambda, args, arity, scope);
      if (translator.hasFunction(arity)) throw new Unsupported(givesFunction);
      return goal;
    });
    const recursive = functions.length > 1 || callsIn(body).has(name);
    const group = new Set(recursive ? functions.map((each) => each.name) : []);
    const several = severalIn(context, assumed);
    const lowered = lower(
      name,
      body,
      arity,
      several,
      testsIn(context),
      ordersIn(context),
      group,
      backwards,
    );
    return {
      kind: "definition",
      name,
      lambda,
      arity,
      recursive,
      // Three rows of three marks, each 'x', 'o' or '.', have 27 * 27 * 27 ways through them.
      opaque:
        recursive || lambda.range !== undefined || isTable(name) || choicesIn(body) > mostChoices,
      ...lowered,
      accepts,
      count: countOf(lambda),
      gives,
      assumed,
    };
  });
  return made.kind === "refused" ? { ...made, accepts: read } : made;
}
/**
 * Whether a type asks for a function, here or in a function that it uses. The Machine takes any
 * value for one, so it can't tell which arguments the author meant.
 */
function asksForFunction(type: Expression, scope: Scope, seen = new Set<Lambda>()): boolean {
  if (type.kind === "builtin") return type.name === "type";
  if (type.kind === "lambda" && type.declared?.contract === true) return true;
  const parts = subexpressions(type);
  if (parts.some((part) => asksForFunction(part, scope, seen))) return true;
  return [...freeVariables(type)].some((name) => {
    const used = scope.get(name);
    if (used === undefined || !isFunction(used) || !("lambda" in used) || seen.has(used.lambda))
      return false;
    seen.add(used.lambda);
    const inside = used.kind === "closure" ? used.scope : scopes.get(used.lambda);
    return asksForFunction(used.lambda, inside ?? scope, seen);
  });
}
/**
 * A function that is not covered, with only what it takes to run it on the Machine. So a call that goes
 * wrong can be found, although nothing can be proved. One that is made while another runs has no scope
 * in the program.
 */
export function onlyToRun({ name, lambda, accepts = [] }: Refused): Definition | undefined {
  const scope = scopes.get(lambda);
  if (scope === undefined || isMadeType(name) || lambda.parameter.kind !== "name") return undefined;
  const types = onlyTypes(lambda);
  if (asksForFunction(types, scope)) return undefined;
  scopes.set(types, scope);
  const nothingRead = {
    kind: "definition",
    arity: argumentNames(lambda).length,
    recursive: false,
    opaque: true,
    body: { kind: "yes" },
    helpers: [],
    gives: [],
    assumed: [],
  } as const;
  const own: Definition = { ...nothingRead, name, lambda, accepts, count: countOf(lambda) };
  if (name === mainName) return own;
  return { ...own, types: { ...own, name: `${name}'s types`, lambda: types, count: "decides" } };
}
function withTypes(made: Translated, scope: Scope, context: Context): Translated {
  if (made.kind === "refused" || made.name === mainName) return made;
  const { name, lambda } = made;
  const own = { name: `${name}'s types`, lambda: onlyTypes(lambda) };
  const types = one(own, scope, { ...context, misread: (accepts) => accepts });
  return types.kind === "refused" ? { ...types, name, lambda } : { ...made, types };
}
/**
 * Translate a function, or say why it is not covered. When another function
 * turns out to need a relation, start again.
 */
function attempt(
  { name, lambda }: Function,
  { callsItself, runAnyway }: Context,
  make: () => Definition,
): Translated {
  for (;;)
    try {
      return make();
    } catch (error) {
      if (error instanceof Unsupported)
        return { kind: "refused", name, lambda, unsupported: error.message, at: error.at };
      if (error instanceof NothingKnown && !runAnyway.has(error.callee)) {
        runAnyway.add(error.callee);
        continue;
      }
      if (!(error instanceof CallsItself) || callsItself.has(error.lambda)) throw error;
      callsItself.add(error.lambda);
    }
}
/**
 * A recursive function for the functions that it is given. The values that
 * those mention come after its arguments, and every recursive call passes
 * them on. A function argument itself is a value that nobody looks at.
 */
function oneGiven({ name, of, given, captured }: WithFunctions, context: Context): Translated {
  const { lambda, arity } = of;
  return attempt({ name, lambda }, context, () => {
    const outer = scopeOf(lambda);
    const scope = bind(outer, of.name, { kind: "self", name, lambda });
    const parameters = of.assumed.flatMap(({ parameter, wrapper }): readonly Given[] => {
      const value = given.get(parameter);
      if (value === undefined) return [];
      return [{ parameter, value, ...(wrapper === undefined ? {} : { wrapper }) }];
    });
    const args = Array.from({ length: arity }, (_, at) => at);
    const extra = Array.from({ length: captured }, (_, at) => arity + at);
    const result = arity + captured;
    const translator = new Translator(name, result + 1, parameters, extra, context);
    const body = translator.whole(lambda, args, result, scope);
    if (translator.hasFunction(result)) throw new Unsupported("a function as its result");
    const { names } = functionParameters(of.name, lambda, outer, context.typeOf);
    const readings = acceptedBy(lambda, outer, arity, names, context.typeOf);
    const several = severalIn(context, []);
    // Its calls are checked one by one, so nobody asks what else its types accept.
    const { types: _, ...rest } = of;
    return {
      ...rest,
      name,
      arity: result,
      ...lower(
        name,
        body,
        result,
        several,
        testsIn(context),
        ordersIn(context),
        new Set([name]),
        context.backwards,
      ),
      accepts: readings.map(({ claims }) => context.misread(claims, arity)),
      gives: rangeFor(lambda, scope, readings, place(result)),
      assumed: [],
      special: { kind: "given", of: of.name, captured },
    };
  });
}
/** The relation of a function that is made while another one runs. */
function oneMade({ name, of, closure, captured }: Made, context: Context): Translated {
  const { lambda, scope } = closure;
  return attempt({ name, lambda }, context, () => {
    const { backwards, typeOf } = context;
    const arity = argumentNames(lambda).length;
    if (functionParameters(name, lambda, scope, typeOf).assumed.length > 0)
      throw new Unsupported("a local function with functions as arguments");
    const result = arity + captured;
    const args = Array.from({ length: arity }, (_, at) => at);
    const extra = Array.from({ length: captured }, (_, at) => arity + at);
    // The function itself calls a type that it isn't said more of, so this does too.
    const asking = askedFor.get(lambda);
    const known = asking === undefined ? [] : clearlyAskedBy(asking.lambda, scope, typeOf);
    const asTypes = namesIn(known.flatMap(({ claims }) => claims));
    const numbers = numbersOf(closure).filter((at) => at >= arity);
    // As a type it has to end for any value. See `callMade` for the calls.
    const body = all([
      ...numbers.map((at): Goal => ({ kind: "number", place: at })),
      bodyOf(lambda, (levels) => {
        const own = { ...context, asTypes, callsRun: levels };
        const translator = new Translator(name, result + 1, [], extra, own);
        const goal = translator.whole(lambda, args, result, scope);
        if (translator.hasFunction(result)) throw new Unsupported("a function as its result");
        return goal;
      }),
    ]);
    const readings = acceptedBy(lambda, scope, arity, new Map(), typeOf);
    const several = severalIn(context, []);
    return {
      kind: "definition",
      name,
      lambda,
      arity: result,
      recursive: callsIn(body).has(name),
      opaque: true,
      ...lower(
        name,
        body,
        result,
        several,
        testsIn(context),
        ordersIn(context),
        new Set([name]),
        backwards,
      ),
      accepts: readings.map(({ claims }) => context.misread(claims, arity)),
      // `type{u: int where …}` declares no effect, and has no answer for what it doesn't accept.
      count: lambda.declared === undefined ? "decides" : countOf(lambda),
      gives: rangeFor(lambda, scope, readings, place(result)),
      assumed: [],
      special: { kind: "made", of, captured },
    };
  });
}
/** In the names of relations that use what equations after their calls say. */
const aheadMark = "<=";
const withoutGuards = (name: string): string => `${name}~`;
/**
 * A function from other places than its arguments. Its places are the known
 * ones, then the tuple of the others. It takes anything, and may have any
 * number of answers.
 */
function oneBackwards(
  name: string,
  lambda: Lambda,
  direction: Direction,
  context: Context,
): Translated {
  return attempt({ name, lambda }, context, () => {
    const scope = scopeOf(lambda);
    const { known } = direction;
    const result = known.length - 1;
    const places = known.map((_, at) => at);
    const translator = new Translator(name, known.length, [], [], context);
    const forwards = translator.whole(lambda, places.slice(0, result), result, scope);
    const given = places.filter((at) => known[at]);
    const order = [...given, known.length, ...places.filter((at) => !known[at])];
    const to = (at: number): number => {
      if (at < known.length) return order.indexOf(at);
      return at + 1;
    };
    const unknown = places.filter((at) => !known[at]).map(to);
    const body = all([move(forwards, to), joined(given.length, unknown)]);
    const several = severalIn(context, []);
    const { ahead } = direction;
    const group = new Set([name]);
    const relation: Definition = {
      kind: "definition",
      name,
      lambda,
      arity: given.length,
      recursive: true,
      opaque: true,
      ...lower(
        name,
        body,
        given.length,
        several,
        testsIn(context),
        ordersIn(context),
        group,
        context.backwards,
        ahead,
      ),
      accepts: [[]],
      count: "iterates",
      gives: [[]],
      assumed: [],
      backwards: direction,
    };
    if (!ahead) return relation;
    const rest = unguarded(relation.body, (callee) =>
      callee.includes(aheadMark) ? withoutGuards(callee) : null,
    );
    if (rest === null || relation.helpers.length > 0)
      throw new Unsupported("a call that later equations have to stop by more than their shape");
    return {
      ...relation,
      unguarded: { ...relation, name: withoutGuards(name), body: rest },
    };
  });
}
