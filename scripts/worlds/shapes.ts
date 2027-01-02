/**
 * What values look like, for the functions that `vars.ts` makes of loops: a number, a list of pairs of
 * numbers, or what one of the program's types accepts. All of this is a guess from how the program is
 * written. The made functions test their arguments, so if one is wrong, then nothing is proved by it.
 */
import { bodySpine, freeVariables, subexpressions } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { givesBack, typeFrom, wholeTuple } from "./program.ts";
import type { Lambda } from "./program.ts";

export type Shape =
  /** `nat` is an integer that is never below 0. */
  | { readonly kind: "int" | "nat" | "char" }
  /** Not known, or different things at different times. */
  | { readonly kind: "any"; readonly isMixed?: true }
  /** Of no value so far, as the items of `()`. */
  | { readonly kind: "none" }
  | { readonly kind: "function"; readonly takes: Shape; readonly gives: Shape }
  | { readonly kind: "list"; readonly item: Shape }
  | { readonly kind: "tuple"; readonly items: readonly Shape[] }
  /** What this type of the program accepts. */
  | { readonly kind: "named"; readonly type: string; readonly of: Shape };
export type Shapes = ReadonlyMap<string, Shape>;
type Functions = ReadonlyMap<string, Lambda>;

const int: Shape = { kind: "int" };
const nat: Shape = { kind: "nat" };
const isInteger = ({ kind }: Shape): boolean => kind === "int" || kind === "nat";
const char: Shape = { kind: "char" };
const any: Shape = { kind: "any" };
const mixed: Shape = { kind: "any", isMixed: true };
const isMixed = (shape: Shape): boolean => shape.kind === "any" && shape.isMixed === true;
const none: Shape = { kind: "none" };
const list = (item: Shape): Shape => ({ kind: "list", item });
/** Lists in lists are followed this deep. That also ends `set out = (x, out)`. */
const deepest = 4;

const isSame = (one: Shape, other: Shape): boolean => JSON.stringify(one) === JSON.stringify(other);
/** The shape itself, where it doesn't matter that a type of the program accepts it. */
const meant = (shape: Shape): Shape => (shape.kind === "named" ? meant(shape.of) : shape);
function cut(shape: Shape, depth = deepest): Shape {
  if (shape.kind !== "list" && shape.kind !== "tuple") return shape;
  if (depth === 0) return any;
  return shape.kind === "list"
    ? list(cut(shape.item, depth - 1))
    : { kind: "tuple", items: shape.items.map((item) => cut(item, depth - 1)) };
}
const joinAll = (shapes: readonly Shape[]): Shape => shapes.reduce(join, none);
/** What an item of it is, whichever it is. */
export function itemOf(shape: Shape): Shape {
  const of = meant(shape);
  if (of.kind === "list") return of.item;
  return of.kind === "tuple" ? joinAll(of.items) : of.kind === "none" ? none : any;
}
const isTuple = (shape: Shape): boolean => ["list", "tuple"].includes(meant(shape).kind);
const isNothing = (shape: Shape): boolean => shape.kind === "list" && shape.item.kind === "none";

/** What is either of these. */
function join(one: Shape, other: Shape): Shape {
  if (isSame(one, other) || other.kind === "none") return one;
  if (one.kind === "none") return other;
  // A type for lists mostly accepts `()`.
  for (const [empty, type] of [
    [one, other],
    [other, one],
  ] as const)
    if (
      isNothing(empty) &&
      type.kind === "named" &&
      !isInteger(meant(type)) &&
      meant(type).kind !== "char"
    )
      return type;
  const [left, right] = [meant(one), meant(other)];
  if (left.kind === "tuple" && right.kind === "tuple" && left.items.length === right.items.length)
    return {
      kind: "tuple",
      items: left.items.map((item, at) => join(item, right.items[at] ?? any)),
    };
  if (isTuple(left) && isTuple(right)) return list(join(itemOf(left), itemOf(right)));
  if (isInteger(left) && isInteger(right)) return left.kind === right.kind ? left : int;
  if (left.kind === right.kind && left.kind !== "any") return left;
  return [left, right].some((each) => each.kind === "any" && !isMixed(each)) ? any : mixed;
}
/** What is both of these, or the first if that can't be. */
function meet(one: Shape, other: Shape): Shape {
  if (one.kind === "any" || one.kind === "none") return other;
  if (other.kind === "any" || other.kind === "none" || one.kind === "named") return one;
  if (isInteger(one) && isInteger(other)) return one.kind === "nat" ? one : other;
  if (other.kind === "named") return meant(other).kind === one.kind || isTuple(one) ? other : one;
  if (one.kind === "tuple" && isTuple(other))
    return {
      kind: "tuple",
      items: one.items.map((item, at) =>
        meet(item, other.kind === "tuple" ? (other.items[at] ?? any) : itemOf(other)),
      ),
    };
  if (one.kind === "list" && other.kind === "tuple") return meet(other, one);
  return one.kind === "list" && other.kind === "list" ? list(meet(one.item, other.item)) : one;
}
/** `a + b` is a sum, or joins two tuples. */
function plus(one: Shape, other: Shape): Shape {
  const [left, right] = [meant(one), meant(other)];
  if (left.kind === "tuple" && right.kind === "tuple")
    return { kind: "tuple", items: [...left.items, ...right.items] };
  if (isTuple(left) || isTuple(right)) return list(join(itemOf(left), itemOf(right)));
  if (left.kind === "nat" && ["nat", "none"].includes(right.kind)) return nat;
  if (isInteger(left) || isInteger(right)) return left.kind === "none" ? right : int;
  return left.kind === "none" ? right : left;
}

/** What a value is, if the names and vars are of these shapes. */
export function ofAtom(
  atom: Atom,
  shapes: Shapes,
  ofFunction: (atom: Atom) => Shape = () => any,
): Shape {
  switch (atom.kind) {
    case "integer":
      return atom.value >= 0n ? nat : int;
    case "char":
      return char;
    case "tuple":
      return atom.items.length === 0
        ? list(none)
        : { kind: "tuple", items: atom.items.map((item) => ofAtom(item, shapes, ofFunction)) };
    case "variable":
      return shapes.get(atom.name) ?? ofFunction(atom);
    case "current":
      return shapes.get(atom.name) ?? none;
    default:
      return ofFunction(atom);
  }
}

/** What a function takes and what it gives. A type takes and gives the same. */
type FunctionShape = Extract<Shape, { readonly kind: "function" }>;
const functionOf = (takes: Shape, gives: Shape): FunctionShape => ({
  kind: "function",
  takes,
  gives,
});
const ofBuiltin: ReadonlyMap<string, Shape> = new Map([
  ["int", int],
  ["char", char],
  ["string", list(char)],
  ["tuple", list(any)],
]);

/**
 * A var that starts with a number of a declared type, or with one like 0, and is set to other numbers, may
 * be any number then. Of those that are in `stays` the guess is that they have that type all the time, as
 * the side that a robot faces, which is 0 to 3 after each turn, or a sum that never gets below 0. All vars
 * like that are added to `left`.
 */
export interface VarTypes {
  readonly stays: ReadonlySet<string>;
  readonly left: Set<string>;
}

/** Finds the shapes of all names in a function. The names of the program have to be apart. */
export class Shaper {
  private readonly functions: Functions;
  private readonly isGivenBack = givesBack();
  private readonly known = new Map<Lambda, FunctionShape>();
  /** The same for functions inside of others, where it depends on the shapes of the names that they use. */
  private readonly knownInside = new WeakMap<Lambda, Map<string, FunctionShape>>();
  readonly varTypes: VarTypes;
  private readonly constants: ReadonlyMap<string, Atom>;
  constructor(functions: Functions, constants: ReadonlyMap<string, Atom>, varTypes: VarTypes) {
    this.constants = constants;
    this.functions = functions;
    this.varTypes = varTypes;
  }

  /** Whether this is a function or a constant of the program, if no other name hides it. */
  has(name: string): boolean {
    return this.functions.has(name) || this.constants.has(name);
  }
  private shapesOfConstants: Map<string, Shape> | null = null;
  private constantShapes(): Shapes {
    if (this.shapesOfConstants !== null) return this.shapesOfConstants;
    // A constant mentions only those before it.
    const shapes = new Map<string, Shape>();
    for (const [name, value] of this.constants) shapes.set(name, ofAtom(value, shapes));
    this.shapesOfConstants = shapes;
    return shapes;
  }
  /** What a function takes and gives, where the names around it are of these shapes. */
  ofFunction(callee: Atom, around: Shapes): Shape {
    if (callee.kind === "builtin") {
      const of = ofBuiltin.get(callee.name) ?? any;
      return functionOf(of, of);
    }
    if (callee.kind === "variable") {
      const lambda = around.has(callee.name) ? undefined : this.functions.get(callee.name);
      const constant = around.has(callee.name) ? undefined : this.constants.get(callee.name);
      if (constant !== undefined) return ofAtom(constant, this.constantShapes());
      if (lambda === undefined) return around.get(callee.name) ?? any;
      return this.known.get(lambda) ?? this.ofProgram(callee.name, lambda);
    }
    return callee.kind === "lambda" ? this.ofLocal(callee, around) : any;
  }
  /** A function of the program itself. */
  private ofProgram(name: string, lambda: Lambda): FunctionShape {
    const isType = isPlain(name) && this.isGivenBack(lambda, this.functions);
    const named = (of: Shape): Shape => (isType ? { kind: "named", type: name, of } : of);
    // In itself it is just that type.
    this.known.set(lambda, functionOf(named(any), named(any)));
    const { takes, gives } = this.applied(lambda, any, new Map());
    const shape = functionOf(named(takes), named(isType ? takes : gives));
    this.known.set(lambda, shape);
    return shape;
  }
  private ofLocal(lambda: Lambda, around: Shapes): FunctionShape {
    const used = [...freeVariables(lambda)].map((name) => [name, around.get(name) ?? null]);
    const key = JSON.stringify(used);
    const before = this.knownInside.get(lambda) ?? new Map<string, FunctionShape>();
    this.knownInside.set(lambda, before);
    const known = before.get(key);
    if (known !== undefined) return known;
    before.set(key, functionOf(any, any));
    const shape = this.applied(lambda, any, around);
    before.set(key, shape);
    return shape;
  }
  /** The same for an argument of this shape: what `array[line]` gives depends on that. */
  private applied(lambda: Lambda, argument: Shape, around: Shapes): FunctionShape {
    if (lambda.parameter.kind !== "name") return functionOf(any, any);
    const { name } = lambda.parameter;
    const { shapes, gives } = this.within(lambda.body, new Map(around).set(name, argument));
    return functionOf(cut(shapes.get(name) ?? any), cut(gives));
  }
  /** What a call gives. Calls inside of calls are followed this deep. */
  private nested = 0;
  ofCall(callee: Atom, argument: Shape, around: Shapes): Shape {
    if (callee.kind === "builtin" && callee.name === "type") return argument;
    const of = this.ofFunction(callee, around);
    if (of.kind !== "function") return any;
    // `int[n]` says less of n than what is known, if that is a nat.
    if (callee.kind === "builtin" && isInteger(of.gives) && isInteger(meant(argument)))
      return argument;
    const lambda =
      callee.kind === "variable" && !around.has(callee.name)
        ? this.functions.get(callee.name)
        : undefined;
    if (isClear(of.gives) || argument.kind !== "function" || lambda === undefined) return of.gives;
    if (this.nested >= deepest) return of.gives;
    this.nested++;
    const { gives } = this.applied(lambda, argument, new Map());
    this.nested--;
    return gives;
  }

  /** The shapes of the parameters, the names and the vars of a function. */
  inFunction(lambda: Lambda): Shapes {
    const shapes = this.inside(lambda.body);
    const last = lastOf(lambda.body);
    const declared = declaredRange(lambda);
    if (last?.kind !== "current" || declared === null) return shapes;
    // `var out := …; out` ends as what the function declares, so it may be that all the time. Not
    // where it was clearly something else before.
    const found = shapes.get(last.name) ?? any;
    if (isClear(found) || isMixed(found)) return shapes;
    const type = this.ofFunction(declared, shapes);
    return new Map(shapes).set(last.name, type.kind === "function" ? type.takes : any);
  }
  /** The same for steps that are no function. */
  inside(body: Expression): Shapes {
    return this.within(body, new Map()).shapes;
  }
  /** What an expression gives, where the names around it have these shapes. */
  gives(expression: Expression, shapes: Shapes): Shape {
    return new Visit(new Map(shapes), new Map(), this).visit(expression);
  }
  private within(
    body: Expression,
    around: Shapes,
  ): { readonly shapes: Shapes; readonly gives: Shape } {
    let vars = new Map<string, Shape>();
    for (let round = 0; ; round++) {
      const shapes = new Map<string, Shape>([...around, ...vars]);
      const sets = new Map(vars);
      const visit = new Visit(shapes, sets, this);
      let gives: Shape = any;
      // What is learnt of xs after `xs = tuple[xs']` is so of xs' as well, and so on.
      for (let pass = 0, before = ""; pass < mostPasses; pass++) {
        gives = visit.visit(body);
        const now = JSON.stringify([...shapes]);
        if (now === before) break;
        before = now;
      }
      const isDone = [...sets].every(([name, shape]) => isSame(shape, vars.get(name) ?? none));
      if (isDone || round === mostRounds) {
        for (const [name, shape] of vars)
          if (!isClear(shape) && !isTuple(shape) && isCounted(name, body)) shapes.set(name, int);
        return { shapes, gives };
      }
      vars = sets;
    }
  }
}
/** A shape only grows from one round to the next, and is never deep, so this is hardly ever reached. */
const mostRounds = 12;
const mostPasses = 6;

/** One way through a body. */
class Visit {
  private readonly shapes: Map<string, Shape>;
  /** What the vars were set to. */
  private readonly sets: Map<string, Shape>;
  private readonly shaper: Shaper;
  constructor(shapes: Map<string, Shape>, sets: Map<string, Shape>, shaper: Shaper) {
    this.shapes = shapes;
    this.sets = sets;
    this.shaper = shaper;
  }
  private ofAtom(atom: Atom): Shape {
    return ofAtom(atom, this.shapes, (each) => this.shaper.ofFunction(each, this.shapes));
  }
  /** What a type accepts. */
  private types(type: Atom): Shape {
    const of = this.shaper.ofFunction(type, this.shapes);
    return of.kind === "function" ? of.takes : any;
  }
  /** It is known that this value is of this shape. */
  private learn(atom: Atom, shape: Shape): void {
    // A function of the program is what it is.
    if (atom.kind === "variable" && (this.shapes.has(atom.name) || !this.shaper.has(atom.name)))
      this.shapes.set(atom.name, meet(this.shapes.get(atom.name) ?? any, shape));
    if (atom.kind !== "tuple") return;
    const of = meant(shape);
    for (const [at, item] of atom.items.entries())
      this.learn(item, of.kind === "tuple" ? (of.items[at] ?? any) : itemOf(of));
  }
  private setTo(name: string, shape: Shape): void {
    const before = this.sets.get(name) ?? none;
    const isNarrow = before.kind === "named" || isSame(before, nat);
    const isLeft = isNarrow && shape.kind !== "none" && !isSame(before, shape);
    const isNumber = isInteger(meant(before)) && isInteger(meant(shape));
    const { stays, left } = this.shaper.varTypes;
    const isStill = isLeft && isNumber && stays.has(name);
    if (isLeft && isNumber) left.add(name);
    this.sets.set(name, isStill ? before : cut(join(before, shape)));
  }
  /** What is learnt in a branch of a name from outside isn't so after it. */
  private apart(part: () => Shape): Shape {
    const before = new Map(this.shapes);
    const shape = part();
    for (const [name, was] of before) this.shapes.set(name, was);
    return shape;
  }
  visit(part: Expression): Shape {
    switch (part.kind) {
      case "compare":
      case "arithmetic": {
        const [left, right] = [this.ofAtom(part.left), this.ofAtom(part.right)];
        if (part.kind === "arithmetic" && part.operator === "+") return plus(left, right);
        this.learn(part.left, int);
        this.learn(part.right, int);
        const isProduct = part.kind === "arithmetic" && part.operator === "*";
        if (isProduct) return [left, right].some((each) => meant(each).kind !== "nat") ? int : nat;
        if (part.kind === "arithmetic") return int;
        // `n >= 0` in a type, and `0 <= n`.
        const isMore = part.operator === ">=" || part.operator === ">";
        const [more, less] = isMore ? [part.left, part.right] : [part.right, part.left];
        if (less.kind === "integer" && less.value >= 0n) this.learn(more, nat);
        return this.ofAtom(part.left);
      }
      case "apply": {
        const { callee, argument } = part;
        const of = this.ofAtom(callee);
        if (of.kind === "none") return none;
        if (isTuple(of)) {
          const whole = meant(of);
          const at = argument.kind === "integer" ? Number(argument.value) : undefined;
          this.learn(argument, int);
          return whole.kind === "tuple" && at !== undefined
            ? (whole.items[at] ?? any)
            : itemOf(whole);
        }
        const shape = this.shaper.ofCall(callee, this.ofAtom(argument), this.shapes);
        // If the call has an answer, the function takes this argument.
        this.learn(argument, this.types(callee));
        return shape;
      }
      case "ofType":
        return any;
      case "equal": {
        const shape = this.visit(part.right);
        this.learn(part.left, shape);
        const both = this.ofAtom(part.left);
        const value = lastOf(part.right);
        if (value !== null) this.learn(value, both);
        return meet(shape, both);
      }
      case "exists":
        return this.visit(part.body);
      case "sequence":
        this.visit(part.first);
        return this.visit(part.second);
      case "ascription":
        this.visit(part.body);
        return this.types(part.type);
      case "choice":
        return join(
          this.apart(() => this.visit(part.left)),
          this.apart(() => this.visit(part.right)),
        );
      case "if":
        return join(
          this.apart(() => {
            this.visit(part.condition);
            return this.visit(part.thenBody);
          }),
          this.apart(() => this.visit(part.elseBody)),
        );
      case "for": {
        const items = wholeTuple(part.condition);
        const shape = this.apart(() => {
          this.visit(part.condition);
          return this.visit(part.body);
        });
        // What every round asks of its item is so of all items.
        if (items !== null) this.learn(items.tuple, list(this.shapes.get(items.name) ?? any));
        return list(shape);
      }
      case "all":
        return list(this.apart(() => this.visit(part.body)));
      case "one":
      case "check":
        return this.visit(part.body);
      case "var":
        this.setTo(part.name, this.visit(part.value));
        return this.visit(part.body);
      case "set":
        this.setTo(part.name, this.visit(part.value));
        return list(none);
      case "fail":
        return none;
      default:
        return this.ofAtom(part);
    }
  }
}
/** Whether the parser reads it as a name. */
const isPlain = (name: string): boolean => /^[A-Za-z_]\w*$/.test(name);
/** Whether all of it is known. */
export function isClear(shape: Shape): boolean {
  switch (shape.kind) {
    case "list":
      return isClear(shape.item);
    case "tuple":
      return shape.items.every(isClear);
    case "function":
      return isClear(shape.takes) && isClear(shape.gives);
    default:
      return shape.kind !== "any" && shape.kind !== "none";
  }
}
/** The value that this gives, if it is written there. */
function lastOf(part: Expression): Atom | null {
  switch (part.kind) {
    case "exists":
    case "check":
    case "ascription":
    case "var":
      return lastOf(part.body);
    case "sequence": {
      const last = lastOf(part.second);
      // The parser gives the value a name first, as in `'u1 = x; 'u1`.
      const { first } = part;
      const isNamed = first.kind === "equal" && first.left.kind === "variable";
      return isNamed &&
        last?.kind === "variable" &&
        "name" in first.left &&
        first.left.name === last.name
        ? (lastOf(first.right) ?? last)
        : last;
    }
    case "equal":
      return lastOf(part.right) ?? part.left;
    case "apply":
      return part.typeCheck === true ? part.argument : null;
    case "variable":
    case "current":
    case "tuple":
      return part;
    default:
      return null;
  }
}
function declaredRange(lambda: Lambda): Atom | null {
  let { rest } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  while (rest.kind === "exists" || rest.kind === "sequence")
    rest = rest.kind === "exists" ? rest.body : rest.second;
  return rest.kind === "ascription" ? rest.type : null;
}
/** Whether this var is counted with. Of `a + b` that isn't clear, as tuples are joined like that. */
const isCounted = (name: string, expression: Expression): boolean =>
  ((expression.kind === "compare" ||
    (expression.kind === "arithmetic" && expression.operator !== "+")) &&
    [expression.left, expression.right].some(
      (side) => side.kind === "current" && side.name === name,
    )) ||
  subexpressions(expression).some((part) => isCounted(name, part));

/** A tuple of any length with what this one has, as a loop goes through it. */
export const asList = (shape: Shape): Shape =>
  shape.kind === "tuple" ? list(itemOf(shape)) : isTuple(shape) ? shape : list(any);
/** A list of the values of several names. */
export const listOfAll = (shapes: readonly Shape[]): Shape => {
  const [only] = shapes;
  return list(shapes.length === 1 && only !== undefined ? only : { kind: "tuple", items: shapes });
};
/** The type that accepts what is of this shape. */
export function typeOf(shape: Shape): Atom {
  const text = typeText(shape);
  if (text.startsWith("type{")) return typeFrom(text);
  if (shape.kind === "named") return { kind: "variable", name: shape.type };
  return { kind: "builtin", name: builtinOf(shape) };
}
/** The type for shapes that need no more than that. */
function builtinOf(shape: Shape): "int" | "char" | "any" | "tuple" | "string" {
  switch (shape.kind) {
    case "int":
    case "char":
      return shape.kind;
    case "list":
      return shape.item.kind === "char" ? "string" : "tuple";
    default:
      return "any";
  }
}
function typeText(shape: Shape, depth = 0): string {
  switch (shape.kind) {
    case "nat":
      return "type{i: int where i >= 0}";
    case "int":
    case "char":
    case "any":
    case "none":
    case "function":
      return builtinOf(shape);
    case "named":
      return shape.type;
    case "list": {
      if (shape.item.kind === "char" || testsOf(shape.item, "item").length === 0)
        return builtinOf(shape);
      const name = `items${depth}`;
      return `type{${name}: tuple where ${testsOf(shape, name, depth).at(-1) ?? "0"}}`;
    }
    case "tuple": {
      if (shape.items.length === 0) return "type{items: tuple where items = ()}";
      const items = shape.items.map((item) => `:${typeText(item, depth + 1)}`);
      return `type{(${items.join(", ")}${items.length === 1 ? "," : ""})}`;
    }
  }
}
/** The steps that test a name. */
function testsOf(shape: Shape, name: string, depth = 0): readonly string[] {
  switch (shape.kind) {
    case "any":
    case "none":
    case "function":
      return [];
    case "int":
    case "char":
      return [`${shape.kind}[${name}]`];
    case "nat":
      return [`int[${name}]`, `${name} >= 0`];
    case "list": {
      // Written as programs write it, as that is what a declared type asks for.
      if (shape.item.kind === "char") return [`string[${name}]`];
      const item = `item${depth}`;
      const tests = testsOf(shape.item, item, depth + 1);
      const loop = `for (${item}: ${name}) { ${tests.join("; ")} }`;
      return [`tuple[${name}]`, ...(tests.length === 0 ? [] : [loop])];
    }
    case "named":
    case "tuple":
      return [`${typeText(shape, depth)}[${name}]`];
  }
}
