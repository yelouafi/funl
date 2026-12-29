// Read types, and the patterns of parameters, as claims about values.
//
// `nat(n: int)<decides> := { n >= 0; n }` says that n is an integer and that
// 0 is at most n. A pattern with a choice, `x := (3 | 4)`, gives several
// readings, and accepts a value if one of them does.
import type { Atom, Expression } from "../../src/index.ts";
import type { Claim, Term } from "./core.ts";
import { argumentNames, bind, closureOf, parameterName, staticOf } from "./meaning.ts";
import type { Closure, Conditions, Lambda, Scope, Static } from "./meaning.ts";
import { constant, each, integer, moveClaim, outside, place } from "./claims.ts";
import { Unsupported } from "./unsupported.ts";

export interface Reading {
  readonly value: Term;
  readonly claims: Conditions;
  /** What the names stand for, apart from those that are functions. */
  readonly known: ReadonlyMap<string, Term>;
  /**
   * Whether only one reading will do. A function that has several, for an `if`
   * or a choice in it, is then taken as a type of its own.
   */
  readonly single?: boolean;
  readonly typeOf: TypeOf;
}
/** A function that is taken as a type for what it accepts. */
interface OwnType {
  readonly by: string;
  readonly arity: number;
  readonly lambda: Lambda;
}
/** Makes a type of a function without a name, such as `list[int]`. */
export type TypeOf = (closure: Closure) => OwnType | null;
type Known = Omit<Reading, "value">;

/** A name that a later match gives a value to. */
class Later extends Unsupported {}

function and(known: Known, ...claims: readonly Claim[]): Known {
  if (claims.some((claim) => moveClaim(claim, place) === null))
    throw new Unsupported("the result of a type that does not return its argument");
  return { ...known, claims: [...known.claims, ...claims] };
}
const name = (known: Known, variable: string, term: Term): Known => ({
  ...known,
  known: new Map(known.known).set(variable, term),
});
const negated = (claim: Claim): Claim => ({ ...claim, truth: !claim.truth });
/** One reading for each way that some claim fails after those before it. */
export const failures = (claims: Conditions): readonly Conditions[] =>
  claims.map((claim, at) => [...claims.slice(0, at), negated(claim)]);

export function read(expression: Expression, scope: Scope, known: Known): readonly Reading[] {
  switch (expression.kind) {
    case "variable": {
      const term = known.known.get(expression.name);
      if (term !== undefined) return [{ ...known, value: term }];
      const meaning = scope.get(expression.name);
      if (meaning !== undefined && typeof meaning !== "number" && meaning.kind === "constant")
        return read(meaning.value, meaning.scope, known);
      throw new Later("a type that depends on an outer value");
    }
    case "integer":
      return [{ ...known, value: constant(expression.value) }];
    case "tuple":
      return readAll(expression.items, scope, known).map(({ values, ...rest }) => ({
        ...rest,
        value: { kind: "tuple", items: values },
      }));
    case "exists":
    case "sequence":
      return readBlock(expression, scope, known);
    case "equal":
      return equal(expression.left, expression.right, scope, known);
    case "choice":
      return [...read(expression.left, scope, known), ...read(expression.right, scope, known)];
    case "fail":
      return [];
    case "if": {
      const conditions = read(expression.condition, scope, known);
      const [only] = conditions;
      if (only === undefined) return read(expression.elseBody, scope, known);
      if (conditions.length > 1) throw new Unsupported("this type");
      const tested = only.claims.slice(known.claims.length);
      return [
        ...read(expression.thenBody, scope, only),
        ...failures(tested).flatMap((claims) =>
          read(expression.elseBody, scope, and(known, ...claims)),
        ),
      ];
    }
    case "arithmetic":
      return readAll([expression.left, expression.right], scope, known).map(
        ({ values: [left = constant(0n), right = constant(0n)], ...rest }) => ({
          ...rest,
          value: { kind: "arithmetic", operator: expression.operator, left, right },
        }),
      );
    case "compare":
      return readAll([expression.left, expression.right], scope, known).map(
        ({ values: [left = constant(0n), right = constant(0n)], ...rest }) => ({
          ...and(rest, compared(expression.operator, left, right)),
          value: left,
        }),
      );
    case "for":
      return [everyItem(expression, scope, known)];
    case "ascription":
    case "check":
      return read(expression.body, scope, known);
    case "ofType":
      return accept(staticOf(expression.type, scope), expression.value, scope, known);
    case "apply":
      return accept(staticOf(expression.callee, scope), expression.argument, scope, known);
    default:
      throw new Unsupported("this type");
  }
}
/**
 * The matches of a block in any order that works: `{ x > 7; x: int }` says
 * what x is after it is used.
 */
function readBlock(block: Expression, scope: Scope, before: Known): readonly Reading[] {
  const names = new Set<string>();
  const matches: Expression[] = [];
  let rest = block;
  for (;;) {
    if (rest.kind === "exists") {
      if (names.has(rest.name)) throw new Unsupported("a name declared twice");
      names.add(rest.name);
      rest = rest.body;
    } else if (rest.kind === "sequence") {
      matches.push(rest.first);
      rest = rest.second;
    } else break;
  }
  const outer = new Map([...before.known].filter(([variable]) => !names.has(variable)));
  const { others, inside } = nameFunctions(matches, names, scope);
  return readMatches(others, inside, { ...before, known: outer }).flatMap((after) =>
    read(rest, inside, after),
  );
}
/**
 * Matches that only name a function, as in `{ t = list[int]; t[x] }`, have no
 * place in a claim. They go into the scope.
 */
export function nameFunctions(
  matches: readonly Expression[],
  declared: ReadonlySet<string>,
  outer: Scope,
): { others: readonly Expression[]; inside: Scope } {
  let others = matches;
  let inside = outer;
  const named = new Set<string>();
  for (;;) {
    const at = others.findIndex(
      (match) =>
        match.kind === "equal" &&
        match.left.kind === "variable" &&
        declared.has(match.left.name) &&
        !named.has(match.left.name) &&
        staticOf(match.right, inside) !== null,
    );
    const match = others[at];
    if (match?.kind !== "equal" || match.left.kind !== "variable") return { others, inside };
    const { name: function_ } = match.left;
    const value = staticOf(match.right, inside);
    if (value === null) return { others, inside };
    named.add(function_);
    inside = bind(inside, function_, value);
    others = others.filter((each) => each !== match);
  }
}
export function readMatches(
  matches: readonly Expression[],
  scope: Scope,
  known: Known,
): readonly Known[] {
  if (matches.length === 0) return [known];
  let postponed: Later | undefined;
  for (const [at, match] of matches.entries()) {
    try {
      const others = matches.filter((_, other) => other !== at);
      return read(match, scope, known).flatMap((reading) => readMatches(others, scope, reading));
    } catch (error) {
      if (!(error instanceof Later)) throw error;
      postponed ??= error;
    }
  }
  throw postponed ?? new Unsupported("this type");
}
function readAll(
  expressions: readonly Expression[],
  scope: Scope,
  known: Known,
): readonly (Known & { readonly values: readonly Term[] })[] {
  let readings: (Known & { readonly values: readonly Term[] })[] = [{ ...known, values: [] }];
  for (const expression of expressions)
    readings = readings.flatMap(({ values, ...rest }) =>
      read(expression, scope, rest).map(({ value, ...next }) => ({
        ...next,
        values: [...values, value],
      })),
    );
  return readings;
}

/** The value of `type[argument]`, and when there is one. */
function accept(
  type: Static | null,
  argument: Atom,
  scope: Scope,
  known: Known,
): readonly Reading[] {
  if (type === null) throw new Unsupported("a type that is computed");
  return read(argument, scope, known).flatMap((given): readonly Reading[] => {
    const { value } = given;
    if (type.kind === "builtin") {
      switch (type.name) {
        case "int":
          return [{ ...and(given, { kind: "integer", of: value, truth: true }), value }];
        case "tuple":
          return [{ ...and(given, { kind: "integer", of: value, truth: false }), value }];
        case "any":
          return [given];
        default:
          throw new Unsupported(`the type ${type.name}`);
      }
    }
    const closure = closureOf(type);
    if (closure === null) return [ownType(type, given)];
    const { lambda } = closure;
    // A type written in place, like `(r: int) => { r > n; r }`, sees the names here.
    const seen = closure.scope === scope ? given.known : [];
    const inside: Known = {
      ...given,
      known: new Map([...seen, [parameterName(lambda), value] as const]),
    };
    try {
      const readings = read(lambda.body, closure.scope, inside);
      if (given.single === true && readings.length > 1 && type.kind === "definition")
        return [ownType(type, given)];
      return readings.map(({ claims, value: result }) => ({ ...given, claims, value: result }));
    } catch (error) {
      if (!(error instanceof Unsupported)) throw error;
      if (type.kind !== "definition" && type.kind !== "closure") throw error;
      return [ownType(type, given)];
    }
  });
}
/**
 * A function of the program as a type, when it does not come down to other
 * claims: it calls itself, for example. All that is said then is that it
 * accepts the value. The core looks into its body where that matters.
 */
function ownType(type: Static, given: Reading): Reading {
  if (type.kind === "self") throw new Unsupported("a type that is used to define itself");
  const own = type.kind === "closure" ? given.typeOf(type) : ownDefinition(type);
  if (own === null) throw new Unsupported("this type");
  const { by, arity, lambda } = own;
  const { value } = given;
  const args = arity === 1 ? [value] : value.kind === "tuple" ? value.items : [];
  if (args.length !== arity) throw new Unsupported("a type of several arguments, given one value");
  const result: Term = {
    kind: "result",
    call: { callee: by, args: [...args, null], answer: "first" },
    place: arity,
  };
  return {
    ...and(given, { kind: "accepted", by, args, truth: true }),
    value: arity === 1 && returnsArgument(lambda) ? value : result,
  };
}
function ownDefinition(type: Static): OwnType | null {
  if (type.kind !== "definition" || type.assumed.length > 0 || type.count === "iterates")
    return null;
  return { by: type.name, arity: type.arity, lambda: type.lambda };
}
/**
 * Whether every way through a function seems to end with all that it is given
 * or, if `which` says so, with the argument at that place or with any argument.
 * This only says what is worth trying: `prove.ts` checks that it is so.
 */
export function returnsArgument(lambda: Lambda, which?: number | "any"): boolean {
  const parameter = parameterName(lambda);
  // Only of several arguments the parameter is a tuple with a name for each.
  const isEach = which !== undefined && argumentNames(lambda).length > 1;
  const ends = (body: Expression, names: ReadonlySet<string>): boolean => {
    switch (body.kind) {
      case "variable":
        return names.has(body.name);
      case "exists":
        return ends(body.body, new Set([...names].filter((each) => each !== body.name)));
      case "sequence": {
        const { first, second } = body;
        if (first.kind !== "equal" || first.left.kind !== "variable") return ends(second, names);
        const { left, right } = first;
        const known = [...names];
        if (ends(right, names)) known.push(left.name);
        // `(a, b)` as the pattern of the parameter names each argument.
        if (isEach && left.name === parameter && right.kind === "tuple")
          known.push(
            ...right.items.flatMap((item, at) =>
              item.kind === "variable" && (which === "any" || which === at) ? item.name : [],
            ),
          );
        return ends(second, new Set(known));
      }
      case "apply":
        return (
          body.callee.kind === "builtin" &&
          ["int", "char", "string", "tuple", "any"].includes(body.callee.name) &&
          ends(body.argument, names)
        );
      case "if": {
        // What the condition declares is another name in what follows it.
        const inside = new Set(names);
        for (let part = body.condition; ;) {
          if (part.kind === "exists") {
            inside.delete(part.name);
            part = part.body;
          } else if (part.kind === "sequence") part = part.second;
          else break;
        }
        return ends(body.thenBody, inside) && ends(body.elseBody, names);
      }
      case "choice":
        return ends(body.left, names) && ends(body.right, names);
      case "fail":
        return true;
      default:
        return false;
    }
  };
  return ends(lambda.body, new Set(isEach ? [] : [parameter]));
}

function equal(left: Atom, right: Expression, scope: Scope, known: Known): readonly Reading[] {
  if (left.kind === "variable" && !known.known.has(left.name)) {
    // A name for a function has no place in a claim.
    if (staticOf(right, scope) !== null) throw new Unsupported("this type");
    return read(right, scope, known).map((reading) => ({
      ...name(reading, left.name, reading.value),
      value: reading.value,
    }));
  }
  return read(left, scope, known).flatMap((reading) => {
    const { value } = reading;
    if (right.kind === "tuple")
      return split(value, right.items, scope, reading).map((rest) => ({ ...rest, value }));
    return read(right, scope, reading).map((other) => ({
      ...and(other, { kind: "equal", left: value, right: other.value, truth: true }),
      value,
    }));
  });
}
/** Take a tuple apart: names that are new get its items. */
function split(whole: Term, items: readonly Atom[], scope: Scope, known: Known): readonly Known[] {
  let readings: readonly Known[] = [known];
  if (whole.kind !== "tuple") {
    const length: Term = { kind: "length", of: whole };
    readings = [
      and(
        known,
        { kind: "integer", of: whole, truth: false },
        { kind: "equal", left: length, right: constant(BigInt(items.length)), truth: true },
      ),
    ];
  } else if (whole.items.length !== items.length) return [];
  for (const [at, item] of items.entries()) {
    const index = constant(BigInt(at));
    const part: Term =
      (whole.kind === "tuple" ? whole.items[at] : undefined) ??
      ({ kind: "part", tuple: whole, index } as const);
    readings = readings.flatMap((reading) => {
      if (item.kind === "variable" && !reading.known.has(item.name))
        return [name(reading, item.name, part)];
      return read(item, scope, reading).map((other) =>
        and(other, { kind: "equal", left: part, right: other.value, truth: true }),
      );
    });
  }
  return readings;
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

/** `for (x: xs) { t[x] }`: xs is a tuple, and t accepts every item. */
function everyItem(
  { condition, body, input }: Extract<Expression, { readonly kind: "for" }>,
  scope: Scope,
  known: Known,
): Reading {
  const item = wholeTuple(condition);
  if (item === null) throw new Unsupported("this type");
  const [whole, ...others] = read(item.tuple, scope, known);
  if (whole === undefined || others.length > 0) throw new Unsupported("this type");
  const outer = [...known.known].map(([name, term]) => [name, outside(term)] as const);
  const names = new Map([...outer, [item.name, place(0)] as const]);
  // A for that is matched against a value names each item of it.
  const readings = read(body, scope, { claims: [], known: names, typeOf: known.typeOf });
  const [only] = readings;
  if (only === undefined || readings.length > 1) throw new Unsupported("this type");
  const result = input === undefined ? only.value : only.known.get(input.item);
  if (result?.kind !== "place" || result.place !== 0) throw new Unsupported("this type");
  const { value } = whole;
  return {
    ...and(whole, integer(value, false), ...only.claims.map((claim) => each(value, claim))),
    value,
  };
}
/** The tuple and the name in a condition that is just `x: xs`. */
function wholeTuple(condition: Expression): { tuple: Atom; name: string } | null {
  if (condition.kind !== "exists" || condition.body.kind !== "exists") return null;
  const { name: item, body: inner } = condition;
  const { name: index, body } = inner;
  if (body.kind !== "equal" || body.left.kind !== "variable" || body.left.name !== item)
    return null;
  const { right } = body;
  if (right.kind !== "apply" || right.argument.kind !== "variable") return null;
  if (right.argument.name !== index || right.callee.kind !== "variable") return null;
  return right.callee.name === index || right.callee.name === item
    ? null
    : { tuple: right.callee, name: item };
}

/** The readings of `check`, a type's body, when `input` names the value. */
export function rangeOf(
  { range }: Lambda,
  scope: Scope,
  { known, typeOf }: Known,
  result: Term,
): readonly Conditions[] {
  if (range === undefined) return [[]];
  const names = new Map(known).set(range.input, result);
  const readings = read(range.check, scope, { claims: [], known: names, single: true, typeOf });
  return readings.map(({ claims }) => claims);
}
