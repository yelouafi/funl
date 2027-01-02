// Read types, and the patterns of parameters, as claims about values.
//
// `nat(n: int)<decides> := { n >= 0; n }` says that n is an integer and that
// 0 is at most n. A pattern with a choice, `x := (3 | 4)`, gives several
// readings, and accepts a value if one of them does.
import { freeVariables } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import type { Claim, Operator, Term } from "./core.ts";
import { argumentNames, closureOf, parameterName, staticOf, valueOf } from "./meaning.ts";
import type {
  Closure,
  Conditions,
  Items,
  Lambda,
  Meaning,
  Scope,
  Static,
  Value,
} from "./meaning.ts";
import {
  aTuple,
  atMost,
  character,
  constant,
  each,
  equal as isEqual,
  integer,
  length,
  moveClaim,
  moveTerm,
  outsideBy,
  place,
  same,
} from "./claims.ts";
import { wholeTuple } from "./program.ts";
import { locating, Unsupported } from "./unsupported.ts";

export interface Reading {
  readonly value: Term;
  readonly claims: Conditions;
  /** What the names stand for, apart from those that are functions. */
  readonly known: ReadonlyMap<string, Term>;
  /** The names of functions, such as t in `{ t = list[int]; t[x] }`. */
  readonly functions: ReadonlyMap<string, Static | Items>;
  /** Arguments that are functions, which are only known in a call. */
  readonly givenFunctions: readonly Term[];
  /** How many claims about the items of tuples this one is inside of. */
  readonly depth: number;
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
  /** What it uses besides its arguments, as n for `upto[n]`. */
  readonly captured: readonly Term[];
  /** Those that have to be integers. For others it says nothing. */
  readonly numbers: readonly Term[];
}
/** Makes a type of a function without a name, such as `list[int]`. */
export type TypeOf = (closure: Closure, depth: number) => OwnType | null;
type Known = Omit<Reading, "value">;
/** Where reading starts: with names for values, and nothing said about them. */
export const nothingSaid = (
  known: ReadonlyMap<string, Term>,
  typeOf: TypeOf,
  givenFunctions: readonly Term[] = [],
): Known => ({
  claims: [],
  known,
  givenFunctions,
  functions: new Map(),
  depth: 0,
  typeOf,
});
/** The scope of a type that is written here, which may use all that is known. */
function seenFrom(scope: Scope, { known, functions, depth }: Known): Scope {
  const values = [...known].map(([variable, term]): readonly [string, Value] => [
    variable,
    { kind: "value", term, depth },
  ]);
  const named = [...functions].flatMap(([variable, value]) =>
    value.kind === "items" ? [] : [[variable, value] as const],
  );
  return new Map<string, Meaning>([...scope, ...values, ...named]);
}

/** A name that a later match gives a value to. */
class Later extends Unsupported {}
/** Alternatives that would make too many together: five dice have 6 * 6 * 6 * 6 * 6. */
export class TooMany extends Unsupported {}
const mostTogether = 64;
function limited<Kind>(readings: readonly Kind[]): readonly Kind[] {
  if (readings.length > mostTogether) throw new TooMany("this many alternatives together");
  return readings;
}

function and(known: Known, ...claims: readonly Claim[]): Known {
  if (claims.some((claim) => moveClaim(claim, place) === null))
    throw new Unsupported("the value of a call, used in a type");
  // That a value is itself says nothing.
  const news = claims.filter((claim) => claim.kind !== "equal" || !same(claim.left, claim.right));
  return { ...known, claims: [...known.claims, ...news] };
}
const name = (known: Known, variable: string, term: Term): Known => ({
  ...known,
  known: new Map(known.known).set(variable, term),
});
/** The result of an operation, worked out if both sides are constants. */
function arithmetic(operator: Operator, left: Term, right: Term): Term {
  if (left.kind !== "constant" || right.kind !== "constant")
    return { kind: "arithmetic", operator, left, right };
  switch (operator) {
    case "+":
      return constant(left.value + right.value);
    case "-":
      return constant(left.value - right.value);
    case "*":
      return constant(left.value * right.value);
  }
}
/** Whether a value is said to be a tuple, so that `+` joins it with another. */
const isTuple = (term: Term, claims: Conditions): boolean =>
  ["tuple", "join", "rest"].includes(term.kind) ||
  aTuple(term).every((wanted) => claims.some((claim) => same(claim, wanted)));
const negated = (claim: Claim): Claim => ({ ...claim, truth: !claim.truth });
/** One reading for each way that some claim fails after those before it. */
export const failures = (claims: Conditions): readonly Conditions[] =>
  claims.map((claim, at) => [...claims.slice(0, at), negated(claim)]);

export const read = (expression: Expression, scope: Scope, known: Known): readonly Reading[] =>
  locating(expression.source, () => readHere(expression, scope, known));
function readHere(expression: Expression, scope: Scope, known: Known): readonly Reading[] {
  switch (expression.kind) {
    case "variable": {
      const term = known.known.get(expression.name);
      if (term !== undefined) return [{ ...known, value: term }];
      const meaning = scope.get(expression.name);
      if (typeof meaning === "object" && meaning.kind === "constant")
        return read(meaning.value, meaning.scope, known);
      const value = meaning === undefined ? null : valueOf(meaning);
      if (value !== null)
        return [{ ...known, value: outsideBy(known.depth - value.depth, value.term) }];
      throw new Later("a type that depends on an outer value");
    }
    case "integer":
      return [{ ...known, value: constant(expression.value) }];
    case "char":
      return [{ ...known, value: { kind: "letter", letter: { letter: expression.value } } }];
    case "tuple":
      return readAll(expression.items, scope, known).map(({ values, ...rest }) => ({
        ...rest,
        value: wholeOfParts(values, rest.claims) ?? { kind: "tuple", items: values },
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
      // A condition tests the names from outside of it, and never defines one.
      if ([...freeVariables(expression.condition)].some((each) => isOpen(each, scope, known)))
        throw new Later("a condition on a value that is not known yet");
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
          value:
            expression.operator === "+" && [left, right].some((side) => isTuple(side, rest.claims))
              ? { kind: "join", left, right }
              : arithmetic(expression.operator, left, right),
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
      return readFunction(expression.type, scope, known).flatMap(({ found, ...after }) =>
        accept(found, expression.value, scope, after),
      );
    case "apply":
      if (isValue(expression.callee, scope, known))
        return readAll([expression.callee, expression.argument], scope, known).flatMap(
          ({ values: [tuple = constant(0n), index = constant(0n)], ...rest }) =>
            itemAt(tuple, index, rest),
        );
      return readFunction(expression.callee, scope, known).flatMap(({ found, ...after }) =>
        accept(found, expression.argument, scope, after),
      );
    default:
      throw new Unsupported("this type");
  }
}
/** Whether a name stands for a value, so that `h[0]` in a type is an item of it. */
function isValue(atom: Atom, scope: Scope, known: Known): boolean {
  if (atom.kind !== "variable" || known.functions.has(atom.name)) return false;
  if (known.known.has(atom.name)) return true;
  const meaning = scope.get(atom.name);
  return meaning !== undefined && valueOf(meaning) !== null;
}
const partOf = (tuple: Term, at: number): Term => ({
  kind: "part",
  tuple,
  index: constant(BigInt(at)),
});
/** That a value is a tuple with this many items. */
const isOfLength = (whole: Term, items: number): readonly Claim[] => [
  ...aTuple(whole),
  hasLength(whole, items),
];
const hasLength = (whole: Term, items: number): Claim =>
  isEqual(length(whole), constant(BigInt(items)));
/** t for `(t[0], t[1])`, if the length of t is said to be 2. */
function wholeOfParts(items: readonly Term[], claims: Conditions): Term | null {
  const [first] = items;
  if (first?.kind !== "part") return null;
  const { tuple } = first;
  const isWhole =
    items.every((item, at) => same(item, partOf(tuple, at))) &&
    claims.some((claim) => same(claim, hasLength(tuple, items.length)));
  return isWhole ? tuple : null;
}
/** The item of a tuple, and when there is one. */
function itemAt(tuple: Term, index: Term, known: Known): readonly Reading[] {
  if (known.givenFunctions.some((each) => same(outsideBy(known.depth, each), tuple)))
    throw new Unsupported("a type that is only known in a call");
  if (tuple.kind === "tuple" && index.kind === "constant") {
    const item = index.value < 0n ? undefined : tuple.items[Number(index.value)];
    return item === undefined ? [] : [{ ...known, value: item }];
  }
  const isPlace = index.kind === "constant" && index.value >= 0n;
  const isThere = [
    ...aTuple(tuple),
    ...(isPlace ? [] : [integer(index), atMost(constant(0n), index)]),
    atMost({ kind: "length", of: tuple }, index, false),
  ];
  return [{ ...and(known, ...isThere), value: { kind: "part", tuple, index } }];
}
/**
 * The matches of a block in any order that works: `{ x > 7; x: int }` says
 * what x is after it is used.
 */
const readBlock = (block: Expression, scope: Scope, before: Known): readonly Reading[] => {
  const { rest, inside, readings } = enterBlock(block, scope, before);
  return readings.flatMap((after) => read(rest, inside, after));
};
interface Block {
  /** What the block ends with. */
  readonly rest: Expression;
  readonly inside: Scope;
  readonly readings: readonly Known[];
}
function enterBlock(block: Expression, scope: Scope, before: Known): Block {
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
  const isOuter = ([variable]: readonly [string, unknown]): boolean => !names.has(variable);
  const outer = {
    ...before,
    known: new Map([...before.known].filter(isOuter)),
    functions: new Map([...before.functions].filter(isOuter)),
  };
  const inside = new Map([...scope].filter(isOuter));
  return { rest, inside, readings: readMatches(matches, inside, outer) };
}
type FoundFunction = Known & { readonly found: Static };
/**
 * The function that an expression gives, and what has to hold for that:
 * `upto[n]` is a function only if n is an integer. That can't be left out. For
 * `if (upto[n][x]) then { fail } else { x }` it is one of the reasons why x is
 * accepted.
 */
function readFunction(
  expression: Expression,
  scope: Scope,
  known: Known,
): readonly FoundFunction[] {
  const found = staticOf(expression, seenFrom(scope, known));
  if (found !== null) return [{ ...known, found }];
  // The names in it are not known outside.
  const after = (all: readonly FoundFunction[]): readonly FoundFunction[] =>
    all.map((each) => ({ ...known, claims: each.claims, found: each.found }));
  if (expression.kind === "exists" || expression.kind === "sequence") {
    const { rest, inside, readings } = enterBlock(expression, scope, known);
    return after(readings.flatMap((each) => readFunction(rest, inside, each)));
  }
  // `vec(int, n)` checks that there is one answer, which a function that is found is.
  if (expression.kind === "check") return readFunction(expression.body, scope, known);
  if (expression.kind !== "apply") throw new Later("a type that is computed");
  return after(
    readFunction(expression.callee, scope, known).flatMap(({ found: maker, ...made }) => {
      const closure = closureOf(maker);
      if (closure === null) throw new Unsupported("a type that is computed");
      const parameter = parameterName(closure.lambda);
      return readArgument(expression.argument, scope, made).flatMap(({ claims, item }) => {
        const inside: Known = {
          ...made,
          claims,
          known: new Map(item.kind === "value" ? [[parameter, item.term]] : []),
          functions: new Map(item.kind === "value" ? [] : [[parameter, item]]),
        };
        return readFunction(closure.lambda.body, closure.scope, inside);
      });
    }),
  );
}
type FoundItem = Known & { readonly item: Static | Items | Value };
/** An argument that may be a function, a value, or a tuple of both. */
function readArgument(argument: Expression, scope: Scope, known: Known): readonly FoundItem[] {
  if (argument.kind !== "tuple") {
    const found = staticOf(argument, seenFrom(scope, known));
    if (found !== null) return [{ ...known, item: found }];
    return read(argument, scope, known).map(({ value, ...after }) => ({
      ...after,
      item: { kind: "value", term: value, depth: after.depth },
    }));
  }
  let readings: readonly (Known & { readonly items: readonly FoundItem["item"][] })[] = [
    { ...known, items: [] },
  ];
  for (const part of argument.items)
    readings = readings.flatMap(({ items, ...before }) =>
      readArgument(part, scope, before).map(({ item, ...after }) => ({
        ...after,
        items: [...items, item],
      })),
    );
  return readings.map(({ items, ...after }) => {
    const terms = items.flatMap((item) => (item.kind === "value" ? item.term : []));
    const isValue = terms.length === items.length;
    return {
      ...after,
      item: isValue
        ? { kind: "value", term: { kind: "tuple", items: terms }, depth: after.depth }
        : { kind: "items", items },
    };
  });
}
/**
 * Whether a call gives a function, going by what the text ends with. This only
 * chooses how to read it: a value read as a function, or a function as a value,
 * is a type that isn't covered.
 */
function givesFunction(expression: Expression, scope: Scope): boolean {
  if (staticOf(expression, scope) !== null) return true;
  if (expression.kind === "check") return givesFunction(expression.body, scope);
  if (expression.kind !== "apply") return false;
  const maker = staticOf(expression.callee, scope);
  const closure = maker === null ? null : closureOf(maker);
  if (closure === null) return false;
  const matches: Expression[] = [];
  let rest = closure.lambda.body;
  for (;;) {
    const { kind } = rest;
    if (rest.kind === "exists") rest = rest.body;
    else if (rest.kind === "sequence") {
      matches.push(rest.first);
      rest = rest.second;
    } else if (rest.kind === "variable") {
      const { name: variable } = rest;
      const at = matches.findIndex(
        (match) =>
          match.kind === "equal" && match.left.kind === "variable" && match.left.name === variable,
      );
      const [match] = at < 0 ? [] : matches.splice(at, 1);
      if (match?.kind !== "equal") return false;
      rest = match.right;
    } else return kind === "lambda";
  }
}
/** What can be read of these matches, leaving out those that can't be. */
export function readSome(
  matches: readonly Expression[],
  scope: Scope,
  known: Known,
): readonly Known[] {
  let readings: readonly Known[] = [known];
  const after = (match: Expression): readonly Known[] | null => {
    try {
      return readings.flatMap(
        (reading) => nameFunction(match, scope, reading) ?? read(match, scope, reading),
      );
    } catch (error) {
      if (error instanceof Unsupported) return null;
      throw error;
    }
  };
  let left = matches;
  for (let size = -1; size !== left.length;) {
    size = left.length;
    left = left.filter((match) => {
      const next = after(match);
      if (next !== null) readings = next;
      return next === null;
    });
  }
  return readings;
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
      const named = nameFunction(match, scope, known);
      const readings = named ?? read(match, scope, known);
      return limited(readings.flatMap((after) => readMatches(others, scope, after)));
    } catch (error) {
      if (!(error instanceof Later)) throw error;
      postponed ??= error;
    }
  }
  throw postponed ?? new Unsupported("this type");
}
/** A match that names a function, as `t = list[int]`, or takes a tuple with functions apart. */
function nameFunction(match: Expression, scope: Scope, known: Known): readonly Known[] | null {
  if (match.kind !== "equal" || match.left.kind !== "variable") return null;
  const { name: variable } = match.left;
  if (known.known.has(variable)) return null;
  const { right } = match;
  const whole = known.functions.get(variable);
  if (whole !== undefined) {
    if (whole.kind !== "items" || right.kind !== "tuple")
      throw new Unsupported("a function compared with data");
    if (whole.items.length !== right.items.length) return [];
    let after = known;
    for (const [at, item] of right.items.entries()) {
      const part = whole.items[at] ?? null;
      const isNew =
        item.kind === "variable" && !after.known.has(item.name) && !after.functions.has(item.name);
      if (!isNew || part === null) throw new Unsupported("this type");
      after =
        part.kind === "value"
          ? name(after, item.name, part.term)
          : { ...after, functions: new Map(after.functions).set(item.name, part) };
    }
    return [after];
  }
  const seen = seenFrom(scope, known);
  if (right.kind === "tuple" && right.items.some((item) => staticOf(item, seen) !== null))
    return readArgument(right, scope, known).map(({ item, ...after }) =>
      item.kind === "value"
        ? name(after, variable, item.term)
        : { ...after, functions: new Map(after.functions).set(variable, item) },
    );
  if (!givesFunction(right, seen)) return null;
  return readFunction(right, scope, known).map(({ found, ...after }) => ({
    ...after,
    functions: new Map(after.functions).set(variable, found),
  }));
}
function readAll(
  expressions: readonly Expression[],
  scope: Scope,
  known: Known,
): readonly (Known & { readonly values: readonly Term[] })[] {
  type Values = Known & { readonly values: readonly Term[] };
  let readings: readonly Values[] = [{ ...known, values: [] }];
  for (const expression of expressions)
    readings = limited(
      readings.flatMap(({ values, ...rest }) =>
        read(expression, scope, rest).map(({ value, ...next }) => ({
          ...next,
          values: [...values, value],
        })),
      ),
    );
  return readings;
}

/** The value of `type[argument]`, and when there is one. */
function accept(type: Static, argument: Atom, scope: Scope, known: Known): readonly Reading[] {
  return read(argument, scope, known).flatMap((given): readonly Reading[] => {
    const { value } = given;
    if (type.kind === "builtin") {
      switch (type.name) {
        case "int":
          return [{ ...and(given, { kind: "integer", of: value, truth: true }), value }];
        case "tuple":
          return [{ ...and(given, ...aTuple(value)), value }];
        case "char":
          return [{ ...and(given, character(value)), value }];
        case "any":
          return [given];
        default:
          throw new Unsupported(`the type ${type.name}`);
      }
    }
    const closure = closureOf(type);
    if (closure === null) return [ownType(type, given)];
    const { lambda } = closure;
    const inside: Known = {
      ...given,
      known: new Map([[parameterName(lambda), value]]),
      functions: new Map(),
    };
    try {
      const readings = read(lambda.body, closure.scope, inside);
      // Little is found from what is said of each item of each item, so then the type is named.
      const isLoop = ({ claims }: Reading): boolean =>
        given.depth > 0 &&
        claims.some((claim) => claim.kind === "each" && !given.claims.includes(claim));
      const isNamed = type.kind === "definition" || type.kind === "closure";
      const isOne = given.single === true && readings.length > 1 && type.kind !== "self";
      if (isOne || (isNamed && readings.some(isLoop))) return [ownType(type, given)];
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
  const own = type.kind === "closure" ? given.typeOf(type, given.depth) : ownDefinition(type);
  if (own === null) throw new Unsupported("this type");
  const { by, arity, lambda, captured, numbers } = own;
  // `(n: nat)` is `n := nat[…]`, and it takes the scope to see that this is what was given.
  // The same text may give something else in another scope, or where a name hides `nat`. So this
  // is a guess for each type that is made, and `proveTypes` refuses a type for which it is wrong.
  const scope = closureOf(type)?.scope;
  if (arity === 1 && scope !== undefined && returnsArgument(lambda, undefined, scope))
    seemsToReturn.add(lambda);
  // The relation accepts nothing if one of these is a tuple. The function might.
  if (!numbers.every((term) => isNumber(term, given.claims)))
    throw new Unsupported("a type that depends on a value that may be no integer");
  const { value } = given;
  const apart = arity === 1 ? { ...given, items: [value] } : asItems(given, arity);
  const args = [...apart.items, ...captured];
  const result: Term = {
    kind: "result",
    call: { callee: by, args: [...args, null], answer: "first" },
    place: args.length,
  };
  return {
    ...and(apart, { kind: "accepted", by, args, truth: true }),
    value: returnsArgument(lambda) ? value : result,
  };
}
/** What a type with several parameters says of the one value that it is given. */
function asItems(given: Reading, arity: number): Reading & { readonly items: readonly Term[] } {
  const { value } = given;
  if (value.kind === "tuple") {
    if (value.items.length !== arity)
      throw new Unsupported("a type of several arguments, given another number of them");
    return { ...given, items: value.items };
  }
  const items = Array.from({ length: arity }, (_, at) => partOf(value, at));
  return { ...and(given, ...isOfLength(value, arity)), value, items };
}
/** Whether these claims say that a term is an integer. */
function isNumber(term: Term, claims: Conditions): boolean {
  if (term.kind === "constant") return true;
  if (term.kind === "arithmetic")
    return [term.left, term.right].every((side) => isNumber(side, claims));
  return claims.some((claim) => claim.kind === "integer" && claim.truth && same(claim.of, term));
}
function ownDefinition(type: Static): OwnType | null {
  if (type.kind !== "definition" || type.assumed.length > 0 || type.count === "iterates")
    return null;
  return { by: type.name, arity: type.arity, lambda: type.lambda, captured: [], numbers: [] };
}
/**
 * Functions for which an earlier round has proved that they give back their
 * argument, or the tuple of all their arguments, however they are written: `(int[h], list[t])` for a list `(h, t)`.
 */
export const provedToReturn = new WeakSet<Lambda>();
/** Functions that seem to, if one looks at the types of their parameters as well. */
const seemsToReturn = new WeakSet<Lambda>();
/**
 * Whether every way through a function seems to end with all that it is given
 * or, if `which` says so, with the argument at that place or with any argument.
 * This only says what is worth trying: `prove.ts` checks that it is so.
 */
export function returnsArgument(lambda: Lambda, which?: number | "any", scope?: Scope): boolean {
  const isKnown = provedToReturn.has(lambda) || seemsToReturn.has(lambda);
  if (isKnown && (which === undefined || argumentNames(lambda).length === 1)) return true;
  const parameter = parameterName(lambda);
  // Only of several arguments the parameter is a tuple with a name for each.
  const isEach = which !== undefined && argumentNames(lambda).length > 1;
  const isTest = (callee: Expression): boolean => {
    if (callee.kind === "builtin")
      return ["int", "char", "string", "tuple", "any"].includes(callee.name);
    const meaning = callee.kind === "variable" ? scope?.get(callee.name) : undefined;
    return (
      typeof meaning === "object" &&
      meaning.kind === "definition" &&
      meaning.assumed.length === 0 &&
      returnsArgument(meaning.lambda)
    );
  };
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
        // `x = (y = e)` gives both names the value of e, as `type{u: int where …}` does.
        const named = [left.name];
        let value = right;
        for (; value.kind === "equal" && value.left.kind === "variable"; value = value.right)
          named.push(value.left.name);
        if (ends(value, names)) known.push(...named);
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
        return isTest(body.callee) && ends(body.argument, names);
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

/** Whether a name is declared but nothing is known of it so far. */
const isOpen = (variable: string, scope: Scope, { known, functions }: Known): boolean =>
  !known.has(variable) && !functions.has(variable) && !scope.has(variable);
function equal(left: Atom, right: Expression, scope: Scope, known: Known): readonly Reading[] {
  if (left.kind === "variable" && isOpen(left.name, scope, known)) {
    return read(right, scope, known).map((reading) => ({
      ...name(reading, left.name, reading.value),
      value: reading.value,
    }));
  }
  return read(left, scope, known).flatMap((reading) => {
    const { value } = reading;
    if (right.kind === "variable" && isOpen(right.name, scope, reading))
      return [{ ...name(reading, right.name, value), value }];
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
    readings = [and(known, ...isOfLength(whole, items.length))];
  } else if (whole.items.length !== items.length) return [];
  for (const [at, item] of items.entries()) {
    const part = (whole.kind === "tuple" ? whole.items[at] : undefined) ?? partOf(whole, at);
    readings = readings.flatMap((reading) => {
      if (item.kind === "variable" && isOpen(item.name, scope, reading))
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

/** What a loop gives that doesn't give the items back. Nobody may ask: see `and`. */
const ofLoop: Term = {
  kind: "result",
  call: { callee: "for", args: [], answer: "first" },
  place: 0,
};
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
  const used = freeVariables(body);
  const outer = [...known.known].flatMap(([name, term]) => {
    const moved = moveTerm(term, (at) => place(at + 1));
    if (moved !== null) return [[name, moved] as const];
    // It is what a call gives, as in `n := size(xs[0]); for (x: xs) { size(x) = n }`.
    if (used.has(name)) throw new Unsupported("this type");
    return [];
  });
  const names = new Map([...outer, [item.name, place(0)] as const]);
  // A for that is matched against a value names each item of it. Items may each have
  // another alternative, so what is said of all of them has to be one thing.
  const readings = read(body, scope, {
    ...known,
    single: true,
    claims: [],
    known: names,
    depth: known.depth + 1,
  });
  const [only] = readings;
  if (only === undefined || readings.length > 1) throw new Unsupported("this type");
  const result = input === undefined ? only.value : only.known.get(input.item);
  const isItem = result?.kind === "place" && result.place === 0;
  const { value } = whole;
  return {
    ...and(whole, ...aTuple(value), ...only.claims.map((claim) => each(value, claim))),
    value: isItem ? value : ofLoop,
  };
}
/** The readings of `check`, a type's body, when `input` names the value. */
export function rangeOf(
  { range }: Lambda,
  scope: Scope,
  known: Known,
  result: Term,
): readonly Conditions[] {
  if (range === undefined) return [[]];
  const names = new Map(known.known).set(range.input, result);
  const readings = read(range.check, scope, { ...known, known: names, single: true });
  // What the arguments are is used, but not said again.
  return readings.map(({ claims }) => claims.slice(known.claims.length));
}
