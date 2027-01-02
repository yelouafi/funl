/**
 * A proved program without the tests that its proof makes needless, for a faster run.
 *
 * In a program that is proved, `f(x)` never gets an argument that a parameter of f rejects, and no
 * result is rejected by the declared type. So these tests can go, and with them each call whose
 * result nobody uses, such as that of a lemma. `f[x]` is another matter: it may fail because x is
 * rejected, which the program can see, so there the tests of the parameters stay.
 *
 * `f(x)` is `check<succeeds>{f[x]}`, and the check goes too, so that a recursion can go deeper than the
 * Machine lets checks nest. Only where x may have no value yet both stay: in `y: int; r := f(y);
 * y = (2 | 0)` the function may not start before y has a value.
 */
import { bodySpine, exists, freeVariables, patternNames, variable } from "../../src/ast.ts";
import type { Expression } from "../../src/index.ts";
import { givesBack, namesOf, partsOf } from "./program.ts";
import { isKnown, knownAfter, knownAfterCondition } from "./known.ts";
import type { Lambda } from "./program.ts";

/**
 * `trusted` is for `f(x)`, and tests nothing. `asked` is for `f[x]`, and tests its parameters. Both are
 * for an x with a value. `waiting` is for any other, in `f(x)` too: the tests make it wait for x.
 */
type Version = "asked" | "trusted" | "waiting";
type Names = ReadonlySet<string>;

const without = (names: Names, name: string): Names =>
  names.has(name) ? new Set([...names].filter((each) => each !== name)) : names;
const hiding = (names: Names, hidden: readonly string[]): Names => hidden.reduce(without, names);
/** What names mean at some place: the proved functions, and what has a value by then. */
interface Here {
  readonly callable: Names;
  readonly known: Names;
}
const hidingIn = ({ callable, known }: Here, hidden: readonly string[]): Here => ({
  callable: hiding(callable, hidden),
  known: hiding(known, hidden),
});
/** The same for what comes after a condition. */
const afterCondition = (condition: Expression, here: Here): Here => {
  const inner = hidingIn(here, namesOf(condition));
  return { ...inner, known: knownAfterCondition(condition, here.known) ?? inner.known };
};
const union = (...sets: readonly Names[]): Names => new Set(sets.flatMap((names) => [...names]));
/** Statements, and then a value. */
const inTurn = (statements: readonly Expression[], last: Expression): Expression =>
  statements.reduceRight<Expression>(
    (second, first) => ({ kind: "sequence", first, second }),
    last,
  );

/** The names of all functions of a program. */
export const functionsIn = (program: Expression): Names =>
  new Set(partsOf(program).functions.keys());
/**
 * The program without needless tests. All of it has to be proved, and `proved` are its functions. The
 * calls in `accepted` are of the form `f[x]`, and there it is proved that f accepts x: see `asserted.ts`.
 * For each function in `entries` there is a version `f'asked`, for calls from elsewhere.
 */
export function withoutTests(
  program: Expression,
  proved: Names,
  accepted: ReadonlySet<Expression> = new Set(),
  entries: readonly string[] = [],
): Expression {
  const { names, functions, others, last } = partsOf(program);
  // A name that is declared again further in means something else from there on.
  if (new Set(names).size < names.length) return program;
  const callable = new Set([...functions.keys()].filter((name) => proved.has(name)));
  const made = new Map<string, Lambda>();
  const unmade: (() => void)[] = [];
  /** The calls of trusted versions that were made, and that can't fail. */
  const trusted = new WeakSet<Expression>();

  const defined: Names = new Set(functions.keys());
  /** Functions are called where the values of the program, as `limit := 5`, are there already. */
  const valued = others.reduce<Names>((known, each) => knownAfter(each, known) ?? known, defined);

  /** The name of a version of a function, which is made when it is first needed. */
  const versionOf = (name: string, version: Version): string => {
    const own = `${name}'${version}`;
    const lambda = functions.get(name);
    if (lambda !== undefined && !made.has(own)) {
      made.set(own, lambda);
      unmade.push(() => made.set(own, rewritten(lambda, version)));
    }
    return own;
  };

  const isGivenBack = givesBack();
  /** The function that a call gives, if it is written at the end of the one that is called. */
  const givenBy = (made: Expression, types: ReadonlyMap<string, Lambda>): Lambda | null => {
    const call = made.kind === "check" ? made.body : made;
    if (call.kind !== "apply" || call.callee.kind !== "variable") return null;
    const lambda = types.get(call.callee.name);
    if (lambda === undefined) return null;
    const { names: own, rest: value } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
    let rest = value;
    const bound = [...own, ...patternNames(lambda.parameter)];
    for (; rest.kind === "exists"; rest = rest.body) bound.push(rest.name);
    // A name that hides a function here means another type than it does for the caller.
    return rest.kind === "lambda" && !bound.some((name) => functions.has(name)) ? rest : null;
  };

  /**
   * Rewrite an expression. `here` is what names mean here, and `live` are the names that are used
   * outside of it. Those that a condition declares may be among them, as the branch after it uses
   * them too.
   */
  function rewrite(
    expression: Expression,
    here: Here,
    live: Names,
    isCondition = false,
  ): Expression {
    /** A condition, and what comes after it if it holds. */
    const inTwo = (first: Expression, then: Expression) => {
      // In the second part, an equation with a name of the condition is a test.
      const given = union(live, new Set(namesOf(first)), freeVariables(first));
      const body = rewrite(then, afterCondition(first, here), given);
      const used = union(live, freeVariables(body));
      return { condition: rewrite(first, here, used, true), body };
    };
    switch (expression.kind) {
      case "exists": {
        const { name, body } = expression;
        const outside = isCondition ? live : without(live, name);
        const inner = rewrite(body, hidingIn(here, [name]), outside, isCondition);
        return outside.has(name) || freeVariables(inner).has(name)
          ? { ...expression, body: inner }
          : inner;
      }
      case "sequence": {
        // A name may be used before the statement that gives it its value.
        const earlier = union(live, freeVariables(expression.first));
        const known = knownAfter(expression.first, here.known) ?? here.known;
        const second = rewrite(expression.second, { ...here, known }, earlier, isCondition);
        const used = union(live, freeVariables(second));
        const first = rewrite(expression.first, here, used);
        return isNeedless(first, used) ? second : { ...expression, first, second };
      }
      case "equal":
        return {
          ...expression,
          right: rewrite(expression.right, here, union(live, freeVariables(expression.left))),
        };
      case "check": {
        const { body, effect } = expression;
        const call = effect === "succeeds" ? versioned(body, here, "trusted") : null;
        return call ?? { ...expression, body: rewrite(body, here, live) };
      }
      case "apply":
        return (
          versioned(expression, here, accepted.has(expression) ? "trusted" : "asked", true) ??
          waiting(expression, here)
        );
      case "choice": {
        const left = rewrite(expression.left, here, live);
        return { ...expression, left, right: rewrite(expression.right, here, live) };
      }
      case "all":
      case "one":
        return { ...expression, body: rewrite(expression.body, here, live) };
      case "if": {
        const { condition, body } = inTwo(expression.condition, expression.thenBody);
        const elseBody = rewrite(expression.elseBody, here, live);
        return { ...expression, condition, thenBody: body, elseBody };
      }
      case "for":
        return { ...expression, ...inTwo(expression.condition, expression.body) };
      case "ascription":
        return rewrite(expression.body, here, live);
      default:
        // What a function does inside of another is left as it is.
        return expression;
    }
  }
  const calledIn = (call: Expression, { callable }: Here) =>
    call.kind === "apply" && call.callee.kind === "variable" && callable.has(call.callee.name)
      ? { call, name: call.callee.name }
      : null;
  /** The call of a version for an argument that has a value, if this one has. */
  const versioned = (
    expression: Expression,
    here: Here,
    version: "asked" | "trusted",
    mayFail = false,
  ): Expression | null => {
    const called = calledIn(expression, here);
    if (called === null || !isKnown(called.call.argument, here.known)) return null;
    const made = { ...called.call, callee: variable(versionOf(called.name, version)) };
    if (!mayFail) trusted.add(made);
    return made;
  };
  const waiting = (expression: Expression, here: Here): Expression => {
    const called = calledIn(expression, here);
    if (called === null) return expression;
    return { ...called.call, callee: variable(versionOf(called.name, "waiting")) };
  };

  /** Whether a statement changes nothing if it is left out: it succeeds, and nobody uses its value. */
  const isNeedless = (step: Expression, used: Names): boolean =>
    step.kind === "equal"
      ? step.left.kind === "variable" && !used.has(step.left.name) && isSure(step.right)
      : isSure(step);
  /** Whether this has exactly one value where a proved program gets to it. */
  const isSure = (step: Expression): boolean => {
    switch (step.kind) {
      case "integer":
      case "char":
      case "builtin":
      case "variable":
      case "tuple":
      case "lambda":
      case "arithmetic":
        return true;
      case "apply":
        return trusted.has(step);
      case "exists":
        return isSure(step.body);
      case "sequence": {
        const { first, second } = step;
        // An equation with a name that something else gives a value is a test.
        return first.kind !== "equal" && isSure(first) && isSure(second);
      }
      default:
        return false;
    }
  };

  /** A version of a proved function. */
  function rewritten({ parameter, body, declared }: Lambda, version: Version): Lambda {
    const { names: own, matches, rest } = bodySpine(body, declared?.domain ?? 0);
    const bound = [...own, ...patternNames(parameter)];
    const types = new Map(functions);
    for (const name of bound) types.delete(name);
    const isTest = ({ kind }: Expression) => ["compare", "apply", "check"].includes(kind);
    const needed =
      version !== "trusted"
        ? matches
        : matches.filter((match) => !isTest(match)).map((match) => untested(match, types));
    const inside = exists(own, inTurn(needed, untestedResult(rest, types)));
    // The argument and the names of the program, as `limit := 5`, have a value already, so an
    // equation with one of them is more than a name for a value.
    const outside = new Set([...names, ...patternNames(parameter)]);
    const given = version === "waiting" ? [] : patternNames(parameter);
    const known = union(hiding(valued, bound), new Set(given));
    const here = { callable: hiding(callable, bound), known };
    return { kind: "lambda", parameter, body: rewrite(inside, here, outside) };
  }
  /** `xs = xs'` for `xs = ints[xs']`. */
  const untested = (match: Expression, types: ReadonlyMap<string, Lambda>): Expression =>
    match.kind === "equal" &&
    match.right.kind === "apply" &&
    match.right.typeCheck === true &&
    isGivenBack(match.right.callee, types)
      ? { ...match, right: match.right.argument }
      : match;
  /** The body without the test of its result by the declared type. */
  function untestedResult(rest: Expression, types: ReadonlyMap<string, Lambda>): Expression {
    if (rest.kind === "exists") {
      const inner = new Map([...types].filter(([name]) => name !== rest.name));
      return { ...rest, body: untestedResult(rest.body, inner) };
    }
    if (rest.kind === "sequence") {
      const { first } = rest;
      const given =
        first.kind === "equal" && first.left.kind === "variable"
          ? givenBy(first.right, types)
          : null;
      const inner = new Map(types);
      if (given !== null && first.kind === "equal" && first.left.kind === "variable")
        inner.set(first.left.name, given);
      return { ...rest, second: untestedResult(rest.second, inner) };
    }
    if (rest.kind !== "ascription" || !isGivenBack(rest.type, types)) return rest;
    const { body } = rest;
    if (body.kind !== "sequence" || body.first.kind !== "equal") return rest;
    return { ...body, second: body.first.left };
  }

  const main = rewrite(inTurn(others, last), { callable, known: defined }, new Set(names));
  for (const name of entries) versionOf(name, "asked");
  for (let next = unmade.shift(); next !== undefined; next = unmade.shift()) next();
  const definitions = [...functions, ...made].map(([name, lambda]): Expression => ({
    kind: "equal",
    left: variable(name),
    right: lambda,
  }));
  return exists([...names, ...made.keys()], inTurn(definitions, main));
}
