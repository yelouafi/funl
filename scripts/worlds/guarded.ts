/**
 * A program in which each type that depends on a function's parameters tests these first.
 *
 * `f(n: nat): type{u: int where p(n) = u}` is checked as if it were
 * `f(n: nat): type{u: int where (nat[n]; p(n) = u)}`. Nothing changes for a run, as the type is only
 * asked once `nat` has accepted n (and a made type with several answers isn't covered). But a type has
 * to end for every value, also where n is no nat, and nobody should have to write the tests down again
 * for that. The same goes for the type that a function gives, as in
 * `says(n: nat) := ((u: int)<decides> => { p(n) = u; u })`, and for the conditions after `where`.
 */
import { bodySpine, exists, freeVariables, patternNames, sequence } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { namesApart } from "./apart.ts";
import { givesBack, partsOf, typeGivenBy } from "./program.ts";
import type { Lambda } from "./program.ts";

/** `n = nat[n']` at the start of a function: `test` is then `nat[n]`. A condition is about several names. */
interface Parameter {
  readonly names: readonly string[];
  readonly test: Expression;
  readonly mentions: ReadonlySet<string>;
}

/** The test of an argument by a type: `nat[n']`, or `exists t { t = place(h); t[p'] }` for `p: place(h)`. */
interface Tested {
  /** What tests it, and the call that gives that type, as `place(h)`. */
  readonly callee: Atom;
  readonly maker: Expression | null;
  readonly of: (callee: Atom, argument?: Atom) => Expression;
}
function testedBy(match: Expression): Tested | null {
  if (match.kind === "apply" && match.typeCheck === true) {
    const of: Tested["of"] = (callee, argument = match.argument) => ({
      ...match,
      callee,
      argument,
    });
    return { callee: match.callee, maker: null, of };
  }
  if (match.kind !== "exists" || match.body.kind !== "sequence") return null;
  const { first, second } = match.body;
  const isOwn = ({ kind, ...rest }: Expression): boolean =>
    kind === "variable" && "name" in rest && rest.name === match.name;
  if (first.kind !== "equal" || !isOwn(first.left) || first.right.kind !== "check") return null;
  const { body: making } = first.right;
  if (making.kind !== "apply" || second.kind !== "apply" || second.typeCheck !== true) return null;
  if (!isOwn(second.callee)) return null;
  const of: Tested["of"] = (callee, argument = second.argument) => ({
    ...match,
    body: { kind: "sequence", first, second: { ...second, callee, argument } },
  });
  return { callee: second.callee, maker: making, of };
}
export function withGuards(written: Expression): Expression {
  const program = namesApart(written);
  const { functions } = partsOf(program);
  const isGivenBack = givesBack();

  /** The tests of the parameters that this type mentions, or that their tests mention, in order. */
  const testsFor = (type: Lambda, parameters: readonly Parameter[]): readonly Expression[] => {
    const mentioned = new Set(freeVariables(type));
    const needed = [...parameters].reverse().filter(({ names, mentions }) => {
      if (!names.some((name) => mentioned.has(name))) return false;
      for (const each of mentions) mentioned.add(each);
      return true;
    });
    return needed.reverse().map(({ test }) => test);
  };
  const guarded = (type: Lambda, parameters: readonly Parameter[]): Lambda => {
    const tests = testsFor(type, parameters);
    const domain = type.declared?.domain ?? 0;
    const { names: own, matches, rest } = bodySpine(type.body, domain);
    // A name that the type declares may hide what a test means.
    const hidden = [...own, ...patternNames(type.parameter)];
    if (tests.some((test) => hidden.some((name) => freeVariables(test).has(name)))) return type;
    const [first, ...others] = [...matches, ...tests, rest];
    if (tests.length === 0 || first === undefined) return type;
    return { ...type, body: exists(own, sequence(first, ...others)) };
  };

  /**
   * The parameters whose tests can be said again, and the function's start, where the type of a
   * parameter tests those before it. A type that changes its argument is left alone, and so is one
   * that may give it back more than once: with the test there again, there would be more answers.
   */
  const parametersOf = (own: readonly string[], start: readonly Expression[]) => {
    const isInner = (name: string): boolean => name.startsWith("'");
    /** A condition has one answer at most. That can't be told from here, so it is claimed. */
    const addCondition = (condition: Expression): void => {
      const mentions = freeVariables(condition);
      const names = own.filter((name) => mentions.has(name));
      if (names.length === 0 || names.some(isInner)) return;
      const test: Expression = { kind: "check", effect: "decides", body: condition };
      parameters.push({ names, test, mentions });
    };
    const types = new Map([...functions].filter(([name]) => !own.includes(name)));
    const parameters: Parameter[] = [];
    const matches = start.map((match) => {
      const tested = match.kind === "equal" ? testedBy(match.right) : null;
      if (tested === null || match.kind !== "equal" || match.left.kind !== "variable") {
        addCondition(match);
        return match;
      }
      const { left } = match;
      const { callee, maker, of } = tested;
      const type = callee.kind === "lambda" ? guarded(callee, parameters) : callee;
      const isAny = callee.kind === "builtin" && callee.name === "any";
      const named = callee.kind === "variable" ? types.get(callee.name) : callee;
      const meaning = maker === null ? callee : typeGivenBy(maker, types, functions);
      const lambda = maker === null ? named : meaning;
      const isMany = lambda?.kind === "lambda" && lambda.declared?.effect === "iterates";
      if (!isAny && !isMany && meaning !== null && isGivenBack(meaning, types)) {
        const test = of(type, left);
        parameters.push({ names: [left.name], test, mentions: freeVariables(test) });
      }
      return { ...match, right: of(type) };
    });
    return { parameters, matches };
  };

  const inFunction = (lambda: Lambda): Lambda => {
    const {
      names: own,
      matches: start,
      rest,
    } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
    const { parameters, matches } = parametersOf(
      [...own, ...patternNames(lambda.parameter)],
      start,
    );
    if (parameters.length === 0) return lambda;
    /** The declared range is in the function more than once, and stays one and the same. */
    const made = new Map<Lambda, Lambda>();
    const typeWithTests = (type: Atom): Atom => {
      if (type.kind !== "lambda") return type;
      const known = made.get(type) ?? guarded(type, parameters);
      made.set(type, known);
      return known;
    };
    const asked = (check: Expression): Expression =>
      check.kind === "apply" && check.typeCheck === true
        ? { ...check, callee: typeWithTests(check.callee) }
        : check;
    /** What follows the parameters: a type that the function gives, or its range and then the body. */
    const following = (body: Expression): Expression => {
      switch (body.kind) {
        case "exists":
          // Another name for something else, so a test may not mean here what it meant.
          return parameters.some(({ mentions }) => mentions.has(body.name))
            ? body
            : { ...body, body: following(body.body) };
        case "sequence":
          return { ...body, second: following(body.second) };
        case "lambda":
          return guarded(body, parameters);
        case "check":
          return { ...body, body: asked(body.body) };
        case "ascription":
          return { ...body, type: typeWithTests(body.type), body: following(body.body) };
        default:
          return body;
      }
    };
    const { range } = lambda;
    return {
      ...lambda,
      body: exists(own, sequence(...nonEmpty(matches, following(rest)))),
      ...(range === undefined ? {} : { range: { ...range, check: asked(range.check) } }),
    };
  };
  const nonEmpty = (
    matches: readonly Expression[],
    last: Expression,
  ): [Expression, ...Expression[]] => {
    const [first, ...others] = matches;
    return first === undefined ? [last] : [first, ...others, last];
  };

  /** The program with its functions changed where they are defined. */
  const inProgram = (part: Expression): Expression => {
    if (part.kind === "exists") return { ...part, body: inProgram(part.body) };
    if (part.kind !== "sequence") return part;
    const { first, second } = part;
    const isFunction = first.kind === "equal" && first.right.kind === "lambda";
    return {
      ...part,
      first: isFunction ? { ...first, right: inFunction(first.right) } : first,
      second: inProgram(second),
    };
  };
  return inProgram(program);
}
