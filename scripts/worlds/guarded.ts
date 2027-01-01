/**
 * A program in which each type that depends on a function's parameters tests these first.
 *
 * `f(n: nat): type{u: int where p(n) = u}` is checked as if it were
 * `f(n: nat): type{u: int where (nat[n]; p(n) = u)}`. Nothing changes for a run, as the type is only
 * asked once `nat` has accepted n. But a type has to end for every value, also where n is no nat,
 * and nobody should have to write the tests down again for that. The same goes for the type that a
 * function gives, as in `says(n: nat) := ((u: int)<decides> => { p(n) = u; u })`.
 */
import { bodySpine, exists, freeVariables, patternNames, sequence } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { givesBack, partsOf } from "./program.ts";
import type { Lambda } from "./program.ts";

/** `n = nat[n']` at the start of a function: `test` is then `nat[n]`. */
interface Parameter {
  readonly name: string;
  readonly test: Extract<Expression, { readonly kind: "apply" }>;
  readonly mentions: ReadonlySet<string>;
}

export function withGuards(program: Expression): Expression {
  const { names, functions } = partsOf(program);
  // A name that is declared again further in means something else from there on.
  if (new Set(names).size < names.length) return program;
  const isGivenBack = givesBack();

  /** The tests of the parameters that this type mentions, or that their tests mention, in order. */
  const testsFor = (type: Lambda, parameters: readonly Parameter[]): readonly Expression[] => {
    const mentioned = new Set(freeVariables(type));
    const needed = [...parameters].reverse().filter(({ name, mentions }) => {
      if (!mentioned.has(name)) return false;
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
   * parameter tests those before it. A type that changes its argument is left alone.
   */
  const parametersOf = (own: readonly string[], start: readonly Expression[]) => {
    const types = new Map([...functions].filter(([name]) => !own.includes(name)));
    const parameters: Parameter[] = [];
    const matches = start.map((match) => {
      if (match.kind !== "equal" || match.left.kind !== "variable") return match;
      const { left, right } = match;
      if (right.kind !== "apply" || right.typeCheck !== true) return match;
      const { callee } = right;
      const type = callee.kind === "lambda" ? guarded(callee, parameters) : callee;
      const isAny = callee.kind === "builtin" && callee.name === "any";
      if (!isAny && isGivenBack(callee, types)) {
        const test = { ...right, callee: type, argument: left };
        parameters.push({ name: left.name, test, mentions: freeVariables(test) });
      }
      return { ...match, right: { ...right, callee: type } };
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
