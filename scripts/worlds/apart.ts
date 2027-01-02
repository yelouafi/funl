/**
 * A program in which no local name is also one of the program's own, and none is there twice in one
 * definition.
 *
 * In `g(x: int) := x + 100; f(n: int) := { g(a: int) := a * 2; g(n) }` there are two g, and the inner
 * one is called `g''1` here. All that rewrites a program looks up functions by their names. That
 * is only right if a name means one thing, so this comes before everything else.
 */
import { bodySpine, freeVariables } from "../../src/ast.ts";
import type { Pattern } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";

/** What the names are called now that were given another one. */
type Renamed = ReadonlyMap<string, string>;

/** The names that the program itself declares, in order. */
export function namesIn(program: Expression): readonly string[] {
  if (program.kind === "sequence") return namesIn(program.second);
  if (program.kind !== "exists" && program.kind !== "var") return [];
  return [program.name, ...namesIn(program.body)];
}

/** The program itself, if it has no such name. */
export function namesApart(program: Expression): Expression {
  const names = namesIn(program);
  // No function has a name that the parser made, as `$1`. So that matters only if it is there twice.
  const isOwn = (name: string, at: number): boolean => /^\w/.test(name) || names.indexOf(name) < at;
  const own = new Set(names.filter(isOwn));
  const declared = new Set<string>();
  /** The local names in this definition so far. In two definitions they may be alike, as they are shown. */
  const local = new Set<string>();
  let made = 0;
  /**
   * A type may stand in a program more than once as the same object, and has to stay one. What becomes
   * of it depends only on the names in it that are renamed.
   */
  const known = new WeakMap<Expression, { readonly of: string; readonly is: Expression }>();

  const bind = (name: string, renamed: Renamed): readonly [string, Renamed] => {
    if (!own.has(name) && !local.has(name)) {
      local.add(name);
      return [name, renamed.has(name) ? new Map(renamed).set(name, name) : renamed];
    }
    const other = `${name}''${++made}`;
    return [other, new Map(renamed).set(name, other)];
  };
  const inPattern = (pattern: Pattern, renamed: Renamed): readonly [Pattern, Renamed] => {
    if (pattern.kind === "name") {
      const [name, inside] = bind(pattern.name, renamed);
      return [changed(pattern, { name }), inside];
    }
    let inside = renamed;
    const items = pattern.items.map((each) => {
      const [item, after] = inPattern(each, inside);
      inside = after;
      return item;
    });
    return [changed(pattern, { items: sameItems(pattern.items, items) }), inside];
  };
  /** A condition's names are there in what follows it too. */
  const inCondition = (condition: Expression, renamed: Renamed): readonly [Expression, Renamed] => {
    if (condition.kind === "exists") {
      const [name, inside] = bind(condition.name, renamed);
      const [body, after] = inCondition(condition.body, inside);
      return [changed(condition, { name, body }), after];
    }
    if (condition.kind !== "sequence") return [inside(condition, renamed), renamed];
    const first = inside(condition.first, renamed);
    const [second, after] = inCondition(condition.second, renamed);
    return [changed(condition, { first, second }), after];
  };
  const inAtom = (atom: Atom, renamed: Renamed): Atom => {
    switch (atom.kind) {
      case "variable":
      case "current":
        return changed(atom, { name: renamed.get(atom.name) ?? atom.name });
      case "tuple": {
        const items = atom.items.map((item) => inAtom(item, renamed));
        return changed(atom, { items: sameItems(atom.items, items) });
      }
      case "lambda": {
        const before = known.get(atom);
        const free = freeVariables(atom);
        const of = JSON.stringify(
          [...renamed]
            .filter(([name]) => free.has(name))
            .sort(([one], [other]) => one.localeCompare(other)),
        );
        if (before?.of === of && before.is.kind === "lambda") return before.is;
        const is = inLambda(atom, renamed);
        known.set(atom, { of, is });
        return is;
      }
      case "integer":
      case "char":
      case "builtin":
        return atom;
    }
  };
  const inLambda = (lambda: Extract<Atom, { readonly kind: "lambda" }>, renamed: Renamed): Atom => {
    const [parameter, within] = inPattern(lambda.parameter, renamed);
    const body = inside(lambda.body, within);
    const { range } = lambda;
    if (range === undefined) return changed(lambda, { parameter, body });
    // The range is asked where the parameters have their values.
    const domain = lambda.declared?.domain ?? 0;
    const { names } = bodySpine(body, domain);
    const known = new Map(within);
    for (const [at, name] of bodySpine(lambda.body, domain).names.entries())
      known.set(name, names[at] ?? name);
    const check = inside(range.check, known);
    return changed(lambda, { parameter, body, range: changed(range, { check }) });
  };
  const inside = (expression: Expression, renamed: Renamed): Expression => {
    const go = (part: Expression): Expression => inside(part, renamed);
    switch (expression.kind) {
      case "integer":
      case "char":
      case "builtin":
      case "variable":
      case "current":
      case "tuple":
      case "lambda":
        return inAtom(expression, renamed);
      case "fail":
        return expression;
      case "exists": {
        const [name, within] = bind(expression.name, renamed);
        return changed(expression, { name, body: inside(expression.body, within) });
      }
      case "var": {
        const value = go(expression.value);
        const [name, within] = bind(expression.name, renamed);
        return changed(expression, { name, value, body: inside(expression.body, within) });
      }
      case "set": {
        const name = renamed.get(expression.name) ?? expression.name;
        return changed(expression, { name, value: go(expression.value) });
      }
      case "all":
      case "one":
      case "check":
        return changed(expression, { body: go(expression.body) });
      case "if": {
        const [condition, within] = inCondition(expression.condition, renamed);
        const thenBody = inside(expression.thenBody, within);
        return changed(expression, { condition, thenBody, elseBody: go(expression.elseBody) });
      }
      case "for": {
        const [condition, within] = inCondition(expression.condition, renamed);
        // Only a run has loops with an input, and no program that is parsed.
        return changed(expression, { condition, body: inside(expression.body, within) });
      }
      case "sequence":
        return changed(expression, {
          first: go(expression.first),
          second: go(expression.second),
        });
      case "choice":
        return changed(expression, { left: go(expression.left), right: go(expression.right) });
      case "equal":
        return changed(expression, {
          left: inAtom(expression.left, renamed),
          right: go(expression.right),
        });
      case "arithmetic":
      case "compare": {
        const sides = {
          left: inAtom(expression.left, renamed),
          right: inAtom(expression.right, renamed),
        };
        const { waits } = expression;
        if (waits === undefined) return changed(expression, sides);
        const names = waits.map((name) => renamed.get(name) ?? name);
        return changed(expression, { ...sides, waits: sameItems(waits, names) });
      }
      case "apply":
        return changed(expression, {
          callee: inAtom(expression.callee, renamed),
          argument: inAtom(expression.argument, renamed),
        });
      case "ofType":
        return changed(expression, {
          value: inAtom(expression.value, renamed),
          type: inAtom(expression.type, renamed),
        });
      case "ascription":
        return changed(expression, {
          type: inAtom(expression.type, renamed),
          body: go(expression.body),
        });
    }
  };
  /** The program's own statements. Of a name that it declares twice, the first keeps it. */
  const inProgram = (part: Expression, renamed: Renamed): Expression => {
    local.clear();
    if (part.kind === "sequence")
      return changed(part, {
        first: inside(part.first, renamed),
        second: inProgram(part.second, renamed),
      });
    if (part.kind !== "exists" && part.kind !== "var") return inside(part, renamed);
    const [name, within] = declared.has(part.name)
      ? bind(part.name, renamed)
      : [part.name, renamed];
    declared.add(part.name);
    const body = inProgram(part.body, within);
    return part.kind === "exists"
      ? changed(part, { name, body })
      : changed(part, { name, value: inside(part.value, renamed), body });
  };
  return inProgram(program, new Map());
}

/** The same object, if it has these values already. */
function changed<Node extends object>(node: Node, values: Partial<Node>): Node {
  const isSame = Object.entries(values).every(([key, value]) => Reflect.get(node, key) === value);
  return isSame ? node : { ...node, ...values };
}
const sameItems = <Item>(before: readonly Item[], after: readonly Item[]): readonly Item[] =>
  after.every((item, at) => item === before[at]) ? before : after;
