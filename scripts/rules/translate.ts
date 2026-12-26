// Translate funl definitions into the rules of experiments/checked-core/RuleCore.v.
// The subset: natural numbers, tuples written as nested pairs, equations,
// addition, comparisons with zero, choice, failure and calls to a definition
// or to an earlier one. Anything else is refused with an explanation.
import type { Atom, Expression } from "../../src/index.ts";
import { parse } from "../../src/index.ts";

type Equation =
  | { readonly kind: "same"; readonly left: string; readonly right: string }
  | { readonly kind: "number"; readonly name: string; readonly value: bigint }
  | { readonly kind: "tuple"; readonly name: string; readonly items: readonly string[] }
  | { readonly kind: "sum"; readonly left: string; readonly right: string; readonly total: string }
  | { readonly kind: "zero"; readonly name: string; readonly yes: boolean };
type Goal =
  | Equation
  | { readonly kind: "fail" }
  | { readonly kind: "either"; readonly left: Block; readonly right: Block }
  | {
      readonly kind: "call";
      readonly callee: string;
      readonly args: readonly string[];
      /** Stands for the value of a relation, which has none. Nothing may read it. */
      readonly valueless?: string;
    };
/** Goals that must all hold, in the order they are written. */
type Block = readonly Goal[];

export interface Definition {
  readonly name: string;
  /** The arguments, then the result unless the relation returns none. */
  readonly parameters: readonly string[];
  readonly body: Block;
}
export class Unsupported extends Error {}

const resultName = "%result";
/** What the body computes, before the caller compares it with a known result. */
const valueName = "%value";

/** A definition listed here is a relation: its value is not used. */
export type Relations = ReadonlySet<string>;

class Translator {
  private temporaries = 0;
  private readonly earlier: ReadonlyMap<string, number>;
  private readonly relations: Relations;
  constructor(earlier: ReadonlyMap<string, number>, relations: Relations) {
    this.earlier = earlier;
    this.relations = relations;
  }

  private temporary(): string {
    return `%${this.temporaries++}`;
  }

  /** A name for the atom, and the equations that define it. */
  private name(atom: Atom, scope: Scope): [string, Block] {
    if (atom.kind === "variable") return [scope.lookup(atom.name), []];
    const name = this.temporary();
    return [name, this.define(atom, name, scope)];
  }

  private names(atoms: readonly Atom[], scope: Scope): [string[], Block] {
    const named = atoms.map((atom) => this.name(atom, scope));
    return [named.map(([name]) => name), named.flatMap(([, goals]) => goals)];
  }

  /** The goals that make target the value of the expression. */
  define(expression: Expression, target: string, scope: Scope): Block {
    switch (expression.kind) {
      case "variable":
        return [{ kind: "same", left: target, right: scope.lookup(expression.name) }];
      case "integer":
        if (expression.value < 0n) throw new Unsupported("a negative number");
        return [{ kind: "number", name: target, value: expression.value }];
      case "tuple": {
        const [items, goals] = this.names(expression.items, scope);
        return [...goals, { kind: "tuple", name: target, items }];
      }
      case "exists":
        return this.define(expression.body, target, scope.with(expression.name, this.temporary()));
      case "sequence":
        return [
          ...this.define(expression.first, this.temporary(), scope),
          ...this.define(expression.second, target, scope),
        ];
      case "equal": {
        const [left, goals] = this.name(expression.left, scope);
        return [
          ...goals,
          ...this.define(expression.right, left, scope),
          { kind: "same", left: target, right: left },
        ];
      }
      case "choice":
        return [
          {
            kind: "either",
            left: this.define(expression.left, target, scope),
            right: this.define(expression.right, target, scope),
          },
        ];
      case "fail":
        return [{ kind: "fail" }];
      case "arithmetic": {
        if (expression.operator !== "+")
          throw new Unsupported(`the operator ${expression.operator}`);
        const [left, first] = this.name(expression.left, scope);
        const [right, second] = this.name(expression.right, scope);
        return [...first, ...second, { kind: "sum", left, right, total: target }];
      }
      case "compare": {
        const { left, right } = expression;
        // Only `x > 0`: every comparison of the examples.
        if (expression.operator !== ">" || right.kind !== "integer" || right.value !== 0n)
          throw new Unsupported("a comparison other than x > 0");
        const [name, goals] = this.name(left, scope);
        return [
          ...goals,
          { kind: "zero", name, yes: false },
          { kind: "same", left: target, right: name },
        ];
      }
      case "apply": {
        const { callee, argument } = expression;
        if (callee.kind === "builtin" && callee.name === "any")
          return this.define(argument, target, scope);
        // A local name hides a definition of the same name.
        if (callee.kind !== "variable" || scope.has(callee.name))
          throw new Unsupported("a call to a value");
        const arity = this.earlier.get(callee.name);
        if (arity === undefined) throw new Unsupported(`the function ${callee.name}`);
        const given = arity === 1 ? [argument] : argument.kind === "tuple" ? argument.items : [];
        if (given.length !== arity) throw new Unsupported(`the arguments of ${callee.name}`);
        const [args, goals] = this.names(given, scope);
        const call = { kind: "call", callee: callee.name } as const;
        return this.relations.has(callee.name)
          ? [...goals, { ...call, args, valueless: target }]
          : [...goals, { ...call, args: [...args, target] }];
      }
      default:
        throw new Unsupported(`the expression ${expression.kind}`);
    }
  }
}

class Scope {
  private readonly names: ReadonlyMap<string, string>;
  constructor(names: ReadonlyMap<string, string>) {
    this.names = names;
  }
  has(name: string): boolean {
    return this.names.has(name);
  }
  lookup(name: string): string {
    const found = this.names.get(name);
    if (found === undefined) throw new Unsupported(`the outer name ${name}`);
    return found;
  }
  with(name: string, value: string): Scope {
    return new Scope(new Map(this.names).set(name, value));
  }
}

function mentions(goal: Goal): readonly string[] {
  switch (goal.kind) {
    case "same":
      return [goal.left, goal.right];
    case "number":
    case "zero":
      return [goal.name];
    case "tuple":
      return [goal.name, ...goal.items];
    case "sum":
      return [goal.left, goal.right, goal.total];
    case "fail":
      return [];
    case "either":
      return [...goal.left, ...goal.right].flatMap(mentions);
    case "call":
      return goal.valueless === undefined ? goal.args : [...goal.args, goal.valueless];
  }
}

function rename(goal: Goal, from: string, to: string): Goal {
  const swap = (name: string) => (name === from ? to : name);
  switch (goal.kind) {
    case "same":
      return { ...goal, left: swap(goal.left), right: swap(goal.right) };
    case "number":
    case "zero":
      return { ...goal, name: swap(goal.name) };
    case "tuple":
      return { ...goal, name: swap(goal.name), items: goal.items.map(swap) };
    case "sum":
      return {
        ...goal,
        left: swap(goal.left),
        right: swap(goal.right),
        total: swap(goal.total),
      };
    case "fail":
      return goal;
    case "either":
      return {
        kind: "either",
        left: goal.left.map((inner) => rename(inner, from, to)),
        right: goal.right.map((inner) => rename(inner, from, to)),
      };
    case "call":
      return {
        ...goal,
        args: goal.args.map(swap),
        ...(goal.valueless === undefined ? {} : { valueless: swap(goal.valueless) }),
      };
  }
}

/**
 * Remove the parser's temporaries. A local name x that is used only in this
 * block and has an equation x = y there is another name for y. An equation
 * that defines a name nobody reads holds for some value of it, and an
 * equation written twice says nothing the second time.
 */
function simplify(block: Block, outside: ReadonlySet<string>): Block {
  let goals = [...block];
  for (;;) {
    const index = goals.findIndex((goal, at) => {
      switch (goal.kind) {
        case "same":
          return goal.left === goal.right || !outside.has(goal.left) || !outside.has(goal.right);
        case "tuple": {
          const { name } = goal;
          const read = goals.flatMap(mentions).filter((other) => other === name).length > 1;
          const repeated = goals
            .slice(0, at)
            .some(
              (earlier) =>
                earlier.kind === "tuple" &&
                earlier.name === name &&
                earlier.items.length === goal.items.length &&
                earlier.items.every((item, place) => item === goal.items[place]),
            );
          return repeated || (!read && !outside.has(name));
        }
        default:
          return false;
      }
    });
    const goal = goals[index];
    if (goal === undefined) break;
    goals = goals.filter((_, at) => at !== index);
    if (goal.kind !== "same" || goal.left === goal.right) continue;
    const [from, to] = outside.has(goal.left) ? [goal.right, goal.left] : [goal.left, goal.right];
    goals = goals.map((other) => rename(other, from, to));
  }
  return goals.map((goal, at) => {
    if (goal.kind !== "either") return goal;
    const others = goals.filter((_, other) => other !== at).flatMap(mentions);
    // The branches are separate runs: neither reads the names of the other.
    const inner = (own: Block) => simplify(own, new Set([...outside, ...others]));
    return { kind: "either", left: inner(goal.left), right: inner(goal.right) };
  });
}

/** Refuse a program that reads the value of a relation. */
function refuseValueless(block: Block, outside: ReadonlySet<string>): void {
  block.forEach((goal, at) => {
    const others = new Set([
      ...outside,
      ...block.filter((_, other) => other !== at).flatMap(mentions),
    ]);
    if (goal.kind === "call" && goal.valueless !== undefined) {
      if (others.has(goal.valueless) || goal.args.includes(goal.valueless))
        throw new Unsupported("the value of a relation");
    }
    if (goal.kind === "either") {
      refuseValueless(goal.left, others);
      refuseValueless(goal.right, others);
    }
  });
}

/** How many arguments a function takes, from the tuple its parameter equals. */
function arityOf(parameter: string, body: Expression): number {
  switch (body.kind) {
    case "exists":
      return arityOf(parameter, body.body);
    case "sequence":
      return arityOf(parameter, body.first);
    case "equal":
      return body.left.kind === "variable" &&
        body.left.name === parameter &&
        body.right.kind === "tuple"
        ? body.right.items.length
        : 1;
    default:
      return 1;
  }
}

/** The definitions of a program, oldest first. Its main expression is ignored. */
export function translate(source: string, relations: Relations): Definition[] {
  const definitions: Definition[] = [];
  const arities = new Map<string, number>();
  let program: Expression = parse(source);
  while (program.kind === "exists") {
    const { name, body }: { name: string; body: Expression } = program;
    if (body.kind !== "sequence" || body.first.kind !== "equal") break;
    const { left, right: lambda } = body.first;
    if (left.kind !== "variable" || left.name !== name || lambda.kind !== "lambda") break;
    // A declared count doesn't change a run. The promise states it again.
    if (lambda.range !== undefined) throw new Unsupported("a declared range");
    if (lambda.parameter.kind !== "name") throw new Unsupported("a pattern as parameter");
    if (arities.has(name)) throw new Unsupported(`a second definition of ${name}`);
    const arity = arityOf(lambda.parameter.name, lambda.body);
    arities.set(name, arity);
    const translator = new Translator(arities, relations);
    const whole = "%whole";
    const scope = new Scope(new Map([[lambda.parameter.name, whole]]));
    let goals = translator.define(lambda.body, valueName, scope);
    let parameters: readonly string[] = [whole];
    if (arity !== 1) {
      const unpacked = goals.find((goal) => goal.kind === "tuple" && goal.name === whole);
      if (unpacked?.kind !== "tuple") throw new Unsupported("this parameter");
      goals = goals.filter((goal) => goal !== unpacked);
      parameters = unpacked.items;
    }
    const relation = relations.has(name);
    const visible = relation ? parameters : [...parameters, resultName];
    const kept = new Set(relation ? parameters : [...parameters, valueName]);
    goals = simplify(goals, kept);
    refuseValueless(goals, kept);
    // In `5 = f[x]` the Machine runs the body before it looks at the 5. So a
    // known result is compared last, and cannot guide the calls of the body.
    if (!relation) goals = [...goals, { kind: "same", left: resultName, right: valueName }];
    definitions.push({ name, parameters: visible, body: goals });
    program = body.second;
  }
  return definitions;
}

/** The rule as a Coq term. earlier lists the definitions before it, oldest first. */
export function toCoq(definition: Definition, earlier: readonly string[]): string {
  const slots = new Map(definition.parameters.map((name, at) => [name, at]));
  const slot = (name: string) => {
    const found = slots.get(name) ?? slots.size;
    slots.set(name, found);
    return found;
  };
  const goalText = (goal: Goal): string => {
    switch (goal.kind) {
      case "same":
        return `Tell (Same ${slot(goal.left)} ${slot(goal.right)})`;
      case "number":
        return `Tell (Is ${slot(goal.name)} (Num ${goal.value}))`;
      case "tuple": {
        const [head, tail, ...more] = goal.items;
        if (head === undefined) return `Tell (Is ${slot(goal.name)} (Tup []))`;
        if (tail === undefined || more.length > 0)
          throw new Unsupported("a tuple that is neither empty nor a pair");
        return `Tell (Cell ${slot(goal.name)} ${slot(head)} ${slot(tail)})`;
      }
      case "sum":
        return `Tell (Sum ${slot(goal.left)} ${slot(goal.right)} ${slot(goal.total)})`;
      case "zero":
        return `Tell (Zero ${slot(goal.name)} ${goal.yes})`;
      case "fail":
        return "No";
      case "either":
        return `Or (${blockText(goal.left)}) (${blockText(goal.right)})`;
      case "call": {
        const index = earlier.indexOf(goal.callee);
        const target =
          goal.callee === definition.name ? "Self" : `(Earlier ${earlier.length - 1 - index})`;
        return `Use ${target} [${goal.args.map(slot).join(";")}]`;
      }
    }
  };
  const blockText = (block: Block): string => {
    const [first, ...rest] = block;
    if (first === undefined) return "Yes";
    const text = goalText(first);
    return rest.length === 0 ? text : `And (${text}) (${blockText(rest)})`;
  };
  return blockText(definition.body);
}
