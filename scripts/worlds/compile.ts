/**
 * JavaScript for a proved program without its tests (see `erase.ts`).
 *
 * The Machine keeps every step for the demo to show. Here a program runs as plain code. A step that
 * fails does nothing, and the code for what comes after a step stands inside of it:
 *
 *     x := xs[i]; x > 2; x + 1     const x = at(xs, i); if (x !== undefined) { if (x > 2n) { return x + 1n; } }
 *
 * So the next answer is looked for by going on after the block. A function with one answer at most
 * returns it, or `undefined`; any other is a generator. Integers are bigints, tuples are arrays and
 * characters are strings.
 *
 * A step that needs a value which comes later waits until then, as in the Machine. What may have
 * several answers can't wait here, and such a program stays with the Machine: `Uncompiled` is thrown.
 */
import { freeVariables } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { partsOf } from "./program.ts";
import type { Lambda } from "./program.ts";
import { singleFunctions } from "./single.ts";
import type { Single } from "./single.ts";

/** Why a program can't be compiled. */
export class Uncompiled extends Error {}

/** A value that the code can name, one that is still unknown, or a tuple with an unknown in it. */
type Ref =
  | { readonly kind: "code"; readonly code: string }
  | { readonly kind: "unknown"; readonly id: number }
  | { readonly kind: "tuple"; readonly items: readonly Ref[] };
type Names = ReadonlyMap<string, number>;
/** A step that waits for a value, what its names mean, and what it gives. */
interface Waiting {
  readonly names: Names;
  readonly step: Leaf;
  readonly result: Ref;
}
type Leaf =
  | Extract<Expression, { readonly kind: "arithmetic" | "compare" | "apply" }>
  | { readonly kind: "same"; readonly left: Ref; readonly right: Ref };
/** What is known where the code stands. */
interface State {
  /** What each name means. */
  readonly names: Names;
  /** The code of each value that is known. */
  readonly values: ReadonlyMap<number, string>;
  /** Tuples that were taken apart: what `[h, r]` is a copy of after `xs = (h, r)`. */
  readonly wholes: ReadonlyMap<string, string>;
  readonly waiting: readonly Waiting[];
  /** Whether there may be other answers to try if this one leads to nothing. */
  readonly hasOthers: boolean;
}
/** What to do with each answer. */
interface Next {
  readonly write: (result: Ref, state: State) => string;
  /** Whether the code of this is so short that it may be written more than once. */
  readonly isShort?: boolean;
  /** The function that this returns from: a call of it here can go round instead. */
  readonly returnsFrom?: string;
}

const code = (text: string): Ref => ({ kind: "code", code: text });
const isSimple = (text: string): boolean => /^[\w$]+$/.test(text);
const isNumber = (text: string): boolean => /^\(?-?\d+n\)?$/.test(text);
/** What the code needs to run. The names that are made for a program end in `$` and a number. */
export const runtime = `
const isInteger = (x) => typeof x === "bigint";
const isCharacter = (x) => typeof x === "string";
const isTuple = (x) => Array.isArray(x);
const isText = (x) => isTuple(x) && x.every(isCharacter);
const isFunction = (x) => typeof x === "function";
const ofType = (test) => (x) => (test(x) ? x : undefined);
const plus = (x, y) => (isTuple(x) ? [...x, ...y] : x + y);
const at = (f, x) => (isFunction(f) ? f(x) : isInteger(x) && x >= 0n && x < f.length ? f[Number(x)] : undefined);
const same = (x, y) => {
  if (x === y) return true;
  if (isFunction(x) && isFunction(y)) throw new TypeError("Functions can't be compared.");
  return isTuple(x) && isTuple(y) && x.length === y.length && x.every((item, i) => same(item, y[i]));
};`;
/** The name of the test for a built-in type, or null for the one that takes everything. */
function testOf(type: Extract<Atom, { readonly kind: "builtin" }>["name"]): string | null {
  switch (type) {
    case "int":
      return "isInteger";
    case "char":
      return "isCharacter";
    case "string":
      return "isText";
    case "tuple":
      return "isTuple";
    case "type":
      return "isFunction";
    case "any":
      return null;
    default:
      throw new Uncompiled("references");
  }
}

/** What is known of a program before any code is written. */
interface Program {
  readonly functions: ReadonlyMap<string, Lambda>;
  readonly main: Expression;
  /** What is known inside of each function. */
  readonly state: State;
  /** The names that aren't functions, and what the code calls them everywhere. */
  readonly globals: ReadonlyMap<number, string>;
  /** Those of them that each function needs. */
  readonly needs: ReadonlyMap<string, ReadonlySet<string>>;
}
function programOf(expression: Expression): Program {
  const { names, functions, others, last } = partsOf(expression);
  if (new Set(names).size < names.length) throw new Uncompiled("a name that is declared again");
  const globals = new Map(
    names.flatMap((name, id) =>
      functions.has(name) ? [] : [[id, `${readable(name)}$${id}`] as const],
    ),
  );
  return {
    functions,
    main: others.reduceRight<Expression>(
      (second, first) => ({ kind: "sequence", first, second }),
      last,
    ),
    state: {
      names: new Map(names.map((name, id) => [name, id])),
      values: globals,
      wholes: new Map(),
      waiting: [],
      hasOthers: false,
    },
    globals,
    needs: globalsUsed(functions, new Set(names)),
  };
}

class Compiler {
  private made: number;
  private readonly program: Program;
  private readonly single: Single;
  /** Which expressions have one answer at most, once that was found out. */
  private readonly isOne = new WeakMap<Expression, boolean>();
  /** The functions that are used, and those of them that aren't written yet. */
  private readonly used = new Map<string, string>();
  private readonly unwritten: string[] = [];

  constructor(program: Program, single: Single) {
    this.program = program;
    this.single = single;
    this.made = program.state.names.size;
  }

  /** The functions and a generator `main`. Those in `entries` are there in any case. */
  write(entries: readonly string[]): Compiled {
    const exported = new Map(entries.map((name) => [name, this.functionCode(name)] as const));
    const main = this.run(
      this.program.main,
      { ...this.program.state, values: new Map() },
      this.ending((value) => `yield ${value};`),
    );
    const written: string[] = [];
    for (let name = this.unwritten.shift(); name !== undefined; name = this.unwritten.shift()) {
      const lambda = this.program.functions.get(name);
      if (lambda !== undefined)
        written.push(this.definition(lambda, this.program.state, this.functionCode(name), name));
    }
    const globals = [...this.program.globals.values()].map((name) => `let ${name};`);
    return { body: [...globals, ...written, `function* main() { ${main} }`].join("\n"), exported };
  }

  private fresh(): number {
    return this.made++;
  }
  private named(kind: string): string {
    return `${kind}$${this.fresh()}`;
  }
  private functionCode(name: string): string {
    const before = this.used.get(name);
    if (before !== undefined) return before;
    const own = this.named(readable(name));
    this.used.set(name, own);
    this.unwritten.push(name);
    return own;
  }

  /** A function: a declaration if it is one of the program's. */
  private definition(lambda: Lambda, outside: State, own = "", name?: string): string {
    const isOne =
      name === undefined ? this.hasOneAnswer(lambda, outside) : this.single.get(name) === true;
    if (!isOne && name === undefined) throw new Uncompiled("a function with several answers");
    const [given, input, again] = [this.named("given"), this.named("input"), this.named("again")];
    const end = this.ending((value) => `${isOne ? "return" : "yield"} ${value};`);
    const next = isOne && name !== undefined ? { ...end, returnsFrom: name } : end;
    const steps = this.body(lambda, outside, input, next);
    // Each round has a variable of its own, as a function that is made there may keep it.
    const inside = `const ${input} = ${given}; ${steps}`;
    const rounds = steps.includes(goRound)
      ? `${again}: for (;;) { ${inside} return undefined; }`
          .replaceAll(goRound, `continue ${again};`)
          .replaceAll(argumentOf, given)
      : inside;
    const text = `function${isOne ? "" : "*"} ${own}(${given}) { ${rounds} }`;
    return name === undefined ? `(${text})` : text;
  }

  private body({ parameter, body }: Lambda, outside: State, input: string, next: Next): string {
    if (parameter.kind === "tuple") throw new Uncompiled("a parameter that is a tuple");
    const id = this.fresh();
    const state = declared({ ...outside, waiting: [], hasOthers: false }, parameter.name, id);
    return this.same({ kind: "unknown", id }, code(input), state, (inside) =>
      this.run(body, inside, next),
    );
  }
  hasOneAnswer(lambda: Lambda, outside: State): boolean {
    return this.looked((next) => this.body(lambda, outside, "input", next));
  }
  private isSingle(expression: Expression, state: State): boolean {
    const before = this.isOne.get(expression);
    if (before !== undefined) return before;
    const inside = { ...closed(state), hasOthers: false };
    const isOne = this.looked((next) => this.run(expression, inside, next));
    this.isOne.set(expression, isOne);
    return isOne;
  }
  /** Whether this code gets to no answer where there may be others. The code itself isn't used. */
  private looked(write: (next: Next) => string): boolean {
    let isOne = true;
    const look = this.ending((_, { hasOthers }) => {
      isOne &&= !hasOthers;
      return "";
    });
    write(look);
    return isOne;
  }

  /** What ends a function or a part of one: nothing may be left that waits. */
  private ending(write: (value: string, state: State) => string): Next {
    return {
      isShort: true,
      write: (result, state) => {
        const value = this.codeOf(result, state);
        if (value === null || state.waiting.length > 0)
          throw new Uncompiled("a step that waits for a value from outside");
        return write(value, state);
      },
    };
  }
  /** The same for what runs inside of something that gives no value to a name outside. */
  private within(outside: State, write: (value: string, state: State) => string): Next {
    return this.ending((value, state) => {
      if (this.given(outside, state).length > 0)
        throw new Uncompiled("a condition that gives a name outside a value");
      return write(value, state);
    });
  }
  /** What had no value before, and has one now. */
  private given(before: State, after: State): readonly number[] {
    const outside = new Set([
      ...before.names.values(),
      ...before.waiting.flatMap(({ names, result }) => [
        ...names.values(),
        ...(result.kind === "unknown" ? [result.id] : []),
      ]),
    ]);
    return [...after.values.keys()].filter((id) => outside.has(id) && !before.values.has(id));
  }

  /** The code of a value, if all of it is known. */
  private codeOf(ref: Ref, state: State): string | null {
    switch (ref.kind) {
      case "code":
        return ref.code;
      case "unknown": {
        const value = state.values.get(ref.id) ?? null;
        if (value === uncertain)
          throw new Uncompiled("a name that has a value after some answers only");
        return value;
      }
      case "tuple": {
        const items = ref.items.map((item) => this.codeOf(item, state));
        const copy = `[${items.join(", ")}]`;
        return items.includes(null) ? null : (state.wholes.get(copy) ?? copy);
      }
    }
  }
  private refOf(atom: Atom, state: State): Ref {
    switch (atom.kind) {
      case "integer":
        return code(atom.value < 0n ? `(${atom.value}n)` : `${atom.value}n`);
      case "char":
        return code(JSON.stringify(atom.value));
      case "tuple":
        return { kind: "tuple", items: atom.items.map((item) => this.refOf(item, state)) };
      case "lambda":
        return code(this.definition(atom, state));
      case "builtin": {
        const test = testOf(atom.name);
        return code(test === null ? "((x) => x)" : `ofType(${test})`);
      }
      case "variable": {
        const called = this.calledFunction(atom, state);
        if (called !== null && this.single.get(called) !== true)
          throw new Uncompiled("a function with several answers as a value");
        if (called !== null) return code(this.functionCode(called));
        const id = state.names.get(atom.name);
        if (id === undefined) throw new Uncompiled(`the name ${atom.name}`);
        return { kind: "unknown", id };
      }
      case "current":
        throw new Uncompiled("references");
    }
  }
  /** The function of the program that this names, if it does, once what that uses has a value. */
  /** The names in the code of functions inside others. */
  private readonly localFunctions = new Set<string>();
  private calledFunction(atom: Atom, state: State): string | null {
    if (atom.kind !== "variable" || !this.program.functions.has(atom.name)) return null;
    if (state.names.get(atom.name) !== this.program.state.names.get(atom.name)) return null;
    for (const name of this.program.needs.get(atom.name) ?? []) {
      const id = this.program.state.names.get(name);
      if (id === undefined || !state.values.has(id))
        throw new Uncompiled("a function that is used before a value that it needs");
    }
    return atom.name;
  }
  /** The code for an expression, with `next` for each of its answers. */
  private run(expression: Expression, state: State, next: Next, isCondition = false): string {
    switch (expression.kind) {
      case "fail":
        return "";
      case "exists": {
        const inner = declared(state, expression.name, this.fresh());
        // What a condition declares is there for the branch after it too.
        const after = isCondition ? next : restoring(next, state);
        return this.run(expression.body, inner, after, isCondition);
      }
      case "sequence": {
        const { first, second } = expression;
        if (
          first.kind === "equal" &&
          first.left.kind === "variable" &&
          second.kind === "variable" &&
          first.left.name === second.name
        ) {
          // `x = e; x` ends with e, so what may be done at the end of a function may be done there.
          const left = this.refOf(first.left, state);
          return this.run(first.right, state, {
            ...next,
            write: (right, after) =>
              this.same(left, right, after, (last) => next.write(left, last)),
          });
        }
        return this.run(expression.first, state, {
          write: (_, after) => this.run(expression.second, after, next, isCondition),
        });
      }
      case "equal": {
        const left = this.refOf(expression.left, state);
        const { right } = expression;
        if (right.kind === "lambda" && left.kind === "unknown" && !state.values.has(left.id)) {
          // The function may call itself.
          const name = this.named("local");
          this.localFunctions.add(name);
          const inside = { ...state, values: new Map(state.values).set(left.id, name) };
          const made = `const ${name} = ${this.definition(right, inside)};`;
          return `${made} ${this.same(left, code(name), state, (last) => next.write(left, last))}`;
        }
        return this.run(right, state, {
          write: (right, after) => this.same(left, right, after, (last) => next.write(left, last)),
        });
      }
      case "arithmetic":
      case "compare":
      case "apply": {
        const result: Ref = { kind: "unknown", id: this.fresh() };
        return this.leaf({ names: state.names, step: expression, result }, state, next, false);
      }
      case "choice": {
        if (next.isShort !== true) return this.apart(expression, state, next);
        const left = this.run(expression.left, { ...state, hasOthers: true }, next);
        return `${left} ${this.run(expression.right, state, next)}`;
      }
      case "if":
        return next.isShort === true
          ? this.branches(expression, state, next)
          : this.apart(expression, state, next);
      case "check":
        if (expression.effect === "iterates") return this.run(expression.body, state, next);
        if (expression.effect === "fails") throw new Uncompiled("a check that something fails");
        return this.once(expression.body, state, next);
      case "one":
        return this.once(expression.body, state, next);
      case "all": {
        const items = this.named("items");
        const push = this.within(state, (item) => `${items}.push(${item});`);
        const body = this.run(expression.body, closed(state), push);
        return `const ${items} = []; ${body} ${next.write(code(items), state)}`;
      }
      case "for":
        return this.loop(expression, state, next);
      case "ascription":
        return this.run(expression.body, state, next);
      case "var":
      case "set":
        throw new Uncompiled("references");
      case "ofType": {
        // Outside of a verification this is the call `type[value]`.
        const { value, type } = expression;
        return this.run({ kind: "apply", callee: type, argument: value }, state, next);
      }
      default:
        return next.write(this.refOf(expression, state), state);
    }
  }
  private branches(
    { condition, thenBody, elseBody }: Extract<Expression, { readonly kind: "if" }>,
    state: State,
    next: Next,
  ): string {
    const done = this.named("done");
    // Once the condition holds there is no way back into it, or to the other branch.
    const then = this.within(state, (_, after) => {
      const inner = { ...state, names: after.names, values: after.values };
      return `${this.run(thenBody, inner, restoring(next, state))} break ${done};`;
    });
    const tested = this.run(condition, closed(state), then, true);
    return `${done}: { ${tested} ${this.run(elseBody, state, next)} }`;
  }
  private loop(
    { condition, body, input }: Extract<Expression, { readonly kind: "for" }>,
    state: State,
    next: Next,
  ): string {
    const [items, loop, isFine] = [this.named("items"), this.named("loop"), this.named("isFine")];
    const inputs = this.named("inputs");
    const round = this.within(state, (_, outer) => {
      // In `xs ⇝ for (c) { e }` each round has an item of xs, which e says something about.
      const itemId = this.fresh();
      const after = input === undefined ? outer : declared(outer, input.item, itemId);
      if (!this.isSingle(body, after))
        throw new Uncompiled("a for with several answers in a round");
      const [block, item] = [this.named("round"), this.named("item")];
      const keep = this.within(outer, (value, last) => {
        const of = input === undefined ? null : this.codeOf({ kind: "unknown", id: itemId }, last);
        return `${item} = ${value}; ${of === null ? "" : `${inputs}.push(${of}); `}break ${block};`;
      });
      const steps = this.run(body, closed(after), keep);
      // A round without an answer makes the whole loop fail.
      return `let ${item}; ${block}: { ${steps} } if (${item} === undefined) { ${isFine} = false; break ${loop}; } ${items}.push(${item});`;
    });
    const rounds = this.run(condition, closed(state), round, true);
    const result = (after: State): string => next.write(code(items), after);
    const then =
      input === undefined
        ? result(state)
        : this.same(this.refOf(input.argument, state), code(inputs), state, result);
    const declaredInputs = input === undefined ? "" : `const ${inputs} = []; `;
    return `${declaredInputs}const ${items} = []; let ${isFine} = true; ${loop}: { ${rounds} } if (${isFine}) { ${then} }`;
  }
  /** Only the first answer. */
  private once(body: Expression, state: State, next: Next): string {
    // A function that returns its first answer leaves the others alone anyway.
    if (next.returnsFrom !== undefined && state.waiting.length === 0)
      return this.run(body, state, next);
    return this.first(body, state, next, true);
  }

  /** So that the code of `next` is there once, for all the answers of a choice or an `if`. */
  private apart(expression: Expression, state: State, next: Next): string {
    if (this.isSingle(expression, state)) return this.first(expression, state, next, false);
    const { body, places, given } = this.collected(
      expression,
      state,
      (values) => `yield [${values.join(", ")}];`,
    );
    const after = this.after(places, given, { ...state, hasOthers: true }, next);
    return `for (const [${places.join(", ")}] of (function* () { ${body} })()) { ${after} }`;
  }
  /** The first answer, and then what comes next. */
  private first(expression: Expression, state: State, next: Next, isClosed: boolean): string {
    const block = this.named("first");
    const { body, places, given } = this.collected(expression, state, (values, into) => {
      const sets = values.map((value, index) => `${into[index] ?? ""} = ${value};`);
      return `${sets.join(" ")} break ${block};`;
    });
    if (given.length > 0 && isClosed)
      throw new Uncompiled("a condition that gives a name outside a value");
    return `let ${places.join(", ")}; ${block}: { ${body} } if (${places[0] ?? ""} !== undefined) { ${this.after(places, given, state, next)} }`;
  }
  /**
   * The code for an expression that puts each answer, and what it gives to names outside, into
   * `places`. A name that only some of the answers give a value, as in `(a := 1 | 2)`, is `undefined`
   * in the others, and no step after it may use it.
   */
  private collected(
    expression: Expression,
    state: State,
    write: (values: readonly string[], places: readonly string[]) => string,
  ): { body: string; places: readonly string[]; given: readonly Given[] } {
    const places = [this.named("result")];
    const ids: number[] = [];
    const inEach: (readonly number[])[] = [];
    const keep = this.ending((value, after) => {
      const given = this.given(state, after);
      inEach.push(given.filter((id) => after.values.get(id) !== uncertain));
      for (const id of given) {
        if (ids.includes(id)) continue;
        ids.push(id);
        places.push(this.named("result"));
      }
      return write([value, ...ids.map((id) => after.values.get(id) || "undefined")], places);
    });
    const body = this.run(expression, closed(state), keep);
    const given = ids.map((id) => ({ id, isCertain: inEach.every((each) => each.includes(id)) }));
    return { body, places, given };
  }
  private after(
    [result = "", ...others]: readonly string[],
    given: readonly Given[],
    state: State,
    next: Next,
  ): string {
    const values = new Map(state.values);
    for (const { id, isCertain } of given) if (!isCertain) values.set(id, uncertain);
    const pairs = given.flatMap(({ id, isCertain }, at): readonly Pair[] =>
      isCertain ? [[{ kind: "unknown", id }, code(others[at] ?? "")]] : [],
    );
    return this.sameAll(pairs, { ...state, values }, (last) => next.write(code(result), last));
  }

  /** Give a value a name, unless it is one. */
  private naming(value: string, then: (name: string) => string): string {
    if (isSimple(value)) return then(value);
    const name = this.named("v");
    return `const ${name} = ${value}; ${then(name)}`;
  }
  /** Two values are the same: a name gets its value, or this is a test. */
  private same(left: Ref, right: Ref, state: State, then: (state: State) => string): string {
    const [one, other] = [this.codeOf(left, state), this.codeOf(right, state)];
    if (one !== null && other !== null) {
      if (one === other) return then(state);
      const isPlain = isNumber(one) || isNumber(other);
      return `if (${isPlain ? `${one} === ${other}` : `same(${one}, ${other})`}) { ${then(state)} }`;
    }
    if (one !== null) return this.taken(right, one, state, then);
    if (other !== null) return this.taken(left, other, state, then);
    if (left.kind === "tuple" && right.kind === "tuple") {
      const { items } = right;
      if (left.items.length !== items.length) return "";
      const pairs = left.items.flatMap((item, at): readonly Pair[] => {
        const partner = items[at];
        return partner === undefined ? [] : [[item, partner]];
      });
      return this.sameAll(pairs, state, then);
    }
    const waiting: Waiting = {
      names: state.names,
      step: { kind: "same", left, right },
      result: left,
    };
    return then({ ...state, waiting: [...state.waiting, waiting] });
  }
  /** A name gets this value, or a tuple with names is matched with it. */
  private taken(open: Ref, value: string, state: State, then: (state: State) => string): string {
    return this.naming(value, (name) => {
      switch (open.kind) {
        case "code":
          throw new Error("What has code is known.");
        case "unknown": {
          const global = this.program.globals.get(open.id);
          const values = new Map(state.values).set(open.id, name);
          const after = this.woken({ ...state, values }, then);
          return global === undefined ? after : `${global} = ${name}; ${after}`;
        }
        case "tuple": {
          const pairs = open.items.map((item, at): Pair => [item, code(`${name}[${at}]`)]);
          const known = (after: State): string => {
            const copy = this.codeOf(open, after);
            const wholes = copy === null ? after.wholes : new Map(after.wholes).set(copy, name);
            return then({ ...after, wholes });
          };
          return `if (isTuple(${name}) && ${name}.length === ${pairs.length}) { ${this.sameAll(pairs, state, known)} }`;
        }
      }
    });
  }
  private sameAll(pairs: readonly Pair[], state: State, then: (state: State) => string): string {
    const [first, ...others] = pairs;
    if (first === undefined) return then(state);
    return this.same(first[0], first[1], state, (after) => this.sameAll(others, after, then));
  }
  /** Run what has waited for a value and can go on now. */
  private woken(state: State, then: (state: State) => string): string {
    const ready = state.waiting.find(({ step, names }) => {
      const has = (ref: Ref) => this.codeOf(ref, state) !== null;
      if (step.kind === "same") return has(step.left) || has(step.right);
      const atoms = step.kind === "apply" ? [step.callee, step.argument] : [step.left, step.right];
      return atoms.every(
        (atom) => atom.kind === "builtin" || has(this.refOf(atom, { ...state, names })),
      );
    });
    if (ready === undefined) return then(state);
    const left = { ...state, waiting: state.waiting.filter((each) => each !== ready) };
    return this.leaf(ready, left, { write: (_, after) => this.woken(after, then) }, true);
  }

  /** A step that is done at once, or waits. */
  private leaf(waiting: Waiting, state: State, after: Next, hasWaited: boolean): string {
    const { step, result, names } = waiting;
    // Names may mean something else here than where a step began to wait.
    const next = hasWaited ? restoring(after, state) : after;
    if (step.kind === "same")
      return this.same(step.left, step.right, state, (after) => next.write(step.left, after));
    /** What comes after a step that has waited knows its result by another name. */
    const give = (value: Ref, after: State): string =>
      hasWaited
        ? this.same(result, value, after, (last) => next.write(result, last))
        : next.write(value, after);
    const wait = (known = result): string =>
      next.write(known, {
        ...state,
        waiting: [...state.waiting, { ...waiting, result: known }],
      });
    const scope = { ...state, names };
    if (step.kind === "apply") return this.call(step, scope, { give, wait, next, hasWaited });
    const left = this.codeOf(this.refOf(step.left, scope), state);
    const right = this.codeOf(this.refOf(step.right, scope), state);
    if (left === null || right === null) return wait();
    if (step.kind === "compare")
      return `if (${left} ${step.operator} ${right}) { ${give(code(left), state)} }`;
    // `+` joins tuples too.
    const isSum = step.operator !== "+" || isNumber(left) || isNumber(right);
    return give(
      code(isSum ? `(${left} ${step.operator} ${right})` : `plus(${left}, ${right})`),
      state,
    );
  }
  private call(
    { callee, argument }: Extract<Expression, { readonly kind: "apply" }>,
    state: State,
    { give, wait, next, hasWaited }: HowToGoOn,
  ): string {
    const given = this.refOf(argument, state);
    const value = this.codeOf(given, state);
    if (callee.kind === "builtin") {
      // `i: int; xs[i]` tests i once it has a value, but what the test gives is i in any case.
      if (value === null) return wait(given);
      const test = testOf(callee.name);
      if (test === null) return give(given, state);
      return this.naming(value, (name) => `if (${test}(${name})) { ${give(code(name), state)} }`);
    }
    const many = { ...state, hasOthers: true };
    const answer = this.named("v");
    const called = this.calledFunction(callee, state);
    if (called !== null && this.single.get(called) !== true) {
      if (value === null || hasWaited)
        throw new Uncompiled("a step with several answers that waits");
      return `for (const ${answer} of ${this.functionCode(called)}(${value})) { ${give(code(answer), many)} }`;
    }
    const of = this.codeOf(this.refOf(callee, state), state);
    // A function with one answer for each value may have several for an argument that has no value yet:
    // `f(x: any)<decides> := { x = 1; 10 } | { x = 2; 20 }` gives x one. These come first, before what
    // comes after the call.
    const isLocal = of !== null && this.localFunctions.has(of);
    if (value === null && (called !== null || isLocal || callee.kind === "lambda"))
      throw new Uncompiled("a call that waits for its argument");
    if (of === null) return wait();
    if (value === null) {
      if (given.kind !== "unknown" || hasWaited)
        throw new Uncompiled("a step with several answers that waits");
      // `xs[i]` for an unknown i is each item in turn.
      const index = this.named("i");
      const inside = this.same(given, code(`BigInt(${index})`), many, (after) =>
        give(code(answer), after),
      );
      return `if (!isTuple(${of})) throw new TypeError("${noTuple}"); for (let ${index} = 0; ${index} < ${of}.length; ${index}++) { const ${answer} = ${of}[${index}]; ${inside} }`;
    }
    const isLast = !hasWaited && !state.hasOthers && state.waiting.length === 0;
    if (called !== null && next.returnsFrom === called && isLast)
      return `{ ${argumentOf} = ${value}; ${goRound} }`;
    const calling = called === null ? `at(${of}, ${value})` : `${of}(${value})`;
    return `const ${answer} = ${calling}; if (${answer} !== undefined) { ${give(code(answer), state)} }`;
  }
}
type Pair = readonly [Ref, Ref];
interface Given {
  readonly id: number;
  readonly isCertain: boolean;
}
/** In place of the code for a name that may have a value or not. */
const uncertain = "";
interface HowToGoOn {
  readonly give: (value: Ref, after: State) => string;
  readonly wait: (known?: Ref) => string;
  readonly next: Next;
  readonly hasWaited: boolean;
}
/** What the code says if it took a function for a tuple. The Machine can still run the program. */
export const noTuple = "This may be no tuple.";
/** Stand for the next round in a function that calls itself at its end, and for its argument. */
const goRound = "@again;";
const argumentOf = "@argument";

const readable = (name: string): string => name.replaceAll(/\W/g, "_");
const declared = (state: State, name: string, id: number): State => ({
  ...state,
  names: new Map(state.names).set(name, id),
});
/** The same, with the names that there were before. */
const restoring = (next: Next, { names }: State): Next => ({
  ...next,
  write: (result, state) => next.write(result, { ...state, names }),
});
/** For code in which nothing goes on that waits outside. */
const closed = (state: State): State => ({ ...state, waiting: [] });

/** Which names of the program, other than functions, each function uses, or one that it calls. */
function globalsUsed(
  functions: ReadonlyMap<string, Lambda>,
  names: ReadonlySet<string>,
): ReadonlyMap<string, ReadonlySet<string>> {
  const reached = (name: string): ReadonlySet<string> => {
    const found = new Set([name]);
    for (const each of found) {
      const lambda = functions.get(each);
      if (lambda === undefined) continue;
      for (const free of freeVariables(lambda)) if (names.has(free)) found.add(free);
    }
    return new Set([...found].filter((each) => !functions.has(each)));
  };
  return new Map([...functions.keys()].map((name) => [name, reached(name)]));
}

interface Compiled {
  readonly body: string;
  /** What the code calls each of the functions that were asked for. */
  readonly exported: ReadonlyMap<string, string>;
}
/** The code of a program without its tests. `proved` are the functions that are proved. */
export function compiled(
  expression: Expression,
  proved: ReadonlySet<string>,
  entries: readonly string[] = [],
): Compiled {
  const program = programOf(expression);
  const single = singleFunctions(program.functions, proved, (lambda, known) =>
    new Compiler(program, known).hasOneAnswer(lambda, program.state),
  );
  return new Compiler(program, single).write(entries);
}
