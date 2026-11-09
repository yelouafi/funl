import {
  builtinNames,
  checkEffects,
  isTypeName,
  freeVariables,
  patternNames,
  splitCondition,
  typedName,
  unreachable,
} from "./ast.ts";
import type { Atom, Expression, Pattern } from "./ast.ts";
import { tokenize } from "./lexer.ts";
import type { Token } from "./lexer.ts";
import { ParseError } from "./source.ts";
import type { SourceRange } from "./source.ts";

type LocatedExpression = Expression & { readonly source: SourceRange };
type LocatedPattern = Pattern & { readonly source: SourceRange };

/** What matching a parameter adds to its function's body, gathered left to right. */
interface ParameterMatch {
  /** The names the source binds, to reject repeats. */
  readonly visible: string[];
  /** Names bound by the body's matches rather than by the pattern, like x in `x: t`. */
  readonly declared: string[];
  readonly statements: LocatedExpression[];
  /** How many unnamed parts have been named so far. */
  anonymous: number;
}

function declareAll(
  names: readonly string[],
  body: LocatedExpression,
  source: SourceRange,
): LocatedExpression {
  return names.reduceRight<LocatedExpression>(
    (inner, name) => ({ kind: "exists", name, body: inner, source }),
    body,
  );
}

/**
 * A name a block declares. As in Essential Verse, where every `x := t` in a
 * block binds x across the whole block, the parser collects a block's names
 * and places their exists once the block is parsed (see placeBinders).
 */
interface Binder {
  readonly name: string;
  readonly range: SourceRange;
  /** False for names the block declares by other means, like a var or an exists. */
  readonly placed: boolean;
  /** A var, whose plain uses read its current value. */
  readonly isVar?: true;
}

/**
 * Wrap each name's exists around the first statement of the block that
 * mentions it, so it scopes over that statement and the rest of the block. No
 * earlier statement mentions the name, so this is the same as an exists over
 * the whole block, by VC's scope extrusion (`e1; ∃x. e2` is `∃x. (e1; e2)` when
 * x is not in e1), while keeping each exists as close to its use as possible:
 * a program that uses every name after declaring it gets the exists it always
 * had. A var scopes over the statements after it, which are its body.
 */
function placeBinders(block: LocatedExpression, binders: readonly Binder[]): LocatedExpression {
  const placed = binders.filter((binder) => binder.placed);
  if (placed.length === 0) return block;
  // The block's statements, along its spine of sequences and vars. A grouped
  // sequence or var, in parentheses or braces, stays one statement, except at
  // the root, which is the block itself.
  const items: { readonly statement: LocatedExpression; readonly scopesRest: boolean }[] = [];
  let rest: LocatedExpression = block;
  for (;;) {
    const grouped = rest !== block && isGrouped(rest);
    if (rest.kind === "sequence" && !grouped) {
      items.push({ statement: located(rest.first, rest.source), scopesRest: false });
      rest = located(rest.second, rest.source);
    } else if (rest.kind === "var" && !grouped) {
      items.push({ statement: rest, scopesRest: true });
      rest = located(rest.body, rest.source);
    } else {
      items.push({ statement: rest, scopesRest: false });
      break;
    }
  }
  const mentions = items.map(({ statement, scopesRest }) =>
    freeVariables(scopesRest && statement.kind === "var" ? statement.value : statement),
  );
  // Each binder's statement, found once: a later statement never moves it.
  const placement = new Map<string, number>();
  for (const binder of placed) {
    const index = mentions.findIndex((names) => names.has(binder.name));
    placement.set(binder.name, index === -1 ? 0 : index);
  }
  let result: LocatedExpression | null = null;
  for (let index = items.length - 1; index >= 0; index--) {
    const item = items[index];
    if (item === undefined) throw new Error("A block's statement must exist.");
    const { statement } = item;
    // The root keeps the block's own range, which may include its delimiters.
    const range = (end: number) =>
      index === 0 ? block.source : { start: statement.source.start, end };
    let scope: LocatedExpression;
    if (result === null) scope = index === 0 ? { ...statement, source: block.source } : statement;
    else if (item.scopesRest && statement.kind === "var") {
      scope = { ...statement, body: result, source: range(result.source.end) };
    } else {
      scope = {
        kind: "sequence",
        first: statement,
        second: result,
        source: range(result.source.end),
      };
    }
    const here = placed.filter((binder) => placement.get(binder.name) === index);
    result = declareAll(
      here.map((binder) => binder.name),
      scope,
      scope.source,
    );
  }
  if (result === null) throw new Error("A block has at least one statement.");
  return result;
}

/**
 * Whether parentheses or braces enclose a sequence or var: its range then
 * extends past its last part, to the closing delimiter.
 */
function isGrouped(expression: LocatedExpression): boolean {
  const last =
    expression.kind === "sequence"
      ? expression.second
      : expression.kind === "var"
        ? expression.body
        : null;
  return last?.source !== undefined && last.source.end !== expression.source.end;
}

/** An operand named before the node that uses it: `name = value`. */
interface Temporary {
  readonly name: string;
  readonly value: LocatedExpression;
}

/** Whether the core accepts the expression where an operand must be simple. */
function isAtom(expression: LocatedExpression): expression is LocatedExpression & Atom {
  switch (expression.kind) {
    case "integer":
    case "variable":
    case "tuple":
    case "lambda":
    case "builtin":
    case "current":
      return true;
    default:
      return false;
  }
}

/** A parsed node always has a source; this narrows a child of a located node. */
function located(expression: Expression, fallback: SourceRange): LocatedExpression {
  return { ...expression, source: expression.source ?? fallback };
}

/** Parse surface notation into the existing core. Scope is checked by Machine. */
export function parse(source: string): LocatedExpression {
  return markReads(new Parser(source).parse(), source);
}

class Parser {
  private readonly source: string;
  private readonly tokens: readonly Token[];
  private position = 0;
  /** The names declared so far in each open block, innermost last. */
  private readonly blocks: Binder[][] = [];
  /** How many operands have been named, for fresh names $1, $2, …. */
  private temporaries = 0;
  /** Nodes that named their operands, with those steps, so an enclosing node can take them over. */
  private readonly namedParts = new WeakMap<
    LocatedExpression,
    { readonly steps: readonly Temporary[]; readonly node: LocatedExpression }
  >();

  constructor(source: string) {
    this.source = source;
    this.tokens = tokenize(source);
  }

  parse(): LocatedExpression {
    const expression = this.inBlock(() => this.sequence());
    if (this.current().kind !== "eof") this.error("Expected end of program.");
    return expression;
  }

  private current(): Token {
    const token = this.tokens[this.position];
    if (token === undefined) throw new Error("Parser advanced past end of input.");
    return token;
  }

  private at(text: string): boolean {
    return this.current().text === text;
  }

  private take(): Token {
    const token = this.current();
    if (token.kind !== "eof") this.position++;
    return token;
  }

  private atSequenceEnd(): boolean {
    return this.current().kind === "eof" || this.at("}") || this.at(")");
  }

  private expect(text: string): Token {
    if (!this.at(text)) this.error(`Expected '${text}'.`);
    return this.take();
  }

  private identifier(): Token {
    if (this.current().kind !== "identifier") this.error("Expected a variable name.");
    return this.take();
  }

  private error(message: string, range = this.current().range): never {
    throw new ParseError(message, this.source, range);
  }

  /**
   * Build a node whose operands must be atoms, naming any other operand first,
   * as VC's desugaring into A-normal form does and Essential Verse's matching
   * does for arguments: `f(g(x))` is `exists $1 { $1 = g(x); f($1) }`. The
   * operands are named left to right, so their choices and effects keep the
   * source order. The names start with $, which source cannot write, and the
   * debugger shows them as intermediate values.
   */
  private named(
    build: (atom: (operand: LocatedExpression) => Atom) => LocatedExpression,
  ): LocatedExpression {
    // A first pass finds the operands, in order, without building anything.
    const operands: LocatedExpression[] = [];
    build((operand) => {
      operands.push(operand);
      return { kind: "tuple", items: [] };
    });
    // A use of a var reads it where it is written. When a later operand runs
    // as an earlier step, an earlier operand that reads a var must be read in
    // a step of its own first, or it would see that operand's sets:
    // `x + { set x = 1; x }` reads x before the set.
    const compound = operands.map(
      (operand) => !isAtom(operand) || (this.namedParts.get(operand)?.steps.length ?? 0) > 0,
    );
    const lastCompound = compound.lastIndexOf(true);
    const temporaries: Temporary[] = [];
    const name = (value: LocatedExpression): Atom => {
      const fresh = `$${++this.temporaries}`;
      temporaries.push({ name: fresh, value });
      return { kind: "variable", name: fresh, source: value.source };
    };
    let index = 0;
    const node = build((operand) => {
      const position = index++;
      const read = (atom: LocatedExpression & Atom): Atom =>
        position < lastCompound && this.readsVar(atom) ? name(atom) : atom;
      if (isAtom(operand)) return read(operand);
      // An operand that named its own parts, like `read(r) + 1` or the tuple
      // in `write(r, read(r) + 1)`, hands its steps over, so the core is one
      // flat list of steps, `$1 = read(r); $2 = $1 + 1; write(r, $2)`, rather
      // than nested exists. The steps keep their order.
      const parts = this.namedParts.get(operand);
      if (parts !== undefined) temporaries.push(...parts.steps);
      const value = parts?.node ?? operand;
      return isAtom(value) ? read(value) : name(value);
    });
    if (temporaries.length === 0) return node;
    const steps = temporaries.reduceRight<LocatedExpression>(
      (rest, { name, value }) => ({
        kind: "sequence",
        first: {
          kind: "equal",
          left: { kind: "variable", name, source: value.source },
          right: value,
          source: value.source,
        },
        second: rest,
        source: node.source,
      }),
      node,
    );
    const named = declareAll(
      temporaries.map(({ name }) => name),
      steps,
      node.source,
    );
    this.namedParts.set(named, { steps: temporaries, node });
    return named;
  }

  /** Whether an atom uses a var in scope, so that evaluating it reads the var. */
  private readsVar(atom: Atom): boolean {
    switch (atom.kind) {
      case "variable":
        return this.blocks.some((block) =>
          block.some((binder) => binder.isVar === true && binder.name === atom.name),
        );
      case "tuple":
        return atom.items.some((item) => this.readsVar(item));
      default:
        return false;
    }
  }

  /** A grouping's copy of a node, with the parts it named, for a wider source range. */
  private regrouped(node: LocatedExpression, source: SourceRange): LocatedExpression {
    const grouped = { ...node, source };
    const parts = this.namedParts.get(node);
    // The part that remains once the steps are taken over is what the grouping
    // encloses, so it takes the wider range too.
    if (parts !== undefined) {
      this.namedParts.set(grouped, { steps: parts.steps, node: { ...parts.node, source } });
    }
    return grouped;
  }

  /**
   * Parse a block: a scope for the names declared in it, as Essential Verse's
   * blocks are. The program, each choice branch, a function's body, an if's or
   * for's condition and bodies, and the bodies of one, all and exists are
   * blocks; parentheses and braces only group. A name may be declared once per
   * block, as in Verse, but a nested block may declare it again, shadowing it.
   */
  private inBlock(
    parse: () => LocatedExpression,
    declared: readonly Binder[] = [],
  ): LocatedExpression {
    this.blocks.push([...declared]);
    const block = parse();
    const binders = this.blocks.pop();
    if (binders === undefined) throw new Error("Blocks are opened and closed in pairs.");
    return placeBinders(block, binders);
  }

  private declareName(binder: Binder): void {
    const block = this.blocks.at(-1);
    if (block === undefined) throw new Error("A name is declared inside a block.");
    if (block.some((other) => other.name === binder.name)) {
      this.error(`${binder.name} is already declared in this block.`, binder.range);
    }
    block.push(binder);
  }

  /**
   * Statements separated by `;`. A declaration `x := e` or `x: t` is an
   * ordinary statement: its name belongs to the enclosing block, which scopes
   * it over all its statements, so a use may even come first.
   */
  private sequence(): LocatedExpression {
    if (this.at("var")) return this.varDeclaration();
    const first = this.choice();
    this.rejectStrayAnnotation();
    if (!this.at(";")) return first;
    this.take();
    if (this.atSequenceEnd()) return first;
    const second = this.sequence();
    return {
      kind: "sequence",
      first,
      second,
      source: { start: first.source.start, end: second.source.end },
    };
  }

  /**
   * `var x := value; body`, Verse's mutable variable. Like `:=` it scopes over
   * the rest of the sequence, which must not be empty. Plain uses of x in the
   * body read its current value; markReads rewrites them once parsing ends.
   */
  private varDeclaration(): LocatedExpression {
    const start = this.expect("var").range.start;
    const name = this.identifier();
    this.declareName({ name: name.text, range: name.range, placed: false, isVar: true });
    this.expect(":=");
    const value = this.choice();
    this.rejectStrayAnnotation();
    this.expect(";");
    if (this.atSequenceEnd()) this.error("A var needs code after it that uses it.");
    const body = this.sequence();
    return {
      kind: "var",
      name: name.text,
      value,
      body,
      source: { start, end: body.source.end },
    };
  }

  /** `set x = value`: the value extends through choices, like a declaration's. */
  private assignment(): LocatedExpression {
    const start = this.expect("set").range.start;
    const name = this.identifier();
    this.expect("=");
    const value = this.choice();
    return {
      kind: "set",
      name: name.text,
      value,
      source: { start, end: value.source.end },
    };
  }

  /** A `:` after something other than a name being declared, like `f(1): int`. */
  private rejectStrayAnnotation(): void {
    if (this.at(":")) {
      this.error("A type annotation x: t declares the name x; it cannot follow other code.");
    }
  }

  /** `x := e`, after the name: the equation `x = e`. */
  private definition(name: Token): LocatedExpression {
    this.expect(":=");
    const value = this.choice();
    return {
      kind: "equal",
      left: { kind: "variable", name: name.text, source: name.range },
      right: value,
      source: { start: name.range.start, end: value.source.end },
    };
  }

  /**
   * `x: t`, after the name, where `input` names the value being matched.
   * As in Essential Verse, `x: t` is `x := :t`, and matching input against
   * `:t` applies t to it, so x is the type's result: `x = t[input]`. For int
   * and tuple, which return their argument, x and input end up equal.
   */
  private typed(name: Token, input: string): LocatedExpression {
    this.expect(":");
    const type = this.application();
    const source = { start: name.range.start, end: type.source.end };
    return {
      kind: "equal",
      left: { kind: "variable", name: name.text, source: name.range },
      right: this.named((atom) => ({
        kind: "apply",
        callee: atom(type),
        argument: { kind: "variable", name: input, source: name.range },
        source,
      })),
      source,
    };
  }

  private choice(): LocatedExpression {
    if (this.startsFunction()) {
      const match: ParameterMatch = { visible: [], declared: [], statements: [], anonymous: 0 };
      // The function is a block: declarations inside its parameter, as in
      // `(x := { y := 1; y }) => …`, are created for each call.
      this.blocks.push([]);
      const parameter = this.parameter(match);
      const repeated = match.visible.find((name, index, names) => names.indexOf(name) !== index);
      if (repeated !== undefined) {
        this.error(`Parameter ${repeated} appears twice in the pattern.`, parameter.source);
      }
      this.expect("=>");
      // The matches run first, left to right, then the body: `(x: int) => e`
      // is `x' => exists x { x = int[x']; e }`.
      const rest = this.inBlock(() => this.choice());
      const matched = match.statements.reduceRight<LocatedExpression>(
        (second, first) => ({
          kind: "sequence",
          first,
          second,
          source: { start: first.source.start, end: second.source.end },
        }),
        rest,
      );
      const local = this.blocks.pop();
      if (local === undefined) throw new Error("Blocks are opened and closed in pairs.");
      const clash = local.find((binder) => match.visible.includes(binder.name));
      if (clash !== undefined) {
        this.error(`${clash.name} is already declared in this block.`, clash.range);
      }
      const body = declareAll(match.declared, placeBinders(matched, local), matched.source);
      return {
        kind: "lambda",
        parameter,
        body,
        source: { start: parameter.source.start, end: body.source.end },
      };
    }
    // Each branch of a choice is a block. Whether the operand is a branch is
    // known only after it, so its names are collected apart, then either
    // scoped to the branch or handed to the enclosing block.
    this.blocks.push([]);
    const operand = this.operand();
    const names = this.blocks.pop();
    if (names === undefined) throw new Error("Blocks are opened and closed in pairs.");
    if (!this.at("|")) {
      for (const binder of names) this.declareName(binder);
      return operand;
    }
    const left = placeBinders(operand, names);
    this.take();
    const right = this.inBlock(() => this.choice());
    return {
      kind: "choice",
      left,
      right,
      source: { start: left.source.start, end: right.source.end },
    };
  }

  /**
   * A declaration, `x := e` or `x: t`, or an equation. `x: t` matches a new
   * unknown x' against `:t`, so it declares x' too.
   */
  private operand(): LocatedExpression {
    const marker = this.tokens[this.position + 1]?.text;
    if (this.current().kind !== "identifier" || (marker !== ":=" && marker !== ":")) {
      return this.equation();
    }
    const name = this.take();
    this.declareName({ name: name.text, range: name.range, placed: true });
    if (marker === ":=") return this.definition(name);
    this.declareName({ name: typedName(name.text), range: name.range, placed: true });
    const typed = this.typed(name, typedName(name.text));
    if (this.at("=>")) this.error("Put a typed parameter in parentheses: (x: t) => ….");
    return typed;
  }

  /** `n =>` or a parenthesized pattern followed by `=>`, like `(lo, hi) =>`. */
  private startsFunction(): boolean {
    if (this.current().kind === "identifier") return this.tokens[this.position + 1]?.text === "=>";
    if (!this.at("(")) return false;
    let depth = 0;
    for (let index = this.position; index < this.tokens.length; index++) {
      const text = this.tokens[index]?.text;
      if (text === "(") depth++;
      if (text === ")") depth--;
      if (depth === 0) return this.tokens[index + 1]?.text === "=>";
    }
    return false;
  }

  /**
   * A function's parameter, a term matched against the argument as in
   * Essential Verse's `λu. u ⇝ t`. It compiles to a core pattern, which binds
   * the argument's parts, plus statements run before the body:
   *
   * - `x` binds the part to x.
   * - `(t1, t2)` splits a tuple and matches each part; as for tuples, `(t,)`
   *   has one item and `(t)` is t.
   * - `x: t` is `x := :t`: the part, named x', is checked by t, and x is
   *   bound to the result, `x = t[x']`.
   * - `:t` checks the part with t and binds nothing.
   * - `x := e` binds the part to x and requires it to equal e: `x = e`.
   * - An integer requires the part to equal it.
   *
   * Parts that the source leaves unnamed get the names '1, '2, …, which no
   * source name can clash with. Only names, tuples and `x: t` are allowed
   * outside parentheses, where `n => …` must stay a plain name.
   */
  private parameter(match: ParameterMatch, parenthesized = false): LocatedPattern {
    const start = this.current().range.start;
    if (parenthesized && (this.at(":") || this.current().kind === "integer" || this.at("-"))) {
      const input = `'${++match.anonymous}`;
      const source = this.current().range;
      if (this.at(":")) {
        this.take();
        const type = this.application();
        const range = { start, end: type.source.end };
        match.statements.push(
          this.named((atom) => ({
            kind: "apply",
            callee: atom(type),
            argument: { kind: "variable", name: input, source },
            source: range,
          })),
        );
        return { kind: "name", name: input, source: range };
      }
      const literal = this.primary();
      match.statements.push({
        kind: "equal",
        left: { kind: "variable", name: input, source: literal.source },
        right: literal,
        source: literal.source,
      });
      return { kind: "name", name: input, source: literal.source };
    }
    if (!this.at("(")) {
      const name = this.identifier();
      match.visible.push(name.text);
      if (parenthesized && this.at(":")) {
        const input = typedName(name.text);
        const check = this.typed(name, input);
        match.declared.push(name.text);
        match.statements.push(check);
        return { kind: "name", name: input, source: check.source };
      }
      if (parenthesized && this.at(":=")) {
        const definition = this.definition(name);
        match.statements.push(definition);
        return { kind: "name", name: name.text, source: definition.source };
      }
      return { kind: "name", name: name.text, source: name.range };
    }
    this.take();
    const items: LocatedPattern[] = [];
    let trailingComma = false;
    while (!this.at(")")) {
      items.push(this.parameter(match, true));
      trailingComma = this.at(",");
      if (!trailingComma) break;
      this.take();
    }
    const end = this.expect(")").range.end;
    const [only] = items;
    if (only !== undefined && items.length === 1 && !trailingComma) {
      return { ...only, source: { start, end } };
    }
    return { kind: "tuple", items, source: { start, end } };
  }

  private equation(): LocatedExpression {
    const left = this.comparison();
    if (!this.at("=")) return left;
    this.take();
    const right = this.comparison();
    return this.named((atom) => ({
      kind: "equal",
      left: atom(left),
      right,
      source: { start: left.source.start, end: right.source.end },
    }));
  }

  private comparison(): LocatedExpression {
    const left = this.addition();
    const operator = this.current().text;
    if (operator !== "<" && operator !== "<=" && operator !== ">" && operator !== ">=") return left;
    this.take();
    const right = this.addition();
    return this.named((atom) => ({
      kind: "compare",
      operator,
      left: atom(left),
      right: atom(right),
      source: { start: left.source.start, end: right.source.end },
    }));
  }

  private addition(): LocatedExpression {
    let left = this.multiplication();
    while (this.at("+") || this.at("-")) {
      const operator = this.take().text === "+" ? "+" : "-";
      const right = this.multiplication();
      const first = left;
      left = this.named((atom) => ({
        kind: "arithmetic",
        operator,
        left: atom(first),
        right: atom(right),
        source: { start: first.source.start, end: right.source.end },
      }));
    }
    return left;
  }

  private multiplication(): LocatedExpression {
    let left = this.application();
    while (this.at("*")) {
      this.take();
      const right = this.application();
      const first = left;
      left = this.named((atom) => ({
        kind: "arithmetic",
        operator: "*",
        left: atom(first),
        right: atom(right),
        source: { start: first.source.start, end: right.source.end },
      }));
    }
    return left;
  }

  /**
   * As in Verse, `f[x]` is the plain call, which may fail or give several
   * results, and `f(x)` is `check<succeeds>{f[x]}`: it must give exactly one.
   * Both take a tuple for several arguments: `f(a, b)`, `f[a, b]`, `f[]`.
   * alloc, read and write always give one result, so their calls are not
   * wrapped; the check would only add a search around them.
   */
  private application(): LocatedExpression {
    let callee = this.primary();
    while (this.at("(") || this.at("[")) {
      const checked = this.at("(");
      const argument = checked ? this.parenthesized() : this.arguments("[", "]");
      const applied = callee;
      const source = { start: applied.source.start, end: argument.source.end };
      const wrap = checked && !(applied.kind === "builtin" && !isTypeName(applied.name));
      callee = this.named((atom): LocatedExpression => {
        const call: LocatedExpression = {
          kind: "apply",
          callee: atom(applied),
          argument: atom(argument),
          source,
        };
        return wrap ? { kind: "check", effect: "succeeds", body: call, source } : call;
      });
    }
    return callee;
  }

  /** `check<fx>{ e }`, with fx one of succeeds, decides and fails. */
  private check(): LocatedExpression {
    const start = this.expect("check").range.start;
    this.expect("<");
    const token = this.current();
    const effect = checkEffects.find((name) => name === token.text);
    if (effect === undefined) {
      this.error("Expected an effect: succeeds, decides or fails.");
    }
    this.take();
    this.expect(">");
    this.expect("{");
    const body = this.inBlock(() => this.sequence());
    const end = this.expect("}").range.end;
    return { kind: "check", effect, body, source: { start, end } };
  }

  private primary(): LocatedExpression {
    const token = this.current();
    if (token.kind === "integer" || this.at("-")) {
      const negative = this.at("-");
      if (negative) this.take();
      if (this.current().kind !== "integer") this.error("Expected an integer literal after '-'.");
      const digits = this.take();
      return {
        kind: "integer",
        value: BigInt(digits.text) * (negative ? -1n : 1n),
        source: { start: token.range.start, end: digits.range.end },
      };
    }
    if (token.kind === "identifier") {
      this.take();
      return { kind: "variable", name: token.text, source: token.range };
    }
    const builtin = builtinNames.find((name) => name === token.text);
    if (builtin !== undefined) {
      this.take();
      return { kind: "builtin", name: builtin, source: token.range };
    }
    if (this.at("fail")) {
      this.take();
      return { kind: "fail", source: token.range };
    }
    if (this.at("exists")) return this.exists();
    if (this.at("check")) return this.check();
    if (this.at("set")) return this.assignment();
    if (this.at("if")) return this.conditional();
    if (this.at("for")) return this.loop();
    if (token.text === "all" || token.text === "one") {
      this.take();
      this.expect("{");
      const body = this.inBlock(() => this.sequence());
      const end = this.expect("}").range.end;
      return { kind: token.text, body, source: { start: token.range.start, end } };
    }
    if (this.at("(")) return this.parenthesized();
    if (this.at("{")) {
      this.take();
      const body = this.sequence();
      const end = this.expect("}").range.end;
      return this.regrouped(body, { start: token.range.start, end });
    }
    return this.error("Expected an expression.");
  }

  private exists(): LocatedExpression {
    const start = this.expect("exists").range.start;
    const names = [this.identifier()];
    while (this.at(",")) {
      this.take();
      names.push(this.identifier());
    }
    this.expect("{");
    let body = this.inBlock(() => {
      for (const name of names)
        this.declareName({ name: name.text, range: name.range, placed: false });
      return this.sequence();
    });
    const source = { start, end: this.expect("}").range.end };
    // Each nested binder originates from this same surface exists expression.
    for (const name of names.reverse()) {
      body = { kind: "exists", name: name.text, body, source };
    }
    return body;
  }

  /** `if (condition) then { … } else { … }`; braces keep each body's extent unambiguous. */
  private conditional(): LocatedExpression {
    const start = this.expect("if").range.start;
    this.expect("(");
    const condition = this.inBlock(() => this.sequence());
    this.expect(")");
    this.expect("then");
    const thenBody = this.inBlock(() => this.block());
    this.expect("else");
    const elseBody = this.inBlock(() => this.block());
    return {
      kind: "if",
      condition,
      thenBody,
      elseBody,
      source: { start, end: elseBody.source.end },
    };
  }

  /** `for (condition) { … }`: the body runs once per success of the condition. */
  private loop(): LocatedExpression {
    const start = this.expect("for").range.start;
    this.expect("(");
    const condition = this.inBlock(() => this.sequence());
    this.expect(")");
    const body = this.inBlock(() => this.block());
    return { kind: "for", condition, body, source: { start, end: body.source.end } };
  }

  private block(): LocatedExpression {
    if (!this.at("{")) this.error("Expected '{'.");
    return this.primary();
  }

  private parenthesized(): LocatedExpression {
    return this.arguments("(", ")");
  }

  /**
   * `( … )` or a call's `[ … ]`: empty is (), one expression is itself (a
   * grouping), and a comma makes a tuple, with a trailing comma allowed.
   */
  private arguments(open: "(" | "[", close: ")" | "]"): LocatedExpression {
    const start = this.expect(open).range.start;
    if (this.at(close)) {
      return { kind: "tuple", items: [], source: { start, end: this.take().range.end } };
    }
    const first = this.sequence();
    if (!this.at(",")) return this.regrouped(first, { start, end: this.expect(close).range.end });
    const parts = [first];
    while (this.at(",")) {
      this.take();
      if (this.at(close)) break;
      parts.push(this.sequence());
    }
    const source = { start, end: this.expect(close).range.end };
    return this.named((atom) => ({ kind: "tuple", items: parts.map(atom), source }));
  }
}

/**
 * Resolve each plain use of a var to a read of its current value, following
 * the same scopes as freeVariables: any other binder of the name, such as a
 * parameter or `x := …`, shadows the var. `set x` must name a var in scope.
 */
function markReads(program: LocatedExpression, source: string): LocatedExpression {
  function atom(node: Atom, vars: ReadonlySet<string>): Atom {
    switch (node.kind) {
      case "variable":
        return vars.has(node.name) ? { ...node, kind: "current" } : node;
      case "tuple":
        return { ...node, items: node.items.map((item) => atom(item, vars)) };
      case "lambda":
        return {
          ...node,
          body: visit(node.body, without(vars, patternNames(node.parameter))),
        };
      case "integer":
      case "builtin":
      case "current":
        return node;
      default:
        return unreachable(node);
    }
  }
  function visit(node: Expression, vars: ReadonlySet<string>): Expression {
    switch (node.kind) {
      case "integer":
      case "variable":
      case "tuple":
      case "lambda":
      case "builtin":
      case "current":
        return atom(node, vars);
      case "exists":
        return { ...node, body: visit(node.body, without(vars, [node.name])) };
      case "var":
        return {
          ...node,
          value: visit(node.value, vars),
          body: visit(node.body, new Set([...vars, node.name])),
        };
      case "set":
        if (!vars.has(node.name)) {
          const range = node.source ?? { start: 0, end: source.length };
          throw new ParseError(
            `set ${node.name} needs a var ${node.name} in scope.`,
            source,
            range,
          );
        }
        return { ...node, value: visit(node.value, vars) };
      case "all":
      case "one":
      case "check":
        return { ...node, body: visit(node.body, vars) };
      case "if": {
        const inner = without(vars, splitCondition(node.condition).names);
        return {
          ...node,
          condition: visit(node.condition, inner),
          thenBody: visit(node.thenBody, inner),
          elseBody: visit(node.elseBody, vars),
        };
      }
      case "for": {
        const inner = without(vars, splitCondition(node.condition).names);
        return { ...node, condition: visit(node.condition, inner), body: visit(node.body, inner) };
      }
      case "sequence":
        return { ...node, first: visit(node.first, vars), second: visit(node.second, vars) };
      case "choice":
        return { ...node, left: visit(node.left, vars), right: visit(node.right, vars) };
      case "equal":
        return { ...node, left: atom(node.left, vars), right: visit(node.right, vars) };
      case "arithmetic":
      case "compare":
        return { ...node, left: atom(node.left, vars), right: atom(node.right, vars) };
      case "apply":
        return { ...node, callee: atom(node.callee, vars), argument: atom(node.argument, vars) };
      case "fail":
        return node;
      default:
        return unreachable(node);
    }
  }
  const marked = visit(program, new Set());
  return { ...marked, source: program.source };
}

function without(vars: ReadonlySet<string>, names: readonly string[]): ReadonlySet<string> {
  return names.some((name) => vars.has(name))
    ? new Set([...vars].filter((name) => !names.includes(name)))
    : vars;
}
