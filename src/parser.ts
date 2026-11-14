import {
  builtinNames,
  checkEffects,
  defaultEffect,
  heapEffects,
  isTypeName,
  freeVariables,
  patternNames,
  splitCondition,
  typedName,
  unreachable,
} from "./ast.ts";
import type { Atom, Effects, Expression, HeapEffect, Pattern } from "./ast.ts";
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
  /**
   * The same matches for a contract (see contract), which also needs the
   * match's value: `:t` names its result, `'2 = t['1]`, which a function's own
   * parameter discards. The result names are declared in valueDeclared.
   */
  readonly valueStatements: LocatedExpression[];
  readonly valueDeclared: string[];
  /** How many unnamed parts have been named so far. */
  anonymous: number;
}

/** What parsing a parameter item changes, saved to back up over a form that does not fit. */
interface ParameterState {
  readonly position: number;
  readonly temporaries: number;
  readonly wrapped: number;
  readonly binders: number;
  readonly visible: number;
  readonly declared: number;
  readonly statements: number;
  readonly valueStatements: number;
  readonly valueDeclared: number;
  readonly anonymous: number;
}

/** A parameter's core pattern, and the value its match gives, built from the pattern's names. */
interface MatchedParameter {
  readonly pattern: LocatedPattern;
  readonly value: Atom;
}

/**
 * A function term used as a contract: given the function f to wrap, the
 * wrapper. As in Essential Verse's MFUN, matching f against `(at) => bt`
 * gives `λu. p := (u ⇝ at); q := f[p]; q ⇝ bt`.
 */
type Contract = (wrapped: Atom) => LocatedExpression;

type MatchName = Extract<Atom, { readonly kind: "variable" }> & { readonly source: SourceRange };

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
function placeBinders(
  block: LocatedExpression,
  binders: readonly Binder[],
  copied: (from: Expression, to: Expression) => void = () => {},
): LocatedExpression {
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
  // A name no statement mentions needs no exists, like the x' of an
  // `x: t` whose match against a parameter's part replaced it.
  const placement = new Map<string, number>();
  for (const binder of placed) {
    const index = mentions.findIndex((names) => names.has(binder.name));
    if (index !== -1) placement.set(binder.name, index);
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
    if (result === null) {
      scope = index === 0 ? { ...statement, source: block.source } : statement;
      copied(statement, scope);
    } else if (item.scopesRest && statement.kind === "var") {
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
/**
 * A function term's or function type's effects, with Verse's default count:
 * none written is `<succeeds>`, marked `defaulted` (Effects). Heap effects
 * have no default here: without one, none is checked.
 */
function withDefaultCount(written: Effects | null): Effects {
  if (written?.effect !== undefined) return written;
  return { ...written, effect: defaultEffect, defaulted: true };
}

function located(expression: Expression, fallback: SourceRange): LocatedExpression {
  // A node that has its range is kept as it is, so the parser's notes on it,
  // such as a term's contract, still find it.
  return isLocated(expression) ? expression : { ...expression, source: fallback };
}

function isLocated(expression: Expression): expression is LocatedExpression {
  return expression.source !== undefined;
}

/** `part = value; part`: a match against a term that is only a value. */
function equation(part: Atom, value: Expression): LocatedExpression {
  const source = value.source ?? part.source ?? { start: 0, end: 0 };
  return {
    kind: "sequence",
    first: { kind: "equal", left: part, right: value, source },
    second: part,
    source,
  };
}

/**
 * Parse surface notation into the existing core. A parameter name, an
 * occurrence, must be in scope here; other names are checked by Machine.
 */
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
    Expression,
    { readonly steps: readonly Temporary[]; readonly node: LocatedExpression }
  >();

  /** Every function term's contract, for when it is matched against a value. */
  private readonly contracts = new WeakMap<Expression, Contract>();
  /** The `:t` terms, by the builder of `t[u]` for a given u. */
  private readonly typeTerms = new WeakMap<Expression, (input: Atom) => LocatedExpression>();
  /** Each tuple term's items as written, before ANF named them. */
  private readonly tupleItems = new WeakMap<Expression, readonly Expression[]>();
  /** Each equation `t1 = t2` as written, before ANF named its left side. */
  private readonly equations = new WeakMap<
    Expression,
    { readonly left: Expression; readonly right: Expression }
  >();
  /** Each definition `x := t`, as the name and its term. */
  private readonly definitions = new WeakMap<
    Expression,
    { readonly name: Atom; readonly value: Expression }
  >();
  /** How many wrapped values have been named, for fresh names 'u1, 'u2, …. */
  private wrapped = 0;
  /** Each `e1 where e2` as written, for when it is matched (MWhere). */
  private readonly whereTerms = new WeakMap<
    Expression,
    { readonly left: Expression; readonly right: Expression }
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
    // Grouping a function or a :t term keeps what it means as a term.
    this.carried(node, grouped);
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
    return placeBinders(block, binders, this.carried);
  }

  /** A copy of a term, like a grouped or placed one, matches as the term does. */
  private readonly carried = (from: Expression, to: Expression): void => {
    const contract = this.contracts.get(from);
    if (contract !== undefined) this.contracts.set(to, contract);
    const typeTerm = this.typeTerms.get(from);
    if (typeTerm !== undefined) this.typeTerms.set(to, typeTerm);
    const parts = this.namedParts.get(from);
    if (parts !== undefined) this.namedParts.set(to, parts);
    const items = this.tupleItems.get(from);
    if (items !== undefined) this.tupleItems.set(to, items);
    const definition = this.definitions.get(from);
    if (definition !== undefined) this.definitions.set(to, definition);
    const equation = this.equations.get(from);
    if (equation !== undefined) this.equations.set(to, equation);
    const where = this.whereTerms.get(from);
    if (where !== undefined) this.whereTerms.set(to, where);
  };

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
    const first = this.whereExpression();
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
    // As the reference's `Def := … ':=' (BraceInd | Def)`, the value includes
    // a where: `x := 1 | 2 where c` is `x := ((1 | 2) where c)`.
    const value = this.whereExpression();
    const left: Atom = { kind: "variable", name: name.text, source: name.range };
    const definition: LocatedExpression = {
      kind: "equal",
      left,
      right: value,
      source: { start: name.range.start, end: value.source.end },
    };
    this.definitions.set(definition, { name: left, value });
    return definition;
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
    const check = (argument: Atom): LocatedExpression =>
      this.named((atom) => ({
        kind: "apply",
        callee: atom(type),
        argument,
        source,
        typeCheck: true,
      }));
    const left: Atom = { kind: "variable", name: name.text, source: name.range };
    const annotation: LocatedExpression = {
      kind: "equal",
      left,
      right: check({ kind: "variable", name: input, source: name.range }),
      source,
    };
    // As a term, x: t is x := :t, whatever value it is matched against.
    const typeTerm: LocatedExpression = { kind: "tuple", items: [], source };
    this.typeTerms.set(typeTerm, check);
    this.definitions.set(annotation, { name: left, value: typeTerm });
    return annotation;
  }

  private choice(): LocatedExpression {
    if (this.startsFunction()) {
      const match: ParameterMatch = {
        visible: [],
        declared: [],
        statements: [],
        valueStatements: [],
        valueDeclared: [],
        anonymous: 0,
      };
      // The function is a block: declarations inside its parameter, as in
      // `(x := { y := 1; y }) => …`, are created for each call.
      this.blocks.push([]);
      const { pattern: parameter, value } = this.parameter(match);
      const repeated = match.visible.find((name, index, names) => names.indexOf(name) !== index);
      if (repeated !== undefined) {
        this.error(`Parameter ${repeated} appears twice in the pattern.`, parameter.source);
      }
      const effect = withDefaultCount(this.declaredEffect());
      // A range, `(p)<fx>: t => e`, in the parameters' scope.
      const range = this.at(":") ? this.typeTerm() : null;
      this.expect("=>");
      // The matches run first, left to right, then the body: `(x: int) => e`
      // is `x' => exists x { x = int[x']; e }`.
      const rest = this.inBlock(() => this.whereExpression());
      // With a range the result is matched against it: `q := e; t[q]`.
      const output = range === null ? null : this.freshMatchName(range.source);
      const body_ =
        range === null || output === null
          ? rest
          : ({
              kind: "sequence",
              // This occurrence of the result's name stands where the body is.
              first: {
                kind: "equal",
                left: { ...output, source: rest.source },
                right: rest,
                source: rest.source,
              },
              second: this.rangeMatch(output, range),
              // The range is written before the arrow: the sequence spans both.
              source: {
                start: Math.min(range.source.start, rest.source.start),
                end: rest.source.end,
              },
            } satisfies LocatedExpression);
      // The same match on its own, for the analysis, made in this block too.
      const input = range === null ? null : this.freshMatchName(range.source);
      const rangeCheck = range === null || input === null ? null : this.rangeMatch(input, range);
      const matched = match.statements.reduceRight<LocatedExpression>(
        (second, first) => ({
          kind: "sequence",
          first,
          second,
          source: { start: first.source.start, end: second.source.end },
        }),
        body_,
      );
      const local = this.blocks.pop();
      if (local === undefined) throw new Error("Blocks are opened and closed in pairs.");
      const clash = local.find((binder) => match.visible.includes(binder.name));
      if (clash !== undefined) {
        this.error(`${clash.name} is already declared in this block.`, clash.range);
      }
      const body = declareAll(
        output === null ? match.declared : [...match.declared, output.name],
        placeBinders(matched, local, this.carried),
        matched.source,
      );
      const source = { start: parameter.source.start, end: body.source.end };
      const lambda: LocatedExpression = {
        kind: "lambda",
        parameter,
        body,
        source,
        declared: { ...effect, domain: match.statements.length },
        ...(rangeCheck === null || input === null
          ? {}
          : { range: { input: input.name, check: rangeCheck, domain: match.statements.length } }),
      };
      this.contracts.set(lambda, (wrapped) => {
        // A function type's range is its body, after the arrow.
        if (range !== null) {
          this.error("A function type has its range after =>, as (:int) => :nat.", range.source);
        }
        // MFUN's λu. p := (u ⇝ at); q := f[p]; q ⇝ bt, with p the parameter's
        // value and q named like the parameter's unnamed parts.
        // Fresh at each build: a nested wrapper must not capture this result.
        const q = this.freshMatchName(rest.source);
        const result = q.name;
        const call: LocatedExpression = {
          kind: "equal",
          left: q,
          // The wrapped function is called here, in the contract's own code.
          right: {
            kind: "apply",
            callee: { ...wrapped, source },
            argument: value,
            source,
            assumed: effect,
          },
          source,
        };
        // Verify checks the call and the range match, after the domain's.
        const steps = [...match.valueStatements, call].reduceRight<LocatedExpression>(
          (second, first) => ({ kind: "sequence", first, second, source }),
          this.rangeMatch(q, rest),
        );
        return {
          kind: "lambda",
          parameter,
          declared: { ...effect, domain: match.valueStatements.length, contract: true },
          body: declareAll(
            [...match.declared, ...match.valueDeclared, result],
            placeBinders(steps, local, this.carried),
            source,
          ),
          source,
        };
      });
      return lambda;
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
    const left = placeBinders(operand, names, this.carried);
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
    if (this.current().kind === "identifier" || this.at("_")) {
      return this.tokens[this.position + 1]?.text === "=>";
    }
    if (!this.at("(")) return false;
    let depth = 0;
    for (let index = this.position; index < this.tokens.length; index++) {
      const text = this.tokens[index]?.text;
      if (text === "(") depth++;
      if (text === ")") depth--;
      if (depth === 0) {
        const next = (offset: number) => this.tokens[index + offset]?.text;
        // `(p) => e`, or with effects, `(p)<decides><reads> => e`, or a
        // range, `(p)<decides>: t => e`: an arrow ends the type, outside brackets.
        let after = 1;
        while (next(after) === "<" && next(after + 2) === ">") after += 3;
        if (next(after) !== ":") return next(after) === "=>";
        let nested = 0;
        for (let ahead = index + after + 1; ahead < this.tokens.length; ahead++) {
          const text = this.tokens[ahead]?.text;
          if (text === "(" || text === "[" || text === "{") nested++;
          else if (text === ")" || text === "]" || text === "}") nested--;
          if (nested < 0 || (nested === 0 && (text === ";" || text === "|"))) return false;
          if (nested === 0 && text === "=>") return true;
        }
        return false;
      }
    }
    return false;
  }

  /**
   * A function's effects after its parameter, each in its own brackets: at
   * most one count, `<succeeds>`, `<decides>`, `<fails>` or `<iterates>`, and
   * heap effects, `<reads>`, `<writes>`, `<allocates>`, or `<transacts>` (all
   * three) or `<computes>` (none), as Verse writes them. Like Essential
   * Verse's function(at)<fx>{bt}, they only state what verify checks. The
   * count a function without one gets is withDefaultCount's; one without a
   * heap effect may touch any state, as Verse's default allows.
   */
  private declaredEffect(): Effects | null {
    if (!this.at("<")) return null;
    let effect: Effects["effect"];
    const heap = new Set<HeapEffect>();
    let exclusive: "computes" | "transacts" | null = null;
    let written = false;
    while (this.at("<")) {
      this.take();
      const token = this.current();
      const name = token.text;
      const count = checkEffects.find((known) => known === name);
      const touched = heapEffects.find((known) => known === name);
      if (count !== undefined) {
        if (effect !== undefined)
          this.error(`A function has one count: <${effect}> or <${count}>.`);
        effect = count;
      } else if (touched !== undefined || name === "computes" || name === "transacts") {
        if (exclusive !== null || (written && touched === undefined)) {
          this.error(
            "<computes> and <transacts> stand alone: write them or <reads>, <writes>, <allocates>.",
          );
        }
        if (touched !== undefined && heap.has(touched))
          this.error(`<${touched}> is written twice.`);
        if (touched !== undefined) heap.add(touched);
        else if (name === "transacts") for (const all of heapEffects) heap.add(all);
        if (touched === undefined) exclusive = name === "computes" ? "computes" : "transacts";
        written = true;
      } else {
        this.error(
          "Expected an effect: succeeds, decides, fails, iterates, reads, writes, allocates, transacts or computes.",
        );
      }
      this.take();
      this.expect(">");
    }
    return {
      ...(effect === undefined ? {} : { effect }),
      ...(written ? { heap: heapEffects.filter((known) => heap.has(known)) } : {}),
    };
  }

  /**
   * A function's parameter, a term matched against the argument as in
   * Essential Verse's `λu. u ⇝ t`. Any expression is a term; it compiles to
   * a core pattern, which names the argument's parts, plus statements run
   * before the body. Common forms keep a direct lowering:
   *
   * - A name is an occurrence of a variable in scope, as in Verse: the part
   *   must equal it, `'1 = x`. Only `x: t` and `x := e` bind.
   * - `(t1, t2)` splits a tuple and matches each part; as for tuples, `(t,)`
   *   has one item and `(t)` is t.
   * - `x: t` is `x := :t`: the part, named x', is checked by t, and x is
   *   bound to the result, `x = t[x']`. `x: any` binds the part to x
   *   directly, since any returns its argument: the core pattern is x.
   * - `:t` checks the part with t and binds nothing; `:any` adds nothing.
   * - `x := e` binds the part to x and requires it to equal e: `x = e`.
   * - An integer requires the part to equal it.
   * - `p where c` matches p, then runs c, whose names scope over the body.
   *
   * Any other item, like `(1 | 2)` or `(x > 7; x: int)`, is matched as
   * Essential Verse matches a term (see match). Parts that the source leaves
   * unnamed get the names '1, '2, …, which no source name can clash with.
   * Outside parentheses, `n => …`, the parameter is a single name.
   */
  private parameter(match: ParameterMatch): MatchedParameter {
    if (this.at("(")) return this.parameterGroup(match);
    if (this.at("_")) return this.wildcard(match);
    return this.occurrence(match, this.identifier());
  }

  /** `(p1, p2, …)`: a tuple of items, or, with one item and no comma, that item. */
  private parameterGroup(match: ParameterMatch): MatchedParameter {
    const start = this.expect("(").range.start;
    const items: MatchedParameter[] = [];
    let trailingComma = false;
    while (!this.at(")")) {
      items.push(this.parameterItem(match));
      trailingComma = this.at(",");
      if (!trailingComma) break;
      this.take();
    }
    const end = this.expect(")").range.end;
    const source = { start, end };
    const [only] = items;
    if (only !== undefined && items.length === 1 && !trailingComma) {
      return { pattern: { ...only.pattern, source }, value: only.value };
    }
    return {
      pattern: { kind: "tuple", items: items.map((item) => item.pattern), source },
      value: { kind: "tuple", items: items.map((item) => item.value), source },
    };
  }

  /** Whether the parameter item just parsed ends here. */
  private atItemEnd(): boolean {
    return this.at(",") || this.at(")") || this.at("where");
  }

  /**
   * One item of a parameter list. A form with a direct lowering is tried
   * first; if the item goes on past it, as `(x: int; x > 0)` or `(1 | 2)`
   * do, the parser backs up and reads the item as a general term.
   */
  private parameterItem(match: ParameterMatch): MatchedParameter {
    const saved = this.saveParameterState(match);
    const direct = this.directItem(match);
    if (direct !== null && this.atItemEnd()) return this.withWhere(match, direct);
    this.restoreParameterState(match, saved);
    return this.termItem(match);
  }

  /** The parser state a parameter item changes, to back up over a form that does not fit. */
  private saveParameterState(match: ParameterMatch): ParameterState {
    return {
      position: this.position,
      temporaries: this.temporaries,
      wrapped: this.wrapped,
      binders: this.blocks.at(-1)?.length ?? 0,
      visible: match.visible.length,
      declared: match.declared.length,
      statements: match.statements.length,
      valueStatements: match.valueStatements.length,
      valueDeclared: match.valueDeclared.length,
      anonymous: match.anonymous,
    };
  }

  private restoreParameterState(match: ParameterMatch, saved: ParameterState): void {
    this.position = saved.position;
    this.temporaries = saved.temporaries;
    this.wrapped = saved.wrapped;
    this.blocks.at(-1)?.splice(saved.binders);
    match.visible.length = saved.visible;
    match.declared.length = saved.declared;
    match.statements.length = saved.statements;
    match.valueStatements.length = saved.valueStatements;
    match.valueDeclared.length = saved.valueDeclared;
    match.anonymous = saved.anonymous;
  }

  /**
   * `p where c`, Essential Verse's MWhere, `i ⇝ (p where c)` is
   * `w := (i ⇝ p); c; w`: c runs after p's match, and the item's value is
   * p's. c's names belong to the function, so they scope over its body.
   */
  private withWhere(match: ParameterMatch, item: MatchedParameter): MatchedParameter {
    if (!this.at("where")) return item;
    this.take();
    const condition = this.whereCondition();
    match.statements.push(condition);
    match.valueStatements.push(condition);
    return item;
  }

  /** An item with a direct lowering, or null when the item is a general term. */
  private directItem(match: ParameterMatch): MatchedParameter | null {
    const start = this.current().range.start;
    const both = (statement: LocatedExpression): void => {
      match.statements.push(statement);
      match.valueStatements.push(statement);
    };
    const variable = (name: string, source: SourceRange): Atom => ({
      kind: "variable",
      name,
      source,
    });
    const next = (offset: number) => this.tokens[this.position + offset]?.text;
    const endsItem = (text: string | undefined) => text === "," || text === ")" || text === "where";
    if (this.at("(")) return this.parameterGroup(match);
    if (this.at("_") && endsItem(next(1))) return this.wildcard(match);
    // `_: t` is `:t`, as Essential Verse desugars it (DSWILD2).
    if (this.at("_") && next(1) === ":") this.take();
    if (this.at(":")) {
      const input = `'${++match.anonymous}`;
      const source = this.current().range;
      this.take();
      // any[u] is u: `:any` matches every part and adds nothing to the body.
      if (this.at("any") && endsItem(next(1))) {
        const range = { start, end: this.take().range.end };
        return {
          pattern: { kind: "name", name: input, source: range },
          value: variable(input, range),
        };
      }
      const type = this.application();
      const range = { start, end: type.source.end };
      const check = (): LocatedExpression =>
        this.named((atom) => ({
          kind: "apply",
          callee: atom(type),
          argument: variable(input, source),
          source: range,
          typeCheck: true,
        }));
      match.statements.push(check());
      const result = `'${++match.anonymous}`;
      match.valueDeclared.push(result);
      match.valueStatements.push({
        kind: "equal",
        left: variable(result, range),
        right: check(),
        source: range,
      });
      return {
        pattern: { kind: "name", name: input, source: range },
        value: variable(result, range),
      };
    }
    const literal =
      this.current().kind === "integer"
        ? endsItem(next(1))
        : this.at("-") && this.tokens[this.position + 1]?.kind === "integer" && endsItem(next(2));
    if (literal) {
      const input = `'${++match.anonymous}`;
      const value = this.primary();
      both({
        kind: "equal",
        left: variable(input, value.source),
        right: value,
        source: value.source,
      });
      return {
        pattern: { kind: "name", name: input, source: value.source },
        value: variable(input, value.source),
      };
    }
    if (this.current().kind !== "identifier") return null;
    if (endsItem(next(1))) return this.occurrence(match, this.take());
    if (next(1) === ":") {
      const name = this.take();
      match.visible.push(name.text);
      // any[x'] is x', so `x: any` binds the part to x itself, as the core
      // pattern x: the same run as x = any[x'], without the call.
      if (next(1) === "any" && endsItem(next(2))) {
        this.take();
        const end = this.take().range.end;
        const range = { start: name.range.start, end };
        return {
          pattern: { kind: "name", name: name.text, source: range },
          value: variable(name.text, name.range),
        };
      }
      const input = typedName(name.text);
      const check = this.typed(name, input);
      match.declared.push(name.text);
      both(check);
      return {
        pattern: { kind: "name", name: input, source: check.source },
        value: variable(name.text, name.range),
      };
    }
    if (next(1) === ":=") {
      const name = this.take();
      match.visible.push(name.text);
      const definition = this.definition(name);
      // Matching the part against a function term or :t, rather than
      // requiring it to equal a value: x is the wrapped part or t's result.
      const term = definition.kind === "equal" ? definition.right : null;
      const input = this.freshMatchName(name.range);
      const matched = term === null ? null : this.domainMatch(input, term);
      if (matched !== null) {
        match.declared.push(name.text);
        both({
          ...definition,
          kind: "equal",
          left: variable(name.text, name.range),
          right: matched,
        });
        return {
          pattern: { kind: "name", name: input.name, source: definition.source },
          value: variable(name.text, name.range),
        };
      }
      both(definition);
      return {
        pattern: { kind: "name", name: name.text, source: definition.source },
        value: variable(name.text, name.range),
      };
    }
    return null;
  }

  /**
   * `_`, Essential Verse's wildcard (MWild): it matches any part and binds
   * nothing, like `:any`.
   */
  private wildcard(match: ParameterMatch): MatchedParameter {
    const range = this.expect("_").range;
    const input = `'${++match.anonymous}`;
    return {
      pattern: { kind: "name", name: input, source: range },
      value: { kind: "variable", name: input, source: range },
    };
  }

  /**
   * A name in a parameter, as in Essential Verse, where `function(x){…}`
   * matches the argument against the term x: an occurrence of the x in
   * scope, so the part must equal it, `'1 = x`. If no x is in scope where
   * the function is, the scope check (validateScope) rejects the program at
   * the name, with a hint to bind it.
   */
  private occurrence(match: ParameterMatch, name: Token): MatchedParameter {
    const input = `'${++match.anonymous}`;
    const part: Atom = { kind: "variable", name: input, source: name.range };
    const outer: LocatedExpression = {
      kind: "variable",
      name: name.text,
      source: name.range,
      occurrence: true,
    };
    const statement: LocatedExpression = {
      kind: "equal",
      left: part,
      right: outer,
      source: name.range,
    };
    match.statements.push(statement);
    match.valueStatements.push(statement);
    return { pattern: { kind: "name", name: input, source: name.range }, value: part };
  }

  /**
   * Any other item: a term, matched against the part as Essential Verse
   * matches it (see match). In a sequence, `(x > 7; x: int)`, the earlier
   * statements run as they are and the last is matched; a choice
   * `(1 | 2)` matches either alternative.
   */
  private termItem(match: ParameterMatch): MatchedParameter {
    const term = this.sequence();
    const input = `'${++match.anonymous}`;
    const part: Atom = { kind: "variable", name: input, source: term.source };
    const pattern: LocatedPattern = { kind: "name", name: input, source: term.source };
    const matched = this.domainMatch(part, term);
    if (matched === null) {
      const statement: LocatedExpression = {
        kind: "equal",
        left: part,
        right: term,
        source: term.source,
      };
      match.statements.push(statement);
      match.valueStatements.push(statement);
      return { pattern, value: part };
    }
    match.statements.push(matched);
    const result = `'${++match.anonymous}`;
    const value: Atom = { kind: "variable", name: result, source: term.source };
    match.valueDeclared.push(result);
    match.valueStatements.push({ kind: "equal", left: value, right: matched, source: term.source });
    return { pattern, value };
  }

  /**
   * `e1 where e2`, as the reference parser reads it: looser than a choice
   * and an annotation, and inside the value of `:=` (`Def := … ':=' Def`),
   * so `x := 1 | 2 where c` is `x := ((1 | 2) where c)` and `x: int where c`
   * is `(x: int) where c`. Its right side is a list of definitions separated
   * by commas, a sequence (Verse's `where Defs`). Outside a match it is Essential Verse's MWhere
   * against a fresh input, `w := e1; e2; w`: e1's value, once e2 holds.
   */
  private whereExpression(): LocatedExpression {
    const left = this.choice();
    if (!this.at("where")) return left;
    this.take();
    const right = this.whereCondition();
    const source = { start: left.source.start, end: right.source.end };
    const name = `$${++this.temporaries}`;
    const result: LocatedExpression = { kind: "variable", name, source: left.source };
    const node: LocatedExpression = {
      kind: "exists",
      name,
      body: {
        kind: "sequence",
        first: {
          kind: "equal",
          left: { kind: "variable", name, source: left.source },
          right: left,
          source: left.source,
        },
        second: { kind: "sequence", first: right, second: result, source },
        source,
      },
      source,
    };
    this.whereTerms.set(node, { left, right });
    return node;
  }

  /** The right side of `where`: definitions separated by commas, run in turn. */
  private whereCondition(): LocatedExpression {
    const conditions = [this.whereExpression()];
    this.rejectStrayAnnotation();
    while (this.at(",")) {
      this.take();
      conditions.push(this.whereExpression());
      this.rejectStrayAnnotation();
    }
    return conditions.reduceRight((second, first) => ({
      kind: "sequence",
      first,
      second,
      source: { start: first.source.start, end: second.source.end },
    }));
  }

  /**
   * Essential Verse's match `input ⇝ term` where it differs from an equation:
   * against a function term it wraps input in that term's contract (MFUN),
   * against `:t` it is `t[input]`, a tuple matches item by item (MTUP), a
   * definition `x := t` binds x to the match against t (MDEF), and a choice,
   * a sequence or a block's exists match through to their terms. Null when no
   * part of the term matches as a term, so that input must simply equal it.
   */
  private domainMatch(input: Atom, term: Expression): LocatedExpression | null {
    return this.matchesAsTerm(term) ? this.match(input, term) : null;
  }

  private matchOrEqual(input: Atom, term: Expression): LocatedExpression {
    return this.domainMatch(input, term) ?? equation(input, term);
  }

  private match(input: Atom, term: Expression): LocatedExpression {
    const source = term.source ?? input.source ?? { start: 0, end: 0 };
    const contract = this.contracts.get(term);
    if (contract !== undefined) return contract(input);
    const typeTerm = this.typeTerms.get(term);
    if (typeTerm !== undefined) return typeTerm(input);
    const items = this.tupleItems.get(term);
    if (items !== undefined) return this.tupleMatch(input, items, source);
    const definition = this.definitions.get(term);
    if (definition !== undefined) {
      return {
        kind: "equal",
        left: definition.name,
        right: this.matchOrEqual(input, definition.value),
        source,
      };
    }
    const where = this.whereTerms.get(term);
    if (where !== undefined) {
      // MWhere: w := (input ⇝ e1); e2; w.
      const result = this.freshMatchName(source);
      return declareAll(
        [result.name],
        {
          kind: "sequence",
          first: {
            kind: "equal",
            left: result,
            right: this.matchOrEqual(input, where.left),
            source,
          },
          second: { kind: "sequence", first: where.right, second: result, source },
          source,
        },
        source,
      );
    }
    const unification = this.equations.get(term);
    if (unification !== undefined) {
      // Both sides match the input, and their values must agree.
      const left = this.freshMatchName(source);
      const right = this.freshMatchName(source);
      return declareAll(
        [left.name, right.name],
        {
          kind: "sequence",
          first: { kind: "equal", left, right: this.matchOrEqual(input, unification.left), source },
          second: {
            kind: "sequence",
            first: {
              kind: "equal",
              left: right,
              right: this.matchOrEqual(input, unification.right),
              source,
            },
            second: { kind: "equal", left, right, source },
            source,
          },
          source,
        },
        source,
      );
    }
    switch (term.kind) {
      case "sequence":
        // Earlier statements run as they are; the last is the term.
        return { ...term, second: this.matchOrEqual(input, term.second), source };
      case "var":
        // The var's value is computed as usual; its body is the term.
        return { ...term, body: this.matchOrEqual(input, term.body), source };
      case "exists": {
        const body = this.matchOrEqual(input, term.body);
        // The match may replace the only use, like x' in a branch `x: int`.
        if (!freeVariables(body).has(term.name)) return located(body, source);
        return { ...term, body, source };
      }
      case "choice":
        return {
          kind: "choice",
          left: this.matchOrEqual(input, term.left),
          right: this.matchOrEqual(input, term.right),
          source,
        };
      default:
        return equation(input, term);
    }
  }

  /**
   * MTUP: input is a tuple whose items match the term's items. Each item is
   * computed and matched in turn, left to right, so the order of its choices
   * and effects is the source order.
   */
  private tupleMatch(
    input: Atom,
    items: readonly Expression[],
    source: SourceRange,
  ): LocatedExpression {
    const parts = items.map((item) => ({
      item,
      part: this.freshMatchName(source),
      result: this.freshMatchName(source),
    }));
    const steps: LocatedExpression[] = [
      {
        kind: "equal",
        left: input,
        right: { kind: "tuple", items: parts.map(({ part }) => part), source },
        source,
      },
      ...parts.map(({ part, result, item }): LocatedExpression => ({
        kind: "equal",
        left: result,
        right: this.matchOrEqual(part, item),
        source,
      })),
    ];
    const body = steps.reduceRight<LocatedExpression>(
      (second, first) => ({ kind: "sequence", first, second, source }),
      { kind: "tuple", items: parts.map(({ result }) => result), source },
    );
    return declareAll(
      parts.flatMap(({ part, result }) => [part.name, result.name]),
      body,
      source,
    );
  }

  /** A fresh name for a matched part or result, 'u1, 'u2, …, which source cannot write. */
  private freshMatchName(source: SourceRange): MatchName {
    return { kind: "variable", name: `'u${++this.wrapped}`, source };
  }

  /** Whether matching against the term differs from an equation (see domainMatch). */
  private matchesAsTerm(term: Expression): boolean {
    if (this.contracts.has(term) || this.typeTerms.has(term)) return true;
    // MTUP and MUNIF are structural: a tuple matches item by item, rejecting
    // a wrong item before computing later ones, and an equation matches both
    // sides, whatever the parts are.
    if (this.tupleItems.has(term) || this.equations.has(term) || this.whereTerms.has(term)) {
      return true;
    }
    const definition = this.definitions.get(term);
    if (definition !== undefined) return this.matchesAsTerm(definition.value);
    switch (term.kind) {
      case "var":
        return this.matchesAsTerm(term.body);
      case "exists":
        return this.matchesAsTerm(term.body);
      case "sequence":
        return this.matchesAsTerm(term.second);
      case "choice":
        return this.matchesAsTerm(term.left) || this.matchesAsTerm(term.right);
      default:
        return false;
    }
  }

  /**
   * A contract's `q ⇝ bt` for the wrapped function's result q: `:t` is
   * checked, `t[q]` (Essential Verse asserts it, and outside its verifier the
   * assertion is that call), and any other term must equal q.
   */
  private rangeMatch(result: Atom, term: LocatedExpression): LocatedExpression {
    const matched = this.domainMatch(result, term);
    if (matched !== null) return matched;
    return {
      kind: "sequence",
      first: { kind: "equal", left: result, right: term, source: term.source },
      second: result,
      source: term.source,
    };
  }

  /**
   * `type{t}`, Essential Verse's `function(x := t){x}`: a type whose check
   * matches its argument against the term t. A function term wraps the
   * argument in a contract, `:t` applies t, and any other term must equal it.
   */
  private typeOf(): LocatedExpression {
    const start = this.expect("type").range.start;
    this.expect("{");
    const input = `'u${++this.wrapped}`;
    const term = this.inBlock(() => this.sequence());
    const end = this.expect("}").range.end;
    const source = { start, end };
    const argument: Atom = { kind: "variable", name: input, source };
    const match = (part: Atom): LocatedExpression =>
      this.domainMatch(part, term) ?? {
        kind: "sequence",
        first: { kind: "equal", left: part, right: term, source: term.source },
        second: part,
        source,
      };
    const lambda: LocatedExpression = {
      kind: "lambda",
      parameter: { kind: "name", name: input, source },
      body: match(argument),
      source,
    };
    // As the function term (x := t) => x, matching a value f against
    // type{t} wraps it too: λu. p := (u ⇝ t); q := f[p]; q = p.
    this.contracts.set(lambda, (wrapped) => {
      const part = this.freshMatchName(source);
      const value = this.freshMatchName(source);
      const result = this.freshMatchName(source);
      const names = [value.name, result.name];
      const steps: LocatedExpression[] = [
        { kind: "equal", left: value, right: match(part), source },
        {
          kind: "equal",
          left: result,
          right: { kind: "apply", callee: { ...wrapped, source }, argument: value, source },
          source,
        },
        { kind: "equal", left: result, right: value, source },
      ];
      const body = steps.reduceRight<LocatedExpression>(
        (second, first) => ({ kind: "sequence", first, second, source }),
        result,
      );
      return {
        kind: "lambda",
        parameter: { kind: "name", name: part.name, source },
        body: declareAll(names, body, source),
        source,
      };
    });
    return lambda;
  }

  /**
   * `_` as a term: matched against a value it is that value (MWild), so
   * `x := _` binds x to the part; evaluated, it is a new unknown, as `:any`.
   */
  private wildcardTerm(): LocatedExpression {
    const source = this.expect("_").range;
    const unknown = `$${++this.temporaries}`;
    const node: LocatedExpression = {
      kind: "exists",
      name: unknown,
      body: { kind: "variable", name: unknown, source },
      source,
    };
    this.typeTerms.set(node, (input) => ({ ...input, source: input.source ?? source }));
    return node;
  }

  /** `:t` as an expression, `∃u. u ⇝ :t`: t applied to a new unknown, t's result. */
  private typeTerm(): LocatedExpression {
    const start = this.expect(":").range.start;
    const type = this.application();
    const source = { start, end: type.source.end };
    const check = (input: Atom): LocatedExpression =>
      this.named((atom) => ({
        kind: "apply",
        callee: atom(type),
        argument: input,
        source,
        typeCheck: true,
      }));
    const unknown = `$${++this.temporaries}`;
    const node: LocatedExpression = {
      kind: "exists",
      name: unknown,
      body: check({ kind: "variable", name: unknown, source }),
      source,
    };
    this.typeTerms.set(node, check);
    return node;
  }

  private equation(): LocatedExpression {
    const left = this.comparison();
    if (!this.at("=")) return left;
    this.take();
    const right = this.comparison();
    const equation = this.named((atom) => ({
      kind: "equal",
      left: atom(left),
      right,
      source: { start: left.source.start, end: right.source.end },
    }));
    this.equations.set(equation, { left, right });
    return equation;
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

  /**
   * `check<fx>{ e }`, with fx one of succeeds, decides, fails and iterates.
   * `check<iterates>{ e }` is its block, as the reference rewriter's
   * `mkCheck Iterates blk = mkCrl blk`: any count is allowed, so nothing is
   * collected, and e runs as e does, its choices and bindings included.
   */
  private check(): LocatedExpression {
    const start = this.expect("check").range.start;
    this.expect("<");
    const token = this.current();
    const effect = checkEffects.find((name) => name === token.text);
    if (effect === undefined) {
      this.error("Expected an effect: succeeds, decides, fails or iterates.");
    }
    this.take();
    this.expect(">");
    this.expect("{");
    const body = this.inBlock(() => this.sequence());
    const end = this.expect("}").range.end;
    if (effect === "iterates") return this.regrouped(body, { start, end });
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
    if (this.at("_")) return this.wildcardTerm();
    if (this.at("exists")) return this.exists();
    if (this.at("check")) return this.check();
    if (this.at("type")) return this.typeOf();
    if (this.at(":")) return this.typeTerm();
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
    const tuple = this.named((atom) => ({ kind: "tuple", items: parts.map(atom), source }));
    this.tupleItems.set(tuple, parts);
    return tuple;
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
        // A var's read: the occurrence flag only matters for unbound names.
        return vars.has(node.name)
          ? {
              kind: "current",
              name: node.name,
              ...(node.source === undefined ? {} : { source: node.source }),
            }
          : node;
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
