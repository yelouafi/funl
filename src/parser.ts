import {
  builtinNames,
  checkEffects,
  defaultEffect,
  heapEffects,
  isEffectName,
  freeVariables,
  patternNames,
  splitCondition,
  typedName,
  unreachable,
} from "./ast.ts";
import type { Atom, CheckEffect, Effects, Expression, HeapEffect, Pattern } from "./ast.ts";
import { literalCodePoints, tokenize } from "./lexer.ts";
import type { Token } from "./lexer.ts";
import { ParseError } from "./source.ts";
import type { SourceRange } from "./source.ts";

type LocatedExpression = Expression & { readonly source: SourceRange };
type LocatedPattern = Pattern & { readonly source: SourceRange };

/** A bracketed group being parsed: where it opens and the token that closes it. */
interface Group {
  readonly start: number;
  readonly close: ")" | "]";
}

/** What matching a parameter adds to its function's body, gathered left to right. */
interface ParameterMatch {
  /** The names the source binds, to reject repeats. */
  readonly visible: string[];
  /** Names bound by the body's matches rather than by the pattern, like x in `x: t`. */
  readonly declared: string[];
  /**
   * The matches, which also name the match's value: `:t` names its result,
   * `'2 = t['1]`, as MFun's `p := (u ⇝ at)` binds the value even when the
   * body does not use it. The result names are declared in valueDeclared.
   */
  readonly statements: LocatedExpression[];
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

/** A function's declared range as written: its type and the span it is written over. */
interface WrittenRange {
  readonly type: LocatedExpression;
  readonly source: SourceRange;
}

/** A function's body as read: the term, and its declared range, if any. */
interface FunctionBody {
  readonly rest: LocatedExpression;
  readonly range: WrittenRange | null;
}

type MatchName = Extract<Atom, { readonly kind: "variable" }> & { readonly source: SourceRange };

/**
 * Where a term is matched, the authors' DRContext. In a domain (a parameter,
 * a type's term) `:t` applies t, `t[u]` (MColon2). In a range (a function's
 * body, a function type's result) it is the assertion `u |><fx> t`
 * (Mcolon1), fx being that function's effect. top is the authors' blob
 * MTop, where a function term is its lambda: the range of a plain function,
 * and the program's own terms (matchTop). Elsewhere, a parameter, a type's
 * term or a function type's range, it wraps the value (MNested).
 */
type MatchSide =
  | { readonly kind: "domain"; readonly top: boolean }
  | { readonly kind: "range"; readonly effect: CheckEffect; readonly top: boolean };

const inDomain: MatchSide = { kind: "domain", top: false };
/** The program's own terms, as the reference's matchTop matches them: MTop, in the domain. */
const atTop: MatchSide = { kind: "domain", top: true };

/** How a `:t` or `x: t` term matches u: `t[u]` in a domain, the assertion in a range. */
type TypeTerm = (input: Atom, side: MatchSide) => LocatedExpression;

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

/**
 * The type of the ascription a function's matched body is, through the
 * names it declares around it (`exists z { … }`, `$t = t; …` for a type
 * that is not a name), or null when the body is anything else. A type that
 * mentions a name of the body other than its own temporary has no range of
 * its own, outside the body.
 */
function ascribedRange(body: LocatedExpression): LocatedExpression | null {
  const declared = new Set<string>();
  const defined = new Map<string, LocatedExpression>();
  let rest: LocatedExpression = body;
  for (;;) {
    if (rest.kind === "exists") {
      declared.add(rest.name);
      rest = located(rest.body, rest.source);
    } else if (
      rest.kind === "sequence" &&
      rest.second.kind === "ascription" &&
      rest.first.kind === "equal" &&
      rest.first.left.kind === "variable" &&
      declared.has(rest.first.left.name) &&
      // Only the type's own temporary: a statement of the body before the
      // ascription runs, so the body is not the ascription alone.
      rest.first.left.name.startsWith("$") &&
      rest.second.type.kind === "variable" &&
      rest.second.type.name === rest.first.left.name
    ) {
      defined.set(rest.first.left.name, located(rest.first.right, rest.source));
      rest = located(rest.second, rest.source);
    } else break;
  }
  if (rest.kind !== "ascription") return null;
  const { type } = rest;
  if (type.kind === "variable" && defined.has(type.name)) return defined.get(type.name) ?? null;
  if ([...freeVariables(type)].some((name) => declared.has(name))) return null;
  return located(type, rest.source);
}

/** An operand named before the node that uses it: `name = value`. */
interface Temporary {
  readonly name: string;
  readonly value: LocatedExpression;
  /** A step of an operator's operands, which the operator waits for (see Equal.operand). */
  readonly operand?: true;
}

/** Whether the core accepts the expression where an operand must be simple. */
function isAtom(expression: LocatedExpression): expression is LocatedExpression & Atom {
  switch (expression.kind) {
    case "integer":
    case "char":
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

/** `()` as written: a tuple with no items, which matches by MTup. */
function isEmptyTuple(term: Expression): boolean {
  return term.kind === "tuple" && term.items.length === 0;
}

/** `part = value; part`: a match against a term that is only a value. */
function equation(part: Atom, value: Expression): LocatedExpression {
  const source = value.source ?? part.source ?? { start: 0, end: 0 };
  // The part's occurrences stand where the term is, inside the match's range.
  const at = part.kind === "variable" && value.source !== undefined ? { ...part, source } : part;
  return {
    kind: "sequence",
    first: { kind: "equal", left: at, right: value, source },
    second: at,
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

/** funl keywords the reference's parser reads as names (see mayStartSpecifier). */
const specifierNames: ReadonlySet<string> = new Set([...builtinNames, "for", "check", "_"]);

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
  /** The `:t`, `x: t` and `_` terms, by the builder of their match against a given u. */
  private readonly typeTerms = new WeakMap<Expression, TypeTerm>();
  /**
   * The type each `:t` and `x: t` term was written with (x is null for
   * `:t`), for `(:t) = e`, which Essential Verse reads as an ascription.
   */
  private readonly writtenTypes = new WeakMap<
    Expression,
    { readonly name: Atom | null; readonly type: LocatedExpression }
  >();
  /** Ascriptions `e |> t`, whose match ignores its input (TOfTypeVD). */
  private readonly ascriptions = new WeakSet<Expression>();
  /**
   * Each ascription as matched in a range, for the function's effect: the
   * ascription node, whose body is TOfTypeVR's, without the final assertion.
   */
  private readonly rangeAscriptions = new WeakMap<
    Expression,
    (effect: CheckEffect) => LocatedExpression
  >();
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
  /**
   * Where a function's unnamed parameter parts start numbering: after every
   * part the enclosing function has numbered when the parameter item the
   * function is read in starts (see termItem), else at '1. Other items hand a
   * contract a fresh 'u name, or apply a type, so they need no floor.
   */
  private anonymousFloor = 0;
  /** The highest unnamed part numbered by the functions read in the current term item (see termItem). */
  private anonymousHighest = 0;
  /**
   * The token where the statement being read starts, or -1 where no
   * statement starts (an `if` or `for` condition, a bracketed group without
   * `;`): only a statement may be the approved `x = :t` (see equation).
   */
  private statementStart = -1;
  /** The token index of the `=>` of the parameter being read, or -1 (see functionArrow). */
  private parameterArrow = -1;
  /** The token where the value of the `:=` being read starts, or -1 (see declaration). */
  private definitionValue = -1;
  /** Each `e1 where e2` as written, for when it is matched (MWhere). */
  private readonly whereTerms = new WeakMap<
    Expression,
    { readonly left: Expression; readonly right: Expression }
  >();

  /**
   * Terms that match as an equation whatever their form: `check<iterates>{t}`,
   * which the parser reads as its block. Essential Verse's MCheck is
   * `x = check<fx>{t}`, with t computed, and for iterates the check is the
   * block itself (`mkCheck Iterates blk = mkCrl blk`): x equals t's value,
   * rather than being matched against t.
   */
  private readonly expressionTerms = new WeakSet<Expression>();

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
    const built = build((operand) => {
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
    if (temporaries.length === 0) return built;
    // In Verse an operator is a primitive applied to the tuple of its
    // operands, and the operands' statements stay inside that argument
    // (`intSub$[u = f[y]; <8, u>]`): the primitive reduces only once they
    // are all gone. So an operator waits for the work of the steps that
    // name its operands, nested operators' steps included; a call or a
    // tuple does not (the authors' beta floats its argument's statements).
    const primitive = built.kind === "arithmetic" || built.kind === "compare";
    const own = primitive
      ? temporaries.map((temporary): Temporary => ({ ...temporary, operand: true }))
      : temporaries;
    const waits = own.map(({ name }) => name);
    const node: LocatedExpression =
      built.kind === "arithmetic" || built.kind === "compare" ? { ...built, waits } : built;
    const steps = own.reduceRight<LocatedExpression>(
      (rest, { name, value, operand }) => ({
        kind: "sequence",
        first: {
          kind: "equal",
          left: { kind: "variable", name, source: value.source },
          right: value,
          ...(operand === true ? { operand } : {}),
          source: value.source,
        },
        second: rest,
        source: node.source,
      }),
      node,
    );
    const named = declareAll(
      own.map(({ name }) => name),
      steps,
      node.source,
    );
    this.namedParts.set(named, { steps: own, node });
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
    if (this.expressionTerms.has(from)) this.expressionTerms.add(to);
    const written = this.writtenTypes.get(from);
    if (written !== undefined) this.writtenTypes.set(to, written);
    if (this.ascriptions.has(from)) this.ascriptions.add(to);
    const range = this.rangeAscriptions.get(from);
    if (range !== undefined) this.rangeAscriptions.set(to, range);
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
  private sequence(group?: Group, statements = true): LocatedExpression {
    if (this.at("var")) return this.varDeclaration();
    const enclosing = this.statementStart;
    this.statementStart = statements ? this.position : -1;
    let first: LocatedExpression;
    try {
      first = this.commaList(group);
    } finally {
      this.statementStart = enclosing;
    }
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
   * A statement: one expression, or several separated by commas, a tuple.
   * As in the reference parser (`List := Commas {Separator Commas}`), a
   * comma binds tighter than a semicolon: `(a; b, c)` is `a; (b, c)`. A
   * trailing comma before the closing bracket is allowed, so `(x,)` is a
   * singleton. When the tuple is all a group holds, as in `f(a, b)`, it
   * spans the brackets.
   */
  private commaList(group?: Group): LocatedExpression {
    const first = this.whereExpression();
    this.rejectStrayAnnotation();
    if (!this.at(",")) return first;
    const parts = [first];
    while (this.at(",")) {
      this.take();
      if (this.atSequenceEnd() || this.at("]")) break;
      parts.push(this.whereExpression());
      this.rejectStrayAnnotation();
    }
    const last = parts.at(-1) ?? first;
    const source =
      group !== undefined && this.at(group.close)
        ? { start: group.start, end: this.current().range.end }
        : { start: first.source.start, end: last.source.end };
    const tuple = this.named((atom) => ({ kind: "tuple", items: parts.map(atom), source }));
    this.tupleItems.set(tuple, parts);
    return tuple;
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
    // As the reference's `Var … ':=' Def`: the value extends through a where,
    // and a function there needs brackets.
    const value = this.whereExpression(false);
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

  /** `set x = value`: as the reference's `set … '=' Def`, the value is a declaration's. */
  private assignment(): LocatedExpression {
    const start = this.expect("set").range.start;
    const name = this.identifier();
    this.expect("=");
    const value = this.whereExpression(false);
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
  private definition(name: Token, functions = true): LocatedExpression {
    this.expect(":=");
    // As the reference's `Def := … ':=' (BraceInd | Def)`, the value includes
    // a where: `x := 1 | 2 where c` is `x := ((1 | 2) where c)`. Where a
    // function may not start the declaration, it may not start its value.
    const enclosingValue = this.definitionValue;
    this.definitionValue = this.position;
    let value: LocatedExpression;
    try {
      value = this.whereExpression(functions);
    } finally {
      this.definitionValue = enclosingValue;
    }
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
   * Whether Verse's definition form starts at this name: a head `f(p)`,
   * possibly curried, `f(p)(q)`, each group with its effects, `f(p)<fx>`,
   * then `:=` or `:` (see functionDefinition). Otherwise `f(p)` is a call.
   */
  private functionDefinitionAhead(): boolean {
    let index = this.position + 1;
    while (this.tokens[index]?.text === "(") {
      const close = this.closingBracket(index);
      if (close === null) return false;
      index = close + 1;
      while (
        this.tokens[index]?.text === "<" &&
        this.tokens[index + 1]?.kind === "identifier" &&
        this.tokens[index + 2]?.text === ">"
      ) {
        index += 3;
      }
    }
    const text = this.tokens[index]?.text;
    return text === ":=" || text === ":";
  }

  /** The index of the bracket closing the one at index, or null if it is never closed. */
  private closingBracket(index: number): number | null {
    let depth = 0;
    for (let at = index; at < this.tokens.length; at++) {
      const text = this.tokens[at]?.text;
      if (text === "(" || text === "[" || text === "{") depth++;
      else if (text === ")" || text === "]" || text === "}") {
        depth--;
        if (depth === 0) return at;
      }
    }
    return null;
  }

  /**
   * `f[x] := e`, which the reference's desugarer rejects (`Bad LHS to :=`):
   * a definition names its parameter in parentheses.
   */
  private rejectBracketDefinition(): void {
    const close = this.closingBracket(this.position + 1);
    if (close !== null && this.tokens[close + 1]?.text === ":=") {
      this.error("A function is defined with parentheses: f(x: int) := e.");
    }
  }

  /**
   * Verse's definition form, after the name f: `f(p) := e` is
   * `f := (p => e)`, and `f(p)<fx>: t := e` is `f := ((p)<fx> => (e |> t))`,
   * the function with the declared range t (DSFUN, DSTY; the reference's
   * rewriteDef makes `lam p fx (e |> t)`). See definedFunction.
   */
  private functionDefinition(name: Token): LocatedExpression {
    const lambda = this.definedFunction();
    const left: Atom = { kind: "variable", name: name.text, source: name.range };
    const definition: LocatedExpression = {
      kind: "equal",
      left,
      right: lambda,
      source: { start: name.range.start, end: lambda.source.end },
    };
    this.definitions.set(definition, { name: left, value: lambda });
    return definition;
  }

  /**
   * The function a definition's head defines, from its parameter group on,
   * as the reference's rewriteDef reads `f(p)<fx>…`:
   *
   * - Each group is a function, with the effects written after it: a
   *   curried head `f(p)<fx>(q) := e` is `f := ((p)<fx> => (q) => e)`.
   * - A `: t` after the last group is the innermost function's declared
   *   range, its body `e |> t`. Further colons nest from the right, as for
   *   `x: t : u`: `f(p): t : u := e` has the range t and the body
   *   `(e |> u) |> t`.
   * - `=` defines as `:=` does after a range (`f(p): t = e`); without one,
   *   `f(p) = e` is an equation with a call.
   * - With no value, the last type is the value `:t`: `f(p): t` is
   *   `f := (p => :t)`, with no range, and `f(p): t : u` is
   *   `f := (p => (:u |> t))`.
   */
  private definedFunction(): LocatedExpression {
    const match = this.parameterMatch();
    this.blocks.push([]);
    // The group is the whole parameter: a `=>` inside it is its own function's.
    const enclosingArrow = this.parameterArrow;
    this.parameterArrow = -1;
    let read: MatchedParameter;
    try {
      read = this.parameterGroup(match);
    } finally {
      this.parameterArrow = enclosingArrow;
    }
    const effect = withDefaultCount(this.declaredEffect());
    if (this.at("(")) {
      return this.functionTerm(read, match, effect, () => ({
        rest: this.definedFunction(),
        range: null,
      }));
    }
    // Each `: t`, its type and its span from the colon.
    const types: WrittenRange[] = [];
    while (this.at(":")) {
      const start = this.expect(":").range.start;
      const type = this.typeOperand();
      types.push({ type, source: { start, end: type.source.end } });
    }
    const hasValue = this.at(":=") || (types.length > 0 && this.at("="));
    // functionDefinitionAhead saw a `:=` or a `:` after the head.
    if (hasValue) this.take();
    // With no value, the last type is the value :t.
    const lastType = hasValue ? undefined : types.pop();
    const last =
      lastType === undefined ? null : this.typeTermOf(lastType.type, lastType.source.start);
    const [range = null, ...further] = types;
    return this.functionTerm(read, match, effect, () => ({
      rest: this.inBlock(() => {
        // As the value of `x := e`, which a function may not start (see declaration).
        let value = last ?? this.whereExpression(false);
        for (const { type, source } of [...further].reverse()) {
          value = this.ascribed({ name: null, type }, value, {
            start: source.start,
            end: value.source.end,
          });
        }
        return value;
      }),
      range,
    }));
  }

  /**
   * `x: t`, after the name, where `input` names the value being matched.
   * As in Essential Verse, `x: t` is `x := :t`, and matching input against
   * `:t` applies t to it, so x is the type's result: `x = t[input]`. For int
   * and tuple, which return their argument, x and input end up equal.
   */
  private typed(name: Token, input: string): LocatedExpression {
    this.expect(":");
    const type = this.typeOperand();
    const source = { start: name.range.start, end: type.source.end };
    const check = this.typeMatch(type, source);
    const left: Atom = { kind: "variable", name: name.text, source: name.range };
    const annotation: LocatedExpression = {
      kind: "equal",
      left,
      right: check({ kind: "variable", name: input, source: name.range }, inDomain),
      source,
    };
    // As a term, x: t is x := :t, whatever value it is matched against.
    const typeTerm: LocatedExpression = { kind: "tuple", items: [], source };
    this.typeTerms.set(typeTerm, check);
    this.definitions.set(annotation, { name: left, value: typeTerm });
    this.writtenTypes.set(annotation, { name: left, type });
    return annotation;
  }

  /**
   * How u matches `:t`: in a domain t is applied, `t[u]` (MColon2); in a
   * range it is the assertion `u |><fx> t` (Mcolon1), which runs as that
   * call outside a verification.
   */
  private typeMatch(type: LocatedExpression, source: SourceRange): TypeTerm {
    return (input, side) =>
      this.named((atom) =>
        side.kind === "domain"
          ? { kind: "apply", callee: atom(type), argument: input, source, typeCheck: true }
          : {
              kind: "ofType",
              value: input,
              type: atom(type),
              effect: side.effect,
              position: "range",
              source,
            },
      );
  }

  /**
   * The reference's `Def` level, looser than an equation: a function, a
   * declaration `x := e` or `x: t`, `:t = e`, or an equation. As in Verse,
   * a choice binds tighter than all of them, so `x = 1 | 7` is
   * `x = (1 | 7)` and `x := 1 | 2` binds a choice to x.
   *
   * A function starts where the declaration before a `=>` can be its
   * parameter (see functionArrow): a statement, a tuple item, a parameter
   * item, a function's body, and the value of `x := …`. The last is an
   * approved departure: the reference's `=>` is looser than `:=`, so it
   * reads `f := p => e` as `(f := p) => e`; funl reads `f := (p => e)`,
   * but not for a parameter with a where outside brackets. In the value of
   * `set` or `var` the reference would make the whole declaration the
   * parameter, so funl asks for brackets (`functions` false).
   */
  private declaration(functions = true): LocatedExpression {
    const arrow = this.functionArrow();
    if (arrow !== null) {
      if (!functions) this.error("Put the function in parentheses here: (p => e).");
      // The approved `f := p => e` reading does not reach a parameter with a
      // where outside brackets, as `x := 1 where f := (y: int) => y`: the
      // reference makes the whole declaration the parameter.
      if (arrow.where && this.position === this.definitionValue) {
        this.error("Put the function in parentheses here: (p => e).");
      }
      const match = this.parameterMatch();
      // The function is a block: declarations inside its parameter, as in
      // `(x := { y := 1; y }) => …`, are created for each call.
      this.blocks.push([]);
      const enclosingArrow = this.parameterArrow;
      this.parameterArrow = arrow.index;
      let read: MatchedParameter;
      try {
        read = this.parameter(match);
      } finally {
        this.parameterArrow = enclosingArrow;
      }
      const effect = withDefaultCount(this.declaredEffect());
      // Verse's `=>` declares no range: `(p): t => e` is the infix colon on
      // the parameter (see parameter), and the reference reads no `: t`
      // after a function's effects (its tester stops with NotImplemented).
      // A range is declared where a function is defined, f(p)<fx>: t := e.
      if (this.at(":")) {
        this.error(
          "A => function has no range: declare one where it is defined, f(p)<fx>: t := e.",
        );
      }
      this.expect("=>");
      return this.functionTerm(read, match, effect, () => ({
        rest: this.inBlock(() => this.whereExpression()),
        range: null,
      }));
    }
    return this.operand(functions);
  }

  /** A function's parameter state, before its parameter is read. */
  private parameterMatch(): ParameterMatch {
    return {
      visible: [],
      declared: [],
      statements: [],
      valueDeclared: [],
      anonymous: this.anonymousFloor,
    };
  }

  /**
   * A function, once its parameter is read into match, in the function's
   * own block (which the caller pushed), and its effects: readBody reads the
   * body and its declared range, which a definition `f(p)<fx>: t := e` has
   * (see functionDefinition), and a `(p) => (:t = e)` (see declaration).
   */
  private functionTerm(
    read: MatchedParameter,
    match: ParameterMatch,
    effect: Effects,
    readBody: () => FunctionBody,
  ): LocatedExpression {
    const { pattern: parameter, value } = read;
    const repeated = match.visible.find((name, index, names) => names.indexOf(name) !== index);
    if (repeated !== undefined) {
      this.error(`Parameter ${repeated} appears twice in the pattern.`, parameter.source);
    }
    // The matches run first, left to right, then the body: `(x: int) => e`
    // is `x' => exists x { x = int[x']; e }`.
    const { rest, range } = readBody();
    // MFun matches the body against the result, `q ⇝ bt`, in the range,
    // where `:t` is an assertion: every body, as the reference's matchFun
    // does, so a term whose rule is an equation is `q = e; q`. A declared
    // range makes the body `e |> t` (see rangeBody), whose e is matched in
    // the domain.
    const side: MatchSide = {
      kind: "range",
      effect: effect.effect ?? defaultEffect,
      top: true,
    };
    const output = this.freshMatchName(rest.source);
    const body_ =
      range === null
        ? this.rangeMatch(output, rest, side)
        : this.rangeBody(output, rest, range, side.effect);
    // The function's range: the type of the ascription its body is, the
    // core of `f(p): t := e` and of `(p) => (:t = e)` alike (Verse's
    // `lam p (e |> t)`), whatever names the body declares around it.
    const rangeType = range?.type ?? ascribedRange(body_);
    // t on its own, for verify to run on an unknown result, made in this block too.
    const rangeSource = rangeType?.source ?? rest.source;
    const input = rangeType === null ? null : this.freshMatchName(rangeSource);
    const rangeCheck =
      rangeType === null || input === null
        ? null
        : this.named((atom) => ({
            kind: "apply",
            callee: atom(rangeType),
            argument: input,
            source: rangeSource,
            typeCheck: true,
          }));
    // MFun's plain λu. p := (u ⇝ at); q ⇝ bt: p, the parameter's value,
    // is bound even though nothing uses it. When the value is already a
    // name of its own, as `'2 = int['1]` for `(:int)`, that equation is p's.
    const named = value.kind === "variable" && match.valueDeclared.includes(value.name);
    // Otherwise p is named like the parameter's unnamed parts, after them.
    const parameterValue: MatchName | null = named
      ? null
      : {
          kind: "variable",
          name: `'${++match.anonymous}`,
          source: value.source ?? parameter.source,
        };
    const domain: LocatedExpression[] =
      parameterValue === null
        ? match.statements
        : [
            ...match.statements,
            { kind: "equal", left: parameterValue, right: value, source: parameterValue.source },
          ];
    const matched = domain.reduceRight<LocatedExpression>(
      (second, first) => ({
        kind: "sequence",
        first,
        second,
        // A tuple parameter's p spans the parameter, around the items' matches.
        source: {
          start: Math.min(first.source.start, second.source.start),
          end: Math.max(first.source.end, second.source.end),
        },
      }),
      body_,
    );
    this.anonymousHighest = Math.max(this.anonymousHighest, match.anonymous);
    const local = this.blocks.pop();
    if (local === undefined) throw new Error("Blocks are opened and closed in pairs.");
    const clash = local.find((binder) => match.visible.includes(binder.name));
    if (clash !== undefined) {
      this.error(`${clash.name} is already declared in this block.`, clash.range);
    }
    const body = declareAll(
      [
        ...match.declared,
        ...match.valueDeclared,
        ...(parameterValue === null ? [] : [parameterValue.name]),
        output.name,
      ],
      placeBinders(matched, local, this.carried),
      matched.source,
    );
    const source = { start: parameter.source.start, end: body.source.end };
    const lambda: LocatedExpression = {
      kind: "lambda",
      parameter,
      body,
      source,
      declared: { ...effect, domain: domain.length },
      ...(rangeCheck === null || input === null
        ? {}
        : { range: { input: input.name, check: rangeCheck, domain: domain.length } }),
    };
    this.contracts.set(lambda, (wrapped) => {
      // MFUN's λu. p := (u ⇝ at); q := f[p]; q ⇝ bt: p is bound to the
      // parameter's value as in the plain function (the same name), and
      // the wrapped function is called with p.
      // The wrapper declares this function's own names around its call of
      // the wrapped part, which must not be one of them (see termItem).
      if (
        wrapped.kind === "variable" &&
        [
          ...patternNames(parameter),
          ...match.declared,
          ...match.valueDeclared,
          parameterValue?.name,
        ].includes(wrapped.name)
      ) {
        throw new Error(`A contract's wrapper would capture ${wrapped.name}.`);
      }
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
          argument: parameterValue ?? value,
          source,
          assumed: effect,
        },
        source,
      };
      // MFUN's bt: with a declared range, the reference's body `e |> t`,
      // an ascription, whose match in the range ignores q (TOfTypeVR), as
      // for `(p) => (:t = e)`, the same core in the reference.
      const term =
        range === null
          ? rest
          : this.ascribed({ name: null, type: range.type }, rest, {
              start: range.source.start,
              end: rest.source.end,
            });
      // Verify checks the call and the range match, after the domain's.
      const steps = [...domain, call].reduceRight<LocatedExpression>(
        (second, first) => ({ kind: "sequence", first, second, source }),
        this.rangeMatch(q, term, {
          kind: "range",
          effect: effect.effect ?? defaultEffect,
          top: false,
        }),
      );
      return {
        kind: "lambda",
        parameter,
        declared: { ...effect, domain: domain.length, contract: true },
        body: declareAll(
          [
            ...match.declared,
            ...match.valueDeclared,
            ...(parameterValue === null ? [] : [parameterValue.name]),
            result,
          ],
          placeBinders(steps, local, this.carried),
          source,
        ),
        source,
      };
    });
    return lambda;
  }

  /**
   * `left | right`, right-associative, its operands additions, as the
   * reference's `Choose := To ['|' Choose]` (funl has no `..`). Each branch
   * of a choice is a block. Whether the operand is a branch is known only
   * after it, so its names (declared inside brackets, as in
   * `(x := 1; x) | 2`) are collected apart, then either scoped to the
   * branch or handed to the enclosing block.
   */
  private choice(): LocatedExpression {
    this.blocks.push([]);
    const operand = this.addition();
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
  private operand(functions: boolean): LocatedExpression {
    const marker = this.tokens[this.position + 1]?.text;
    if (this.at(":")) return this.ascribedTerm(this.typeTerm());
    if (this.current().kind === "identifier" && marker === "(" && this.functionDefinitionAhead()) {
      const name = this.take();
      this.declareName({ name: name.text, range: name.range, placed: true });
      return this.functionDefinition(name);
    }
    if (this.current().kind === "identifier" && marker === "[") this.rejectBracketDefinition();
    if (this.current().kind !== "identifier" || (marker !== ":=" && marker !== ":")) {
      if (
        builtinNames.some((name) => this.at(name)) &&
        marker === "(" &&
        this.functionDefinitionAhead()
      ) {
        // An approved gap: the reference lets a definition shadow a built-in.
        this.error(`${this.current().text} is built in: a definition cannot name it.`);
      }
      const term = this.equation();
      // A bracketed `(x: t)` or `(:t)` takes `:=` and the infix colon as
      // `x: t` does: `(x: int) : int` (the reference's defn sees through brackets).
      if (this.writtenTypes.has(term) && (this.at(":") || this.at(":="))) {
        return this.ascribedTerm(term);
      }
      // Anything else is not defined, a bracketed head included, which
      // the reference reads as the definition inside (an approved gap).
      if (this.at(":=")) {
        this.error(
          "The left of := must be a name (x := e), a declaration (x: t := e), or a function head (f(p) := e).",
        );
      }
      return term;
    }
    const name = this.take();
    this.declareName({ name: name.text, range: name.range, placed: true });
    if (marker === ":=") return this.definition(name, functions);
    this.declareName({ name: typedName(name.text), range: name.range, placed: true });
    const typed = this.typed(name, typedName(name.text));
    return this.ascribedTerm(typed);
  }

  /**
   * `x: t = e` and `:t = e`, the reference's `(In | Var) '=' Def`: an
   * ascription, as `(x: t) = e` is, with e a declaration's value. `x: t := e`
   * and `:t := e` are the same ascription (DSTY1/2 and DSWILD2 desugar `:=`
   * and `=` alike). A further `: u`, as in `y: int : int`, is the
   * reference's infix colon `e1 : u`, `e1 := :u` (`ds (e1 : e2) = defn e1
   * (Range e2)`): for `x: t : u` that is `x := (:u |> t)`, and a chain
   * `x: t : u : w = e` is `x := ((e |> w) |> u) |> t`, the last type making
   * the value `:w` when no `=` follows. Without any of these, the term itself.
   */
  private ascribedTerm(term: LocatedExpression): LocatedExpression {
    if (!this.at("=") && !this.at(":=") && !this.at(":")) return term;
    const written = this.writtenTypes.get(term);
    if (written === undefined) throw new Error("A type term records its written type.");
    // Each further `: u`, read as the term :u so it records its type.
    const further: LocatedExpression[] = [];
    while (this.at(":")) further.push(this.typeTerm());
    let value: LocatedExpression;
    if (this.at("=") || this.at(":=")) {
      this.take();
      value = this.whereExpression(false);
    } else {
      const last = further.pop();
      if (last === undefined) throw new Error("A further colon was read.");
      value = last;
    }
    for (const typeTerm of further.reverse()) {
      const type = this.writtenTypes.get(typeTerm);
      if (type === undefined) throw new Error("A type term records its written type.");
      value = this.ascribed(type, value, { start: typeTerm.source.start, end: value.source.end });
    }
    return this.ascribed(written, value, { start: term.source.start, end: value.source.end });
  }

  /**
   * The `=>` of the function starting here (as arrowAhead finds it), or
   * null. As the reference's `Fun := Def {'=>' Fun}`, any declaration
   * followed by `=>` is a function's parameter:
   * `n => e`, `(p) => e`, `x: int => x`, `:t => e`, `1 => 3`,
   * `(p) where c => e`, `:int = 3 => 7`. Two exceptions: `x := …` is a
   * definition whose value may be a function (the approved `f := (p => e)`),
   * and `set`/`var` are not parameters funl can read. The definition form
   * is no exception, as in the reference: `f(x: int) := (y: int) => y` is a
   * function whose parameter is the definition `f(x: int) := (y: int)`.
   */
  private functionArrow(): { readonly index: number; readonly where: boolean } | null {
    const token = this.current();
    if (token.kind === "eof" || this.at("set") || this.at("var")) return null;
    if (token.kind === "identifier" && this.tokens[this.position + 1]?.text === ":=") return null;
    const arrow = this.arrowAhead(this.position);
    // A declaration inside a parameter never starts a function at that
    // parameter's own arrow: `(x: int) where (x > 0) => x`.
    return arrow === null || arrow.index === this.parameterArrow ? null : arrow;
  }

  /**
   * The `=>` that follows, outside brackets, in the declaration starting at
   * from, with whether a `where` came before it: before the statement ends,
   * and before a `,` unless a `where` came first, whose conditions may hold
   * commas (`where Defs`).
   */
  private arrowAhead(from: number): { readonly index: number; readonly where: boolean } | null {
    let depth = 0;
    let where = false;
    for (let index = from; index < this.tokens.length; index++) {
      const token = this.tokens[index];
      if (token === undefined || token.kind === "eof") return null;
      const text = token.text;
      if (text === "(" || text === "[" || text === "{") depth++;
      else if (text === ")" || text === "]" || text === "}") {
        if (depth === 0) return null;
        depth--;
      } else if (depth === 0) {
        if (text === "=>") return { index, where };
        if (text === ";") return null;
        // After a braced condition, `where {c}`, a comma is the enclosing list's.
        if (text === "where") where ||= this.tokens[index + 1]?.text !== "{";
        else if (!where && text === ",") return null;
      }
    }
    return null;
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
      } else if (name === "open" || name === "closed" || name === "invariant") {
        // An approved gap: the reference reads them (getLamSpecs); funl's
        // functions are all closed.
        this.error(`funl does not read <${name}>: its functions are all closed.`);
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
   * a core pattern, the single name u of the argument, plus statements run
   * before the body. Common forms are parsed directly, each lowered by its
   * Verse rule:
   *
   * - A name is an occurrence of a variable in scope, as in Verse: the part
   *   must equal it, `'1 = x` (MVar). Only `x: t` and `x := e` bind.
   * - `(t1, t2)` is MTup: `'3 = ('1, '2)`, then each item matched against
   *   its part, left to right; as for tuples, `(t,)` has one item and `(t)`
   *   is t.
   * - `x: t` is `x := :t`: the part, named x', is checked by t, and x is
   *   bound to the result, `x = t[x']` (MDef, MColon2), `x: any` included.
   * - `:t` checks the part with t and binds nothing, `t['1]` (MColon2).
   * - `x := e` binds x to the part's match against e, `x = ('u1 ⇝ e)` (MDef):
   *   for a term whose rule is an equation, `x = ('u1 = e; 'u1)`.
   * - An integer requires the part to equal it (MLit).
   * - `p where c` matches p, then runs c, whose names scope over the body.
   *
   * Any other item, like `(1 | 2)` or `(x > 7; x: int)`, is matched as
   * Essential Verse matches a term (see match). Parts that the source leaves
   * unnamed get the names '1, '2, …, which no source name can clash with.
   * Outside parentheses, `n => …`, the parameter is a single name.
   */
  private parameter(match: ParameterMatch): MatchedParameter {
    // A form with a direct lowering, as for an item: `(p)`, `n`, `x: t`,
    // `:t`, `_`, an integer. It is the whole parameter when the arrow, the
    // effects (after brackets) or a where follows; otherwise, as
    // `:int = 3 => 7`, `(x) | 1 => 2` or `(x: int): int => x` (the infix
    // colon on the parameter, `x := (:int |> int)`, as in Verse), the
    // parameter is a general term.
    const saved = this.saveParameterState(match);
    const group = this.at("(");
    const direct = this.directItem(match);
    const ends = this.at("=>") || this.at("where") || (group && this.at("<"));
    if (direct !== null && ends) {
      // `(p) where c => e`: the where is part of the parameter, as inside brackets.
      return this.withWhere(match, direct);
    }
    this.restoreParameterState(match, saved);
    return this.termItem(match);
  }

  /**
   * `(p1, p2, …)`: a tuple of items, or, with one item and no comma, that
   * item. A tuple is Essential Verse's MTup, `u ⇝ (t1, t2)` being
   * `∃x1 x2. u = (x1, x2); x1 ⇝ t1; x2 ⇝ t2`: the part is a new name u, it
   * must be a tuple of the items' parts, and only then are the items matched,
   * left to right. Each item's part is the name its own match starts from.
   */
  private parameterGroup(match: ParameterMatch): MatchedParameter {
    // A group with a statement separator is a sequence, a single term: as in
    // the reference parser a comma binds tighter, so `(x > 7; x: int, y)` is
    // `(x > 7; (x: int, y))`.
    if (this.groupHasSemicolon()) return this.termItem(match, () => this.parenthesized());
    const start = this.expect("(").range.start;
    // Where the items' matches start, for the tuple's equation to go first.
    const statements = match.statements.length;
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
    const input = `'${++match.anonymous}`;
    const parts = items.map(({ pattern }): Atom => {
      // Every item's core pattern is a name: the part its match starts from.
      if (pattern.kind !== "name") throw new Error("A parameter item's pattern is a name.");
      return { kind: "variable", name: pattern.name, source: pattern.source ?? source };
    });
    // The parts are MTup's ∃x1 x2: unknowns the tuple's equation determines.
    for (const part of parts) {
      if (part.kind === "variable") match.declared.push(part.name);
    }
    const split: LocatedExpression = {
      kind: "equal",
      left: { kind: "variable", name: input, source },
      right: { kind: "tuple", items: parts, source },
      source,
    };
    match.statements.splice(statements, 0, split);
    return {
      pattern: { kind: "name", name: input, source },
      value: { kind: "tuple", items: items.map((item) => item.value), source },
    };
  }

  /** Whether the bracketed group starting here holds a `;` of its own. */
  private groupHasSemicolon(): boolean {
    let depth = 0;
    for (let index = this.position; index < this.tokens.length; index++) {
      const text = this.tokens[index]?.text;
      if (text === "(" || text === "[" || text === "{") depth++;
      else if (text === ")" || text === "]" || text === "}") depth--;
      if (depth === 0) return false;
      if (depth === 1 && text === ";") return true;
    }
    return false;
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
    match.valueDeclared.length = saved.valueDeclared;
    match.anonymous = saved.anonymous;
  }

  /**
   * `p where c`, Essential Verse's MWhere, `i ⇝ (p where c)` is
   * `w := (i ⇝ p); c; w`: c runs after p's match, and the item's value is
   * p's. c's names belong to the function, so they scope over its body.
   */
  private withWhere(match: ParameterMatch, item: MatchedParameter): MatchedParameter {
    // After a braced condition another where may follow, as in whereExpression.
    while (this.at("where")) {
      this.take();
      match.statements.push(this.whereCondition());
    }
    return item;
  }

  /** An item with a direct lowering, or null when the item is a general term. */
  private directItem(match: ParameterMatch): MatchedParameter | null {
    const start = this.current().range.start;
    const both = (statement: LocatedExpression): void => {
      match.statements.push(statement);
    };
    const variable = (name: string, source: SourceRange): Atom => ({
      kind: "variable",
      name,
      source,
    });
    const next = (offset: number) => this.tokens[this.position + offset]?.text;
    const endsItem = (text: string | undefined) =>
      text === "," || text === ")" || text === "where" || text === "=>";
    if (this.at("(")) return this.parameterGroup(match);
    if (this.at("_") && endsItem(next(1))) return this.wildcard(match);
    // `_: t` is `:t`, as Essential Verse desugars it (DSWILD2).
    if (this.at("_") && next(1) === ":") this.take();
    if (this.at(":")) {
      const input = `'${++match.anonymous}`;
      const source = this.current().range;
      this.take();
      const type = this.typeOperand();
      const range = { start, end: type.source.end };
      const check = (): LocatedExpression =>
        this.named((atom) => ({
          kind: "apply",
          callee: atom(type),
          argument: variable(input, source),
          source: range,
          typeCheck: true,
        }));
      const result = `'${++match.anonymous}`;
      match.valueDeclared.push(result);
      match.statements.push({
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
    const literalKind = this.current().kind;
    const literal =
      literalKind === "integer" || literalKind === "char" || literalKind === "string"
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
      // MDef, `u ⇝ (x := t)` is `x = (u ⇝ t)`: x is the match's value, the
      // wrapped part for a function term, t's result for :t, and the part
      // itself for a term whose rule is an equation, `x = (u = e; u)`.
      const term = definition.kind === "equal" ? definition.right : null;
      if (term === null) throw new Error("A definition is an equation.");
      // The part gets a fresh name: x is the match's value, which for a
      // function term or :t is not the part itself. Its uses are where e is.
      const input = this.freshMatchName(term.source ?? name.range);
      match.declared.push(name.text);
      both({
        ...definition,
        kind: "equal",
        left: variable(name.text, name.range),
        right: this.matchOrEqual(input, term, inDomain),
      });
      return {
        pattern: { kind: "name", name: input.name, source: definition.source },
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
    return { pattern: { kind: "name", name: input, source: name.range }, value: part };
  }

  /**
   * Any other item: a term, matched against the part as Essential Verse
   * matches it (see match). In a sequence, `(x > 7; x: int)`, the earlier
   * statements run as they are and the last is matched; a choice
   * `(1 | 2)` matches either alternative.
   */
  private termItem(
    match: ParameterMatch,
    parseTerm: () => LocatedExpression = () => this.whereExpression(),
  ): MatchedParameter {
    // The part is named before the term is read, and functions in the term
    // number their own unnamed parts after it: a function term here, as in
    // `((1) => 3) => 7`, is matched by a wrapper that calls the part from
    // inside a lambda declaring that function's '1, '2, …, which must not
    // capture it.
    const input = `'${++match.anonymous}`;
    const floor = this.anonymousFloor;
    const highest = this.anonymousHighest;
    this.anonymousFloor = match.anonymous;
    this.anonymousHighest = 0;
    let term: LocatedExpression;
    try {
      term = parseTerm();
    } finally {
      this.anonymousFloor = floor;
    }
    // This function's later parts come after the term's functions' parts, so
    // the core never shows an inner '2 shadowing an outer one.
    const inner = this.anonymousHighest;
    match.anonymous = Math.max(match.anonymous, inner);
    this.anonymousHighest = Math.max(highest, inner);
    const part: Atom = { kind: "variable", name: input, source: term.source };
    const pattern: LocatedPattern = { kind: "name", name: input, source: term.source };
    const matched = this.domainMatch(part, term, inDomain);
    if (matched === null) {
      const statement: LocatedExpression = {
        kind: "equal",
        left: part,
        right: term,
        source: term.source,
      };
      match.statements.push(statement);
      return { pattern, value: part };
    }
    const result = `'${++match.anonymous}`;
    const value: Atom = { kind: "variable", name: result, source: term.source };
    match.valueDeclared.push(result);
    match.statements.push({ kind: "equal", left: value, right: matched, source: term.source });
    return { pattern, value };
  }

  /**
   * `e1 where e2`, as the reference parser reads it: looser than a choice
   * and an annotation, and inside the value of `:=` (`Def := … ':=' Def`),
   * so `x := 1 | 2 where c` is `x := ((1 | 2) where c)` and `x: int where c`
   * is `(x: int) where c`. Its right side is a list of definitions separated
   * by commas, a sequence (Verse's `where Defs`), or a braced block alone
   * (`where KeyBlock`), after which a comma belongs to the enclosing list.
   * Outside a match it is Essential Verse's MWhere against a fresh input,
   * `w := e1; e2; w`: e1's value, once e2 holds.
   *
   * `functions` says whether a function may start here without brackets
   * (see declaration).
   */
  private whereExpression(functions = true): LocatedExpression {
    let left = this.declaration(functions);
    // A list condition takes any where after it into its last item; after a
    // braced one, another where applies to the whole: `(e where {c}) where d`.
    while (this.at("where")) {
      this.take();
      left = this.whereTerm(left, this.whereCondition());
    }
    return left;
  }

  /** `left where right` as MWhere against a fresh input: `w := left; right; w`. */
  private whereTerm(left: LocatedExpression, right: LocatedExpression): LocatedExpression {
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
    if (this.at("{") && this.tokens[this.position + 1]?.text === "}") {
      // An empty block holds no condition: it gives (), as the reference's empty List.
      const start = this.take().range.start;
      return { kind: "tuple", items: [], source: { start, end: this.take().range.end } };
    }
    if (this.at("{")) return this.primary();
    const conditions = [this.whereExpression(false)];
    this.rejectStrayAnnotation();
    while (this.at(",")) {
      this.take();
      conditions.push(this.whereExpression(false));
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
   * Essential Verse's match `input ⇝ term`, null when the term is one whose
   * rule is an equation, `input = term` (MVar, MLit, MPrim, MApp, MCheck):
   * a name, an integer, a call or an operator, a check, `all` or `one`. Every
   * other term has its own rule (see match), applied whatever its parts are.
   */
  private domainMatch(input: Atom, term: Expression, side: MatchSide): LocatedExpression | null {
    return this.matchesAsTerm(term) ? this.match(input, term, side) : null;
  }

  private matchOrEqual(input: Atom, term: Expression, side: MatchSide): LocatedExpression {
    return this.domainMatch(input, term, side) ?? equation(input, term);
  }

  private match(input: Atom, term: Expression, side: MatchSide): LocatedExpression {
    const source = term.source ?? input.source ?? { start: 0, end: 0 };
    const contract = this.contracts.get(term);
    if (contract !== undefined) {
      // In a plain function's range (MFun with blob MTop) a function term
      // is its lambda, which the input is left to equal.
      // At MTop (a plain function's range, and the program's own terms) MFun
      // leaves the input alone: the match's value is the lambda itself.
      return side.top ? located(term, source) : contract(input);
    }
    // TOfTypeVD (TOfTypeVR in a range): the ascription is computed, whatever the input.
    if (this.ascriptions.has(term)) {
      const inRange = this.rangeAscriptions.get(term);
      return located(
        side.kind === "range" && inRange !== undefined ? inRange(side.effect) : term,
        source,
      );
    }
    const typeTerm = this.typeTerms.get(term);
    if (typeTerm !== undefined) return typeTerm(input, side);
    // `()` is MTup with no items: the input must be (), and the value is ().
    const items = this.tupleItems.get(term) ?? (isEmptyTuple(term) ? [] : undefined);
    if (items !== undefined) return this.tupleMatch(input, items, source, side);
    const definition = this.definitions.get(term);
    if (definition !== undefined) {
      return {
        kind: "equal",
        left: definition.name,
        right: this.matchOrEqual(input, definition.value, side),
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
            right: this.matchOrEqual(input, where.left, side),
            source,
          },
          second: { kind: "sequence", first: where.right, second: result, source },
          source,
        },
        source,
      );
    }
    const unification = this.equations.get(term);
    if (unification !== undefined) return this.unifyMatch(input, unification, side, source);
    if (this.expressionTerms.has(term)) return equation(input, term);
    switch (term.kind) {
      case "sequence":
        // MSemi: earlier statements run as they are; the last is the term.
        return { ...term, second: this.matchOrEqual(input, term.second, side), source };
      case "var":
        // The var's value is computed as usual; its body is the term.
        return { ...term, body: this.matchOrEqual(input, term.body, side), source };
      case "exists": {
        const body = this.matchOrEqual(input, term.body, side);
        // The match may replace the only use, like x' in a branch `x: int`.
        if (!freeVariables(body).has(term.name)) return located(body, source);
        return { ...term, body, source };
      }
      case "choice":
        // MChoice: each branch is a block, so the names it declares stay in it.
        return {
          kind: "choice",
          left: this.matchOrEqual(input, term.left, side),
          right: this.matchOrEqual(input, term.right, side),
          source,
        };
      case "if":
        // MIf: the condition is computed as it is, its names scope over the
        // then branch, and each branch, a block, is matched against input.
        return {
          ...term,
          thenBody: this.matchOrEqual(input, term.thenBody, side),
          elseBody: this.matchOrEqual(input, term.elseBody, side),
          source,
        };
      case "for":
        return this.forMatch(input, term, source, side);
      case "one": {
        // As a term, one{e} is `if (x := e) then x else fail` (the
        // reference's srcToTerm), matched by MIf: x is e's first value, and
        // input must equal it.
        const first = this.freshMatchName(source);
        return {
          kind: "if",
          condition: {
            kind: "exists",
            name: first.name,
            body: { kind: "equal", left: first, right: term.body, source },
            source,
          },
          thenBody: equation(input, first),
          elseBody: { kind: "fail", source },
          source,
        };
      }
      case "fail":
        // Mfail: nothing matches fail.
        return { ...term, source };
      default:
        return equation(input, term);
    }
  }

  /**
   * Essential Verse's MFor, `x ⇝ for(t0){t1}`. When t1 is a name i it is
   * MAll, `x = all{t0; i}`. Otherwise the reference's
   * `(x, y) = iter FOR {t0; λw. w ⇝ {t1}} ((), ()); y`: at each success of
   * t0 in turn a fresh unknown w, x's next item, is matched against t1 in
   * that success's context, before t0's next success. The core's for does
   * this itself when it has an input (see the for expression): its rounds
   * match their items, x must be the tuple of the items once t0 has no
   * success left, and the for's value, y, is the tuple of the matches'.
   */
  private forMatch(
    input: Atom,
    term: Extract<Expression, { readonly kind: "for" }>,
    source: SourceRange,
    side: MatchSide,
  ): LocatedExpression {
    if (term.body.kind === "variable") {
      // MAll: t0's names scope over i, as they do over a for's body.
      const { names, checks } = splitCondition(term.condition);
      const collected: LocatedExpression = {
        kind: "all",
        body: declareAll(
          names,
          {
            kind: "sequence",
            first: located(checks, source),
            second: located(term.body, source),
            source,
          },
          source,
        ),
        source,
      };
      return equation(input, collected);
    }
    const item = this.freshMatchName(source);
    return {
      kind: "for",
      condition: term.condition,
      body: this.matchOrEqual(item, term.body, side),
      input: { argument: input, item: item.name },
      source,
    };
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
    side: MatchSide,
  ): LocatedExpression {
    const parts = items.map((item) => ({
      item,
      part: this.freshMatchName(source),
      result: this.freshMatchName(source),
    }));
    const steps: LocatedExpression[] = [
      {
        kind: "equal",
        // The input's occurrence stands where the tuple is.
        left: input.kind === "variable" ? { ...input, source } : input,
        right: { kind: "tuple", items: parts.map(({ part }) => part), source },
        source,
      },
      ...parts.map(({ part, result, item }): LocatedExpression => ({
        kind: "equal",
        left: result,
        right: this.matchOrEqual(part, item, side),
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

  /**
   * Whether the term has a rule of its own rather than an equation (see
   * domainMatch). The rule applies whatever the term's parts are: `1 | 2`
   * is MChoice, `(u ⇝ 1) | (u ⇝ 2)`, not `u = (1 | 2)`.
   */
  private matchesAsTerm(term: Expression): boolean {
    if (this.expressionTerms.has(term)) return false;
    if (
      isEmptyTuple(term) ||
      this.ascriptions.has(term) ||
      this.contracts.has(term) ||
      this.typeTerms.has(term) ||
      this.tupleItems.has(term) ||
      this.equations.has(term) ||
      this.whereTerms.has(term) ||
      this.definitions.has(term)
    ) {
      return true;
    }
    switch (term.kind) {
      case "var":
      case "exists":
      case "sequence":
      case "choice":
      case "if":
      case "for":
      case "one":
      case "fail":
        return true;
      default:
        return false;
    }
  }

  /**
   * A body e with a declared range t: Essential Verse's `e |> t` (TOfType)
   * matched in the range (TOfTypeVR, the rewriter assuming verified code):
   * `q := e; check<succeeds>{ t[q] }`. e is computed, and its result must
   * have exactly one t result, which is the call's; a result t rejects
   * breaks the check, whatever the function's effect.
   */
  private rangeBody(
    result: MatchName,
    body: LocatedExpression,
    range: { readonly type: LocatedExpression; readonly source: SourceRange },
    effect: CheckEffect,
  ): LocatedExpression {
    // The range is written before the arrow: the node spans both.
    const source = {
      start: Math.min(range.source.start, body.source.start),
      end: body.source.end,
    };
    return this.named((atom) => {
      const type = atom(range.type);
      return {
        kind: "ascription",
        type,
        effect,
        body: {
          kind: "sequence",
          // This occurrence of the result's name stands where the body is.
          first: {
            kind: "equal",
            left: { ...result, source: body.source },
            right: body,
            source: body.source,
          },
          second: {
            kind: "check",
            effect: "succeeds",
            body: {
              kind: "apply",
              callee: type,
              // This occurrence of the result stands where the range is written.
              argument: { ...result, source: range.source },
              source: range.source,
              typeCheck: true,
            },
            source: range.source,
          },
          source,
        },
        source,
      };
    });
  }

  /**
   * A range's `q ⇝ bt`, for a function type's wrapped result q or a plain
   * function's own: `:t` is the assertion `q |><fx> t`, other terms match
   * by their rules (see match), and a term whose rule is an equation must
   * equal q.
   */
  private rangeMatch(result: Atom, term: LocatedExpression, side: MatchSide): LocatedExpression {
    return this.domainMatch(result, term, side) ?? equation(result, term);
  }

  /**
   * `type{t}`, Essential Verse's `function(x := t){x}`: a type whose check
   * matches its argument against the term t. A function term wraps the
   * argument in a contract, `:t` applies t, other terms match by their rules
   * (see match), and a term whose rule is an equation must equal it.
   */
  private typeOf(): LocatedExpression {
    const start = this.expect("type").range.start;
    this.expect("{");
    const input = `'u${++this.wrapped}`;
    const term = this.inBlock(() => this.sequence());
    const end = this.expect("}").range.end;
    const source = { start, end };
    const match = (part: Atom): LocatedExpression =>
      this.domainMatch(part, term, inDomain) ?? {
        kind: "sequence",
        first: { kind: "equal", left: part, right: term, source: term.source },
        second: part,
        source,
      };
    // MDef and MFun's p: `p := (x := (u ⇝ t))`, binding x to the match's
    // value, which the function returns (or, as a contract, compares).
    const domain = (part: Atom, defined: MatchName, value: MatchName): LocatedExpression => ({
      kind: "equal",
      left: value,
      right: { kind: "equal", left: defined, right: match(part), source },
      source,
    });
    const argument: Atom = { kind: "variable", name: input, source };
    const defined = this.freshMatchName(source);
    const value = this.freshMatchName(source);
    const lambda: LocatedExpression = {
      kind: "lambda",
      parameter: { kind: "name", name: input, source },
      // λu. p := (x := (u ⇝ t)); x
      body: declareAll(
        [defined.name, value.name],
        { kind: "sequence", first: domain(argument, defined, value), second: defined, source },
        source,
      ),
      source,
    };
    // As the function term (x := t) => x, matching a value f against
    // type{t} wraps it too: λu. p := (x := (u ⇝ t)); q := f[p]; q = x.
    this.contracts.set(lambda, (wrapped) => {
      const part = this.freshMatchName(source);
      const defined = this.freshMatchName(source);
      const value = this.freshMatchName(source);
      const result = this.freshMatchName(source);
      const names = [defined.name, value.name, result.name];
      const steps: LocatedExpression[] = [
        domain(part, defined, value),
        {
          kind: "equal",
          left: result,
          right: { kind: "apply", callee: { ...wrapped, source }, argument: value, source },
          source,
        },
        { kind: "equal", left: result, right: defined, source },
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
    return this.typeTermOf(this.typeOperand(), start);
  }

  /** The term `:t` for the type t, written from start. */
  private typeTermOf(type: LocatedExpression, start: number): LocatedExpression {
    const source = { start, end: type.source.end };
    const check = this.typeMatch(type, source);
    const unknown = `$${++this.temporaries}`;
    const node: LocatedExpression = {
      kind: "exists",
      name: unknown,
      body: check({ kind: "variable", name: unknown, source }, inDomain),
      source,
    };
    this.typeTerms.set(node, check);
    this.writtenTypes.set(node, { name: null, type });
    return node;
  }

  /**
   * `:t` after `=`, the approved departure `x = :int`: the reference reads
   * `:t` only where a declaration may start (see primary), and funl adds only
   * a statement whose whole right side it is, after a plain operand (no
   * operator) and a first `=`. Anything else, as `x = 1 = :int`,
   * `y := 1 = :int`, `if (x = :int)` or `x | 1 = :int`, is rejected at the
   * `:` as the reference rejects it. The type extends as after any `:`, so
   * `x = :int | 3` is `x = :(int | 3)`.
   */
  private statementType(start: number, equals: number): LocatedExpression {
    const colon = this.current().range;
    const message = "Put :t in parentheses here: (:t).";
    if (start !== this.statementStart || !this.plainOperand(start, equals)) {
      this.error(message, colon);
    }
    const type = this.typeTerm();
    const next = this.current();
    if (!(next.kind === "eof" || [";", ")", "]", "}"].includes(next.text))) {
      this.error(message, colon);
    }
    return type;
  }

  /** Whether the tokens from start up to end hold no operator outside brackets. */
  private plainOperand(start: number, end: number): boolean {
    const operators = ["|", "+", "-", "*", "<", "<=", ">", ">=", "="];
    let depth = 0;
    for (let index = start; index < end; index++) {
      const text = this.tokens[index]?.text;
      if (text === "(" || text === "[" || text === "{") depth++;
      else if (text === ")" || text === "]" || text === "}") depth--;
      // A leading `-` is an integer literal's sign, as in `-1 = :int`.
      else if (depth === 0 && text !== undefined && operators.includes(text)) {
        if (!(text === "-" && index === start)) return false;
      }
    }
    return true;
  }

  /**
   * The type after a `:`, the reference's `In := ':' (In | NotEq)`: a
   * comparison, so `:xs | x` is `:(xs | x)`, or another `:t`.
   */
  private typeOperand(): LocatedExpression {
    return this.at(":") ? this.typeTerm() : this.comparison();
  }

  /**
   * `t1 = t2`, left-associative as the reference's
   * `Eq := NotEq {'=' NotEq}`: `x = y = 3` is `(x = y) = 3`.
   */
  private equation(): LocatedExpression {
    const start = this.position;
    let left = this.comparison();
    while (this.at("=")) {
      const chained = this.position;
      this.take();
      const right = this.at(":") ? this.statementType(start, chained) : this.comparison();
      const source = { start: left.source.start, end: right.source.end };
      // `(:t) = e` and `(x: t) = e` are definitions in Essential Verse, not
      // equations (DSTY1/2, DSWILD2): `e |> t`, and `x := e |> t`.
      const written = this.writtenTypes.get(left);
      if (written !== undefined) {
        left = this.ascribed(written, right, source);
        continue;
      }
      const first = left;
      const plain = this.named((atom) => ({ kind: "equal", left: atom(first), right, source }));
      this.equations.set(plain, { left: first, right });
      const node = this.unification(plain, first, right, source);
      this.equations.set(node, { left: first, right });
      left = node;
    }
    return left;
  }

  /**
   * Essential Verse's `e |> t` matched in a domain, as the rewriter runs
   * verified code (TOfTypeVD, the counterpart of the range's TOfTypeVR):
   * `y := e; check<succeeds>{ t[y] }; y |> t`. Its match ignores the input
   * it is matched against, and its value is the assertion's, t's result.
   * With a name, `x := (e |> t)`.
   */
  private ascribed(
    written: { readonly name: Atom | null; readonly type: LocatedExpression },
    value: LocatedExpression,
    source: SourceRange,
  ): LocatedExpression {
    const result: MatchName = {
      kind: "variable",
      name: `$${++this.temporaries}`,
      source: value.source,
    };
    const type = written.type;
    const typeName: MatchName | null = isAtom(type)
      ? null
      : { kind: "variable", name: `$${++this.temporaries}`, source: type.source };
    const typeAtom: Atom = typeName ?? (isAtom(type) ? type : { kind: "tuple", items: [] });
    const assertion: LocatedExpression = {
      kind: "sequence",
      first: { kind: "equal", left: result, right: value, source: value.source },
      second: {
        kind: "sequence",
        first: {
          kind: "check",
          effect: "succeeds",
          body: { kind: "apply", callee: typeAtom, argument: result, source, typeCheck: true },
          source,
        },
        second: {
          kind: "ofType",
          value: result,
          type: typeAtom,
          effect: "succeeds",
          position: "domain",
          source,
        },
        source,
      },
      source,
    };
    const steps: LocatedExpression =
      typeName === null
        ? assertion
        : {
            kind: "sequence",
            first: { kind: "equal", left: typeName, right: type, source: type.source },
            second: assertion,
            source,
          };
    const declared = [result.name, ...(typeName === null ? [] : [typeName.name])];
    const node = declareAll(declared, steps, source);
    this.ascriptions.add(node);
    // In a range it is the ascription node: the rewriter's TOfTypeXR in
    // a lambda, which a caller's verification skolemises, and TOfTypeVR
    // in the function's own verification and in a run, which stops at the
    // check, whose one result is the value. Its effect is the function's.
    const check =
      assertion.kind === "sequence" && assertion.second.kind === "sequence"
        ? assertion.second.first
        : assertion;
    const checked: LocatedExpression = declareAll(
      [result.name],
      {
        kind: "sequence",
        first: assertion.kind === "sequence" ? assertion.first : assertion,
        second: check,
        source,
      },
      source,
    );
    this.rangeAscriptions.set(node, (effect) => {
      const inRange: LocatedExpression = {
        kind: "ascription",
        type: typeAtom,
        effect,
        body: checked,
        source,
      };
      return typeName === null
        ? inRange
        : declareAll(
            [typeName.name],
            {
              kind: "sequence",
              first: { kind: "equal", left: typeName, right: type, source: type.source },
              second: inRange,
              source,
            },
            source,
          );
    });
    if (written.name === null) return node;
    const definition: LocatedExpression = {
      kind: "equal",
      left: written.name,
      right: node,
      source,
    };
    this.definitions.set(definition, { name: written.name, value: node });
    return definition;
  }

  /**
   * An equation as a term of the program, Essential Verse's MUnif against a
   * fresh u (matchTop): `(u ⇝ t1) = (u ⇝ t2)`, both sides matched against
   * the same input, left first. Matching a term against a fresh unknown is
   * computing it, and where the match's value is the input itself
   * (valueIsInput), the left side's match is u computed: then only the
   * right side's match is written, against that value, `r := (l ⇝ t2); l =
   * r`, and only where it uses its input (usesInput). Otherwise the
   * equation is the plain one, which those two rules make it equal to.
   */
  private unification(
    plain: LocatedExpression,
    left: LocatedExpression,
    right: LocatedExpression,
    source: SourceRange,
  ): LocatedExpression {
    const computedLeft = this.valueIsInput(left);
    if (computedLeft && !this.usesInput(right)) return plain;
    if (!computedLeft) {
      const input = this.freshMatchName(source);
      return declareAll([input.name], this.match(input, plain, atTop), source);
    }
    const named = left.kind === "variable" && !this.readsVar(left);
    const value: MatchName = named
      ? { kind: "variable", name: left.name, source: left.source }
      : { kind: "variable", name: `$${++this.temporaries}`, source: left.source };
    const steps: LocatedExpression = this.reachesEquation(right)
      ? {
          kind: "sequence",
          first: this.meetsIn(value, right, value, atTop, source),
          second: value,
          source,
        }
      : this.meetsIn(value, right, value, atTop, source);
    if (named) return steps;
    return declareAll(
      [value.name],
      {
        kind: "sequence",
        first: { kind: "equal", left: value, right: left, source: left.source },
        second: steps,
        source,
      },
      source,
    );
  }

  /**
   * MUnif, `u ⇝ (t1 = t2)` is `(u ⇝ t1) = (u ⇝ t2)`, as the rewriter goes on
   * with it. A left side whose rule is an equation is `u = t1`, and by Norm4
   * u itself is then the value the right side meets; any other left side's
   * match gives that value. The right side meets it (meetsIn).
   */
  private unifyMatch(
    input: Atom,
    unification: { readonly left: Expression; readonly right: Expression },
    side: MatchSide,
    source: SourceRange,
  ): LocatedExpression {
    if (!this.matchesAsTerm(unification.left)) {
      return {
        kind: "sequence",
        first: { kind: "equal", left: input, right: unification.left, source },
        second: {
          kind: "sequence",
          first: this.meetsIn(input, unification.right, input, side, source),
          second: input,
          source,
        },
        source,
      };
    }
    const left = this.freshMatchName(source);
    return declareAll(
      [left.name],
      {
        kind: "sequence",
        first: {
          kind: "equal",
          left,
          right: this.matchOrEqual(input, unification.left, side),
          source,
        },
        second: {
          kind: "sequence",
          first: this.meetsIn(left, unification.right, input, side, source),
          second: left,
          source,
        },
        source,
      },
      source,
    );
  }

  /**
   * `v = (u ⇝ t)`: the value v meets the term's match against the input u.
   * Where the match is itself an equation the rewriter's Norm2 splits it,
   * `v = (e1 = e2)` being `v = e1; v = e2`, so each part meets v and the
   * parts are not compared with each other: an equation term, and the `u =
   * e` of a term whose rule is an equation (`v = u; v = e`). It is reached
   * through the rules that hand the value on: Norm1 (`v = (e1; e2)` is `e1; v
   * = e2`), a choice or an `if` once it is resolved, a block's binders
   * floating out, and MDef (`v = (k := t)` is `v = k; v = (u ⇝ t)`). Any
   * other term is matched against u, `r := (u ⇝ t); v = r`.
   */
  private meetsIn(
    value: Atom,
    term: Expression,
    input: Atom,
    side: MatchSide,
    source: SourceRange,
  ): LocatedExpression {
    const sequence = (first: LocatedExpression, second: LocatedExpression): LocatedExpression => ({
      kind: "sequence",
      first,
      second,
      source,
    });
    const same =
      value.kind === "variable" && input.kind === "variable" && value.name === input.name;
    if (!this.matchesAsTerm(term)) {
      // `u = e`, split: v = u; v = e.
      const meetsTerm: LocatedExpression = { kind: "equal", left: value, right: term, source };
      return same
        ? meetsTerm
        : sequence({ kind: "equal", left: value, right: input, source }, meetsTerm);
    }
    // With v not u itself, any tail's `u = e` is split; with v = u only an
    // equation's. A term the parser recorded (a tuple, a where, a type, a
    // named operand) has its own rule, not its core's shape.
    const splits = !same || this.reachesEquation(term);
    const unification = splits ? this.equations.get(term) : undefined;
    const definition = splits ? this.definitions.get(term) : undefined;
    if (
      unification !== undefined ||
      definition !== undefined ||
      (splits && this.handsValueOn(term))
    ) {
      if (unification !== undefined) {
        return sequence(
          this.meetsIn(value, unification.left, input, side, source),
          this.meetsIn(value, unification.right, input, side, source),
        );
      }
      if (definition !== undefined) {
        return sequence(
          { kind: "equal", left: value, right: definition.name, source },
          this.meetsIn(value, definition.value, input, side, source),
        );
      }
      switch (term.kind) {
        case "sequence":
          return { ...term, second: this.meetsIn(value, term.second, input, side, source), source };
        case "var":
        case "exists":
          return { ...term, body: this.meetsIn(value, term.body, input, side, source), source };
        case "choice":
          return {
            kind: "choice",
            left: this.meetsIn(value, term.left, input, side, source),
            right: this.meetsIn(value, term.right, input, side, source),
            source,
          };
        case "if":
          return {
            ...term,
            thenBody: this.meetsIn(value, term.thenBody, input, side, source),
            elseBody: this.meetsIn(value, term.elseBody, input, side, source),
            source,
          };
        default:
          break;
      }
    }
    const result = this.freshMatchName(source);
    return declareAll(
      [result.name],
      sequence(
        { kind: "equal", left: result, right: this.match(input, term, side), source },
        { kind: "equal", left: value, right: result, source },
      ),
      source,
    );
  }

  /** Whether the term hands its value on as written: not a term with a rule of its own. */
  private handsValueOn(term: Expression): boolean {
    return !(
      this.tupleItems.has(term) ||
      this.typeTerms.has(term) ||
      this.contracts.has(term) ||
      this.whereTerms.has(term) ||
      this.ascriptions.has(term) ||
      this.namedParts.has(term) ||
      this.expressionTerms.has(term)
    );
  }

  /**
   * Whether an equation is reached through the rules `meetsIn` follows: an
   * equation itself, a sequence's last statement, a choice's or an `if`'s
   * branches, an exists or var body, a definition's value.
   */
  private reachesEquation(term: Expression): boolean {
    if (this.expressionTerms.has(term)) return false;
    if (this.equations.has(term)) return true;
    const definition = this.definitions.get(term);
    if (definition !== undefined) return this.reachesEquation(definition.value);
    if (this.matchesAsTerm(term) === false) return false;
    switch (term.kind) {
      case "sequence":
        return this.reachesEquation(term.second);
      case "var":
      case "exists":
        return this.reachesEquation(term.body);
      case "choice":
        return this.reachesEquation(term.left) || this.reachesEquation(term.right);
      case "if":
        return this.reachesEquation(term.thenBody) || this.reachesEquation(term.elseBody);
      default:
        return false;
    }
  }

  /**
   * Whether matching the term against a fresh input gives that input as
   * its value, so that the match is the term computed. Not for `:t`, whose
   * value is t's result, nor a for with an input (MFor), whose value is the
   * tuple of its rounds' values.
   */
  private valueIsInput(term: Expression): boolean {
    if (this.expressionTerms.has(term) || this.contracts.has(term)) return true;
    if (this.typeTerms.has(term) || this.ascriptions.has(term)) return false;
    const items = this.tupleItems.get(term);
    if (items !== undefined) return items.every((item) => this.valueIsInput(item));
    const unification = this.equations.get(term);
    if (unification !== undefined) {
      return this.valueIsInput(unification.left) && this.valueIsInput(unification.right);
    }
    const definition = this.definitions.get(term);
    if (definition !== undefined) return this.valueIsInput(definition.value);
    const where = this.whereTerms.get(term);
    if (where !== undefined) return this.valueIsInput(where.left);
    switch (term.kind) {
      case "sequence":
        return this.valueIsInput(term.second);
      case "var":
      case "exists":
        return this.valueIsInput(term.body);
      case "choice":
        return this.valueIsInput(term.left) && this.valueIsInput(term.right);
      case "if":
        return this.valueIsInput(term.thenBody) && this.valueIsInput(term.elseBody);
      case "for":
        return term.body.kind === "variable";
      default:
        return true;
    }
  }

  /**
   * Whether matching the term against an input uses that input otherwise
   * than to equal the term's value: MTup binds it to a tuple of new parts
   * before the items are matched, `:t` applies t to it, MFor counts its
   * items, and MUnif matches another term against it, here or through the
   * rules that pass the input on (MSemi, MChoice, MIf, MWhere, MDef).
   */
  private usesInput(term: Expression): boolean {
    if (this.expressionTerms.has(term) || this.contracts.has(term)) return false;
    const items = this.tupleItems.get(term);
    if (items !== undefined) return true;
    if (this.typeTerms.has(term) || this.equations.has(term)) return true;
    const definition = this.definitions.get(term);
    if (definition !== undefined) return this.usesInput(definition.value);
    const where = this.whereTerms.get(term);
    if (where !== undefined) return this.usesInput(where.left);
    switch (term.kind) {
      case "sequence":
        return this.usesInput(term.second);
      case "var":
      case "exists":
        return this.usesInput(term.body);
      case "choice":
        return this.usesInput(term.left) || this.usesInput(term.right);
      case "if":
        return this.usesInput(term.thenBody) || this.usesInput(term.elseBody);
      case "for":
        // MAll, for a name as the body, equates the input with an all.
        return term.body.kind !== "variable";
      default:
        return false;
    }
  }

  /**
   * The reference's comparisons, each right-associative and looser than a
   * choice: `Less := Greater ['<' | "<=" Less]` over
   * `Greater := Choose ['>' | ">=" Greater]`. So `x < 1 | 2` is
   * `x < (1 | 2)` and `1 < 2 < 3` is `1 < (2 < 3)`. A comparison's value is
   * its left operand, so a chain holds when each step does, and a chain
   * may turn: `3 > 2 < 5` is `(3 > 2) < 5`. One the reference parses as a
   * specifier is rejected (see greater). funl has no `<>`.
   */
  private comparison(): LocatedExpression {
    return this.comparisonAfter(null);
  }

  /**
   * A comparison, `Less := Greater ['<' | "<=" Less]`. After a `<` that
   * may open the reference's specifier, `specifier` is that `<`.
   */
  private comparisonAfter(specifier: Token | null): LocatedExpression {
    const left = this.greater(specifier);
    if (!this.at("<") && !this.at("<=")) return left;
    const operator = this.take();
    const next = operator.text === "<" && this.mayStartSpecifier(operator) ? operator : null;
    const right = this.comparisonAfter(next);
    return this.compared(left, operator.text === "<" ? "<" : "<=", right);
  }

  /**
   * `a > b`, `a >= b`. After a `<` that may open a specifier, the
   * reference's `Spec := '<' Choose '>'` takes `< b >` as one when a `>`
   * follows the choice: `x < y > 0` is a parse error there and
   * `x < y >= 0` is `x<y> = 0`. funl has no specifiers, so it rejects
   * exactly those chains and reads every other one as the reference does.
   */
  private greater(specifier: Token | null): LocatedExpression {
    const left = this.choice();
    if (!this.at(">") && !this.at(">=")) return left;
    if (specifier !== null) {
      this.error(
        "Essential Verse reads < … > here as a specifier; put parentheses around one comparison.",
        { start: specifier.range.start, end: this.current().range.end },
      );
    }
    return this.compared(left, this.take().text === ">" ? ">" : ">=", this.greater(null));
  }

  /**
   * Whether the reference's specifier `'<' Choose` can start after this
   * `<`: with no space before the next token, or before a name, which its
   * parser reads after spaces, unless a space follows an index before `<`. Names include the builtins (`type` among them) and funl's `for`,
   * `check` and `_`, which are not reserved there (measured).
   */
  private mayStartSpecifier(operator: Token): boolean {
    const next = this.current();
    if (next.kind === "eof") return false;
    // After an index, `a[i]`, its postfix loop reads no space first, so a
    // specifier must touch the `]` (measured: `g[2] < x > 0` is a chain).
    const before = this.tokens[this.position - 2];
    if (before?.text === "]" && before.range.end !== operator.range.start) return false;
    if (next.range.start === operator.range.end) return true;
    if (next.kind === "identifier") return true;
    return specifierNames.has(next.text);
  }

  private compared(
    left: LocatedExpression,
    operator: "<" | "<=" | ">" | ">=",
    right: LocatedExpression,
  ): LocatedExpression {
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
      const wrap = checked && !(applied.kind === "builtin" && isEffectName(applied.name));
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
    if (effect === "iterates") {
      const block = this.regrouped(body, { start, end });
      this.expressionTerms.add(block);
      return block;
    }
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
    if (token.kind === "char") {
      this.take();
      const [value] = literalCodePoints(token);
      if (value === undefined) this.error("Expected a character.");
      return { kind: "char", value, source: token.range };
    }
    if (token.kind === "string") {
      // As the reference rewriter's srcToTerm, a string is the tuple of its
      // characters: "ab" is ('a', 'b'), and "" is ().
      this.take();
      return {
        kind: "tuple",
        items: literalCodePoints(token).map((value) => ({
          kind: "char",
          value,
          source: token.range,
        })),
        source: token.range,
      };
    }
    if (token.kind === "identifier") {
      this.take();
      return { kind: "variable", name: token.text, source: token.range };
    }
    // `type{t}` is a type built from a term; `type` on its own is the
    // built-in type of types, as in shipped Verse (see TypeName).
    if (this.at("type") && this.tokens[this.position + 1]?.text === "{") return this.typeOf();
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
    // As in the reference, `:t` starts a declaration (`In`, see operand) and
    // is no operand: `x | :xs`, `:xs | :ys` and `1 + :int` are rejected.
    if (this.at(":")) this.error("Put :t in parentheses here: (:t).");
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
    const statements = this.groupHasSemicolon();
    this.expect("(");
    const condition = this.inBlock(() => this.sequence(undefined, statements));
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
    const statements = this.groupHasSemicolon();
    this.expect("(");
    const condition = this.inBlock(() => this.sequence(undefined, statements));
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
    // A group holds statements when it is a sequence: `(x = :int; 1)`, not `(x = :int)`.
    const statements = this.groupHasSemicolon();
    const start = this.expect(open).range.start;
    if (this.at(close)) {
      return { kind: "tuple", items: [], source: { start, end: this.take().range.end } };
    }
    const content = this.sequence({ start, close }, statements);
    // A tuple that is the whole group already spans the brackets (commaList).
    if (this.tupleItems.has(content) && content.source.start === start) {
      this.expect(close);
      return content;
    }
    return this.regrouped(content, { start, end: this.expect(close).range.end });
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
      case "char":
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
      case "char":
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
        if (node.input === undefined) {
          return {
            ...node,
            condition: visit(node.condition, inner),
            body: visit(node.body, inner),
          };
        }
        return {
          ...node,
          condition: visit(node.condition, inner),
          body: visit(node.body, without(inner, [node.input.item])),
          input: { ...node.input, argument: atom(node.input.argument, vars) },
        };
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
      case "ofType":
        return { ...node, value: atom(node.value, vars), type: atom(node.type, vars) };
      case "ascription":
        return { ...node, type: atom(node.type, vars), body: visit(node.body, vars) };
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
