import { builtinNames, patternNames, splitCondition, unreachable } from "./ast.ts";
import type { Atom, Expression, Pattern } from "./ast.ts";
import { tokenize } from "./lexer.ts";
import type { Token } from "./lexer.ts";
import { ParseError } from "./source.ts";
import type { SourceRange } from "./source.ts";

type LocatedExpression = Expression & { readonly source: SourceRange };
type LocatedPattern = Pattern & { readonly source: SourceRange };

/** Parse surface notation into the existing core. Scope is checked by Machine. */
export function parse(source: string): LocatedExpression {
  return markReads(new Parser(source).parse(), source);
}

class Parser {
  private readonly source: string;
  private readonly tokens: readonly Token[];
  private position = 0;

  constructor(source: string) {
    this.source = source;
    this.tokens = tokenize(source);
  }

  parse(): LocatedExpression {
    const expression = this.sequence();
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

  private atom(expression: LocatedExpression): Atom {
    switch (expression.kind) {
      case "integer":
      case "variable":
      case "tuple":
      case "lambda":
      case "builtin":
      case "current":
        return expression;
      default:
        return this.error(
          "Expected an atom (a value or variable); name this computation first with ':='.",
          expression.source,
        );
    }
  }

  /**
   * A declaration scopes over the remainder of its enclosing sequence. Only an
   * if or for condition may end with one, since there its variable also scopes
   * over the body: `if (y := find(xs)) then { y } else { 0 }`.
   *
   * `x := e` declares x equal to e. `x: t` declares x and checks it with the
   * type t, as in Verse's `i:int; as[i]`: it means `exists x { t(x); … }`, so
   * x starts unknown and the check waits until something gives it a value.
   */
  private sequence(inCondition = false): LocatedExpression {
    if (this.at("var")) return this.varDeclaration(inCondition);
    const marker = this.tokens[this.position + 1]?.text;
    if (this.current().kind === "identifier" && (marker === ":=" || marker === ":")) {
      const name = this.take();
      const declaration = marker === ":=" ? this.definition(name) : this.annotation(name);
      this.rejectStrayAnnotation();
      const conditionEnds = () => inCondition && this.at(")");
      if (!conditionEnds()) this.expect(";");
      if (conditionEnds()) {
        return {
          kind: "exists",
          name: name.text,
          source: declaration.source,
          body: declaration,
        };
      }
      const body = this.sequence(inCondition);
      const source = { start: name.range.start, end: body.source.end };
      return {
        kind: "exists",
        name: name.text,
        source,
        body: { kind: "sequence", first: declaration, second: body, source },
      };
    }
    const first = this.choice();
    this.rejectStrayAnnotation();
    if (!this.at(";")) return first;
    this.take();
    if (this.atSequenceEnd()) return first;
    const second = this.sequence(inCondition);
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
  private varDeclaration(inCondition: boolean): LocatedExpression {
    const start = this.expect("var").range.start;
    const name = this.identifier();
    this.expect(":=");
    const value = this.choice();
    this.rejectStrayAnnotation();
    this.expect(";");
    if (this.atSequenceEnd()) this.error("A var needs code after it that uses it.");
    const body = this.sequence(inCondition);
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

  /** A `:` that does not follow a statement's leading name or a parenthesized parameter. */
  private rejectStrayAnnotation(): void {
    if (this.at(":")) {
      this.error(
        "A type annotation x: t starts a statement, or sits in a parameter's parentheses: (x: t) => ….",
      );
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
   * `x: t`, after the name: the check `t(x)`, located on the whole annotation.
   * Its result is discarded, which is the same as Verse's `x := t(x)` for
   * types that return their argument, like int and tuple.
   */
  private annotation(name: Token): LocatedExpression {
    this.expect(":");
    const type = this.application();
    return {
      kind: "apply",
      callee: this.atom(type),
      argument: { kind: "variable", name: name.text, source: name.range },
      source: { start: name.range.start, end: type.source.end },
    };
  }

  private choice(): LocatedExpression {
    if (this.startsFunction()) {
      const checks: LocatedExpression[] = [];
      const parameter = this.pattern(checks);
      const repeated = patternNames(parameter).find(
        (name, index, names) => names.indexOf(name) !== index,
      );
      if (repeated !== undefined) {
        this.error(`Parameter ${repeated} appears twice in the pattern.`, parameter.source);
      }
      this.expect("=>");
      // As in Verse, `(x: int) => e` checks its argument first: `x => { int(x); e }`.
      const body = checks.reduceRight<LocatedExpression>(
        (rest, check) => ({
          kind: "sequence",
          first: check,
          second: rest,
          source: { start: check.source.start, end: rest.source.end },
        }),
        this.choice(),
      );
      return {
        kind: "lambda",
        parameter,
        body,
        source: { start: parameter.source.start, end: body.source.end },
      };
    }
    const left = this.equation();
    if (!this.at("|")) return left;
    this.take();
    const right = this.choice();
    return {
      kind: "choice",
      left,
      right,
      source: { start: left.source.start, end: right.source.end },
    };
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
   * A name, or parentheses around patterns; as for tuples, `(x,)` has one item
   * and `(x)` is x. A name inside parentheses may carry a type, `(lo: int, hi)`,
   * whose check is added to checks, left to right.
   */
  private pattern(checks: LocatedExpression[], parenthesized = false): LocatedPattern {
    if (!this.at("(")) {
      const name = this.identifier();
      if (parenthesized && this.at(":")) {
        const check = this.annotation(name);
        checks.push(check);
        return { kind: "name", name: name.text, source: check.source };
      }
      return { kind: "name", name: name.text, source: name.range };
    }
    const start = this.take().range.start;
    const items: LocatedPattern[] = [];
    let trailingComma = false;
    while (!this.at(")")) {
      items.push(this.pattern(checks, true));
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
    return {
      kind: "equal",
      left: this.atom(left),
      right,
      source: { start: left.source.start, end: right.source.end },
    };
  }

  private comparison(): LocatedExpression {
    const left = this.addition();
    const operator = this.current().text;
    if (operator !== "<" && operator !== "<=" && operator !== ">" && operator !== ">=") return left;
    this.take();
    const right = this.addition();
    return {
      kind: "compare",
      operator,
      left: this.atom(left),
      right: this.atom(right),
      source: { start: left.source.start, end: right.source.end },
    };
  }

  private addition(): LocatedExpression {
    let left = this.multiplication();
    while (this.at("+") || this.at("-")) {
      const operator = this.take().text === "+" ? "+" : "-";
      const right = this.multiplication();
      left = {
        kind: "arithmetic",
        operator,
        left: this.atom(left),
        right: this.atom(right),
        source: { start: left.source.start, end: right.source.end },
      };
    }
    return left;
  }

  private multiplication(): LocatedExpression {
    let left = this.application();
    while (this.at("*")) {
      this.take();
      const right = this.application();
      left = {
        kind: "arithmetic",
        operator: "*",
        left: this.atom(left),
        right: this.atom(right),
        source: { start: left.source.start, end: right.source.end },
      };
    }
    return left;
  }

  private application(): LocatedExpression {
    let callee = this.primary();
    while (this.at("(") || this.at("[")) {
      let argument: LocatedExpression;
      let end: number;
      if (this.at("(")) {
        argument = this.parenthesized();
        end = argument.source.end;
      } else {
        this.take();
        argument = this.sequence();
        end = this.expect("]").range.end;
      }
      callee = {
        kind: "apply",
        callee: this.atom(callee),
        argument: this.atom(argument),
        source: { start: callee.source.start, end },
      };
    }
    return callee;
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
    if (this.at("set")) return this.assignment();
    if (this.at("if")) return this.conditional();
    if (this.at("for")) return this.loop();
    if (token.text === "all" || token.text === "one") {
      this.take();
      this.expect("{");
      const body = this.sequence();
      const end = this.expect("}").range.end;
      return { kind: token.text, body, source: { start: token.range.start, end } };
    }
    if (this.at("(")) return this.parenthesized();
    if (this.at("{")) {
      this.take();
      const body = this.sequence();
      const end = this.expect("}").range.end;
      return { ...body, source: { start: token.range.start, end } };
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
    let body = this.sequence();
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
    const condition = this.sequence(true);
    this.expect(")");
    this.expect("then");
    const thenBody = this.block();
    this.expect("else");
    const elseBody = this.block();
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
    const condition = this.sequence(true);
    this.expect(")");
    const body = this.block();
    return { kind: "for", condition, body, source: { start, end: body.source.end } };
  }

  private block(): LocatedExpression {
    if (!this.at("{")) this.error("Expected '{'.");
    return this.primary();
  }

  private parenthesized(): LocatedExpression {
    const start = this.expect("(").range.start;
    if (this.at(")")) {
      return { kind: "tuple", items: [], source: { start, end: this.take().range.end } };
    }
    const first = this.sequence();
    if (!this.at(",")) {
      return { ...first, source: { start, end: this.expect(")").range.end } };
    }
    const items = [this.atom(first)];
    while (this.at(",")) {
      this.take();
      if (this.at(")")) break;
      items.push(this.atom(this.sequence()));
    }
    return { kind: "tuple", items, source: { start, end: this.expect(")").range.end } };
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
