import { effectsText, unreachable } from "./ast.ts";
import type { Atom, Expression, Pattern } from "./ast.ts";
import { atomStringText, charText } from "./lexer.ts";
import type { SourceRange } from "./source.ts";

/**
 * The program as the machine runs it, after the parser's sugar is gone:
 * `x := e; body` is `exists x { x = e; body }`, `x: int` is `x = int[x']` for a
 * new unknown x', a parameter's matches run at the start of its body, and a use
 * of a var is a read. Each node remembers where it came from in the source, so whatever
 * the debugger highlights in the source can be highlighted here too.
 */
export interface CoreView {
  readonly text: string;
  /** Printed nodes in pre-order, so an enclosing node precedes the nodes inside it. */
  readonly nodes: readonly { readonly source: SourceRange; readonly core: SourceRange }[];
  /** Every printed node with its extent, in pre-order, for looking up what a range shows. */
  readonly printed: readonly { readonly expression: Expression; readonly core: SourceRange }[];
}

/** A node printed on one line when it is at most this long and has no binders or sequences. */
const INLINE_LENGTH = 56;

export function printCore(program: Expression): CoreView {
  const writer = new Writer();
  writer.expression(program, 0);
  return { text: writer.text, nodes: writer.nodes, printed: writer.printed };
}

/** A printed node: the expression and where this occurrence of it is in the text. */
export type PrintedNode = CoreView["printed"][number];

/**
 * The printed node a core range shows: the outermost printed exactly there,
 * else the smallest around it. An offset alone (an empty range) finds the
 * innermost node containing it, as a click does. A shared node, such as a name
 * printed twice, is found at the occurrence the range is in.
 */
export function corePrinted(view: CoreView, range: SourceRange): PrintedNode | null {
  if (range.start < range.end) {
    const exact = view.printed.find(
      (node) => node.core.start === range.start && node.core.end === range.end,
    );
    if (exact) return exact;
  }
  let best: PrintedNode | null = null;
  for (const node of view.printed) {
    const around =
      range.start < range.end
        ? node.core.start <= range.start && range.end <= node.core.end
        : node.core.start <= range.start && range.start < node.core.end;
    if (!around) continue;
    if (best === null || node.core.end - node.core.start < best.core.end - best.core.start) {
      best = node;
    }
  }
  return best;
}

/**
 * Where a source range appears in the core text. Several core nodes can share
 * one source range, as `exists x` and its sequence both come from `x := 1; …`;
 * the outermost is the one whose step runs first. A range that no node has
 * exactly, which manual ranges might be, maps to the smallest node around it.
 */
export function coreRange(view: CoreView, source: SourceRange | null): SourceRange | null {
  if (source === null) return null;
  const exact = view.nodes.find(
    (node) => node.source.start === source.start && node.source.end === source.end,
  );
  if (exact) return exact.core;
  let best: SourceRange | null = null;
  for (const node of view.nodes) {
    if (node.source.start > source.start || node.source.end < source.end) continue;
    if (best === null || node.core.end - node.core.start < best.end - best.start) best = node.core;
  }
  return best;
}

class Writer {
  text = "";
  nodes: { source: SourceRange; core: SourceRange }[] = [];
  printed: { expression: Expression; core: SourceRange }[] = [];
  /** A dry run measures a node's one-line form without recording anything. */
  private readonly measuring: boolean;

  constructor(measuring = false) {
    this.measuring = measuring;
  }

  private write(text: string): void {
    this.text += text;
  }

  private newline(depth: number): void {
    this.write(`\n${"  ".repeat(depth)}`);
  }

  /** Record the node's printed extent; it is pushed first to keep pre-order. */
  private node(expression: Expression, print: () => void): void {
    const start = this.text.length;
    const entry =
      expression.source && !this.measuring
        ? { source: expression.source, core: { start, end: start } }
        : null;
    if (entry) this.nodes.push(entry);
    const printed = this.measuring ? null : { expression, core: { start, end: start } };
    if (printed) this.printed.push(printed);
    print();
    if (entry) entry.core = { start, end: this.text.length };
    if (printed) printed.core = { start, end: this.text.length };
  }

  /** Whether a node reads best on one line: short, with no scope or sequence to show. */
  private inline(expression: Expression): boolean {
    if (!this.measuring && hasBlock(expression)) return false;
    const probe = new Writer(true);
    probe.expression(expression, 0);
    return !probe.text.includes("\n") && probe.text.length <= INLINE_LENGTH;
  }

  /** `{ … }` around code that would otherwise run into what follows it. */
  private braced(expression: Expression, depth: number): void {
    if (this.measuring || this.inline(expression)) {
      this.write("{ ");
      this.expression(expression, depth);
      this.write(" }");
      return;
    }
    this.write("{");
    this.newline(depth + 1);
    this.expression(expression, depth + 1);
    this.newline(depth);
    this.write("}");
  }

  /** A body that needs grouping only when it is a sequence or a binder. */
  private operand(expression: Expression, depth: number, context: OperandContext = "body"): void {
    if (needsGrouping(expression, context)) this.braced(expression, depth);
    else this.expression(expression, depth);
  }

  expression(expression: Expression, depth: number): void {
    this.node(expression, () => this.print(expression, depth));
  }

  private print(expression: Expression, depth: number): void {
    switch (expression.kind) {
      case "integer":
      case "char":
      case "variable":
      case "current":
      case "tuple":
      case "lambda":
      case "builtin":
        return this.atom(expression, depth);
      case "exists":
        this.write(`exists ${expression.name} `);
        return this.braced(expression.body, depth);
      case "var":
        this.write(`var ${expression.name} := `);
        this.operand(expression.value, depth);
        this.write(" ");
        return this.braced(expression.body, depth);
      case "set":
        this.write(`set ${expression.name} = `);
        return this.operand(expression.value, depth);
      case "sequence":
        this.expression(expression.first, depth);
        this.write(";");
        if (this.measuring) this.write(" ");
        else this.newline(depth);
        return this.expression(expression.second, depth);
      case "equal":
        this.atom(expression.left, depth);
        this.write(" = ");
        return this.operand(expression.right, depth, "equation");
      case "choice":
        return this.choice(expression, depth);
      case "one":
      case "all":
        this.write(`${expression.kind} `);
        return this.braced(expression.body, depth);
      case "check":
        this.write(`check<${expression.effect}> `);
        return this.braced(expression.body, depth);
      case "if":
        this.write("if ");
        this.condition(expression.condition, depth);
        this.write(" then ");
        this.braced(expression.thenBody, depth);
        this.write(" else ");
        return this.braced(expression.elseBody, depth);
      case "for":
        // A matched for (MFor) shows its argument and each round's item:
        // `x ⇝ for (c) w => { w ⇝ t }`.
        if (expression.input !== undefined) {
          this.atom(expression.input.argument, depth);
          this.write(" ⇝ ");
        }
        this.write("for ");
        this.condition(expression.condition, depth);
        this.write(expression.input === undefined ? " " : ` ${expression.input.item} => `);
        return this.braced(expression.body, depth);
      case "fail":
        return this.write("fail");
      case "arithmetic":
      case "compare":
        this.atom(expression.left, depth);
        this.write(` ${expression.operator} `);
        return this.atom(expression.right, depth);
      case "apply":
        return this.apply(expression, depth);
      case "ofType":
        // Essential Verse's assertion, as its rewriter prints it.
        this.atom(expression.value, depth);
        this.write(expression.effect === "succeeds" ? " |> " : ` |><${expression.effect}> `);
        return this.atom(expression.type, depth);
      case "ascription":
        // What a run does with it (TOfTypeVR); a caller's verification
        // skolemises it, which the trace says.
        return this.expression(expression.body, depth);
      default:
        return unreachable(expression);
    }
  }

  private condition(condition: Expression, depth: number): void {
    if (this.measuring || this.inline(condition)) {
      this.write("(");
      this.expression(condition, depth);
      this.write(")");
      return;
    }
    this.write("(");
    this.newline(depth + 1);
    this.expression(condition, depth + 1);
    this.newline(depth);
    this.write(")");
  }

  /** Alternatives on one line when short, otherwise one per line between `|` lines. */
  private choice(expression: Extract<Expression, { kind: "choice" }>, depth: number): void {
    if (this.measuring || this.inline(expression)) {
      this.write("(");
      this.operand(expression.left, depth, "alternative");
      this.write(" | ");
      this.operand(expression.right, depth, "alternative");
      this.write(")");
      return;
    }
    this.write("(");
    this.newline(depth + 1);
    this.operand(expression.left, depth + 1, "alternative");
    this.newline(depth);
    this.write("|");
    this.newline(depth + 1);
    this.operand(expression.right, depth + 1, "alternative");
    this.newline(depth);
    this.write(")");
  }

  /**
   * A core application is Verse's `f[x]`, which may fail or give several
   * results; `f(x)` is the check around it. A tuple argument other than a
   * singleton is written between the brackets: `f[]`, `f[a, b]`.
   */
  private apply(expression: Extract<Expression, { kind: "apply" }>, depth: number): void {
    const { callee, argument } = expression;
    this.atom(callee, depth);
    this.write("[");
    // A string argument is one value, printed as written: f["ab"].
    if (
      argument.kind === "tuple" &&
      argument.items.length !== 1 &&
      atomStringText(argument.items) === null
    ) {
      this.node(argument, () =>
        argument.items.forEach((item, index) => {
          if (index > 0) this.write(", ");
          this.atom(item, depth);
        }),
      );
    } else {
      this.atom(argument, depth);
    }
    this.write("]");
  }

  private atom(atom: Atom, depth: number): void {
    this.node(atom, () => {
      switch (atom.kind) {
        case "integer":
          return this.write(String(atom.value));
        case "char":
          return this.write(charText(atom.value));
        case "variable":
        case "builtin":
          return this.write(atom.name);
        case "current":
          // The step that resolves this name reads the var's reference.
          return this.write(`read[${atom.name}]`);
        case "tuple": {
          // A string literal is lowered to its characters; it is shown as written.
          const text = atomStringText(atom.items);
          if (text !== null) return this.write(text);
          this.write("(");
          atom.items.forEach((item, index) => {
            if (index > 0) this.write(", ");
            this.atom(item, depth);
          });
          return this.write(atom.items.length === 1 ? ",)" : ")");
        }
        case "lambda":
          // A count the parser defaulted is not written, as the source has none.
          const effects = atom.declared === undefined ? "" : effectsText(atom.declared);
          this.write(`(${parameterText(atom.parameter)}${effects} => `);
          this.operand(atom.body, depth);
          return this.write(")");
        default:
          return unreachable(atom);
      }
    });
  }
}

/**
 * A core pattern as a source parameter. A core name binds, while a bare name
 * in a source parameter is an occurrence, so each binder is written `x: any`,
 * as the authors' desugaring writes a lambda's binder: `(x: any) => e` is
 * the core `x => e`, and `((a: any, b: any), c: any)` a nested pattern.
 */
function parameterText(pattern: Pattern): string {
  return pattern.kind === "name" ? `(${binderText(pattern)})` : binderText(pattern);
}

function binderText(pattern: Pattern): string {
  if (pattern.kind === "name") return `${pattern.name}: any`;
  const items = pattern.items.map(binderText);
  return `(${items.join(", ")}${items.length === 1 ? "," : ""})`;
}

/**
 * Where an operand sits. A choice binds tighter than a comparison or an
 * equation, as in Verse, so those alternatives need grouping:
 * `{ x = 1 } | 2` is not `x = (1 | 2)`. A set's value extends through
 * choices, so a set alternative is grouped too. Equations chain to the
 * left, so one on an equation's right is grouped: `x = { y = 3 }`.
 */
type OperandContext = "body" | "alternative" | "equation";

function needsGrouping(expression: Expression, context: OperandContext): boolean {
  switch (expression.kind) {
    case "sequence":
    case "exists":
    case "var":
      return true;
    case "set":
      return context !== "body";
    case "equal":
      return context === "equation" || context === "alternative";
    case "compare":
      return context === "alternative";
    default:
      return false;
  }
}

/** Binders and sequences always get their own lines, so their scope is visible. */
function hasBlock(expression: Expression): boolean {
  switch (expression.kind) {
    case "exists":
    case "var":
    case "sequence":
    case "if":
    case "for":
      return true;
    case "integer":
    case "char":
    case "variable":
    case "current":
    case "builtin":
    case "fail":
      return false;
    case "tuple":
      return expression.items.some(hasBlock);
    case "lambda":
      return hasBlock(expression.body);
    case "set":
      return hasBlock(expression.value);
    case "one":
    case "all":
    case "check":
      return hasBlock(expression.body);
    case "equal":
      return hasBlock(expression.left) || hasBlock(expression.right);
    case "choice":
    case "arithmetic":
    case "compare":
      return hasBlock(expression.left) || hasBlock(expression.right);
    case "apply":
      return hasBlock(expression.callee) || hasBlock(expression.argument);
    case "ofType":
      return hasBlock(expression.value) || hasBlock(expression.type);
    case "ascription":
      return hasBlock(expression.body);
    default:
      return unreachable(expression);
  }
}
