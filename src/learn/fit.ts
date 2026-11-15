/*
 * Fitting a snippet to the width it is shown in, as a pretty-printer would
 * (Wadler's "prettier printer", the algorithm behind prettier): a long line
 * breaks at the places that show its structure, not wherever the width ends.
 *
 * The printer works on the lexer's tokens, not on the parser's tree: the
 * parser rewrites the program as it reads it, so its tree is no longer what
 * was written. Only the spacing between tokens changes, so the program means
 * the same, and `fitToWidth` checks that the tokens did not change.
 *
 * A line that fits is kept as written, with its spacing. A line that does not
 * is laid out again, starting at its own indentation:
 * - a bracket is a group: `{ a; b }` breaks after `{`, after each `;` and
 *   before `}`; `(a, b)` and `[a, b]` likewise at `,` and `;`;
 * - inside one item, it breaks after `=>` (or the `:=` of a definition
 *   `f(p): t := e`), then after `|`, then before `then` and `else`, each
 *   indented by 2.
 * A group stays on one line when it fits, and the outermost group breaks
 * first. A line that holds a comment is kept as written.
 */
import { tokenize } from "../lexer.ts";
import type { Token } from "../lexer.ts";

const INDENT = 2;

type Doc =
  | { readonly kind: "text"; readonly text: string }
  /** A space (or nothing) on one line, a new line when its group breaks. */
  | { readonly kind: "line"; readonly flat: string }
  | { readonly kind: "nest"; readonly doc: Doc }
  | { readonly kind: "group"; readonly doc: Doc }
  | { readonly kind: "concat"; readonly docs: readonly Doc[] };

const text = (value: string): Doc => ({ kind: "text", text: value });
const line = (flat: string): Doc => ({ kind: "line", flat });
const nest = (doc: Doc): Doc => ({ kind: "nest", doc });
const group = (doc: Doc): Doc => ({ kind: "group", doc });
const concat = (...docs: Doc[]): Doc => ({ kind: "concat", docs });

/** A token, or a bracket with what it holds, matched within one line. */
type Node =
  | { readonly kind: "token"; readonly token: Token }
  | {
      readonly kind: "bracket";
      readonly open: Token;
      readonly items: readonly Node[];
      readonly close: Token;
    };

const closers: Readonly<Record<string, string>> = { "(": ")", "[": "]", "{": "}" };

/**
 * The source laid out for `width` columns. A statement whose lines all fit
 * is unchanged; one that doesn't is laid out again from its tokens, at its
 * own indentation. The source is returned as is when it does not lex, or
 * when laying it out would change its tokens.
 */
export function fitToWidth(source: string, width: number): string {
  const lines = source.split("\n");
  if (lines.every((written) => written.length <= width)) return source;
  let tokens: readonly Token[];
  try {
    tokens = tokenize(source).filter((token) => token.kind !== "eof");
  } catch {
    return source;
  }
  let fitted = "";
  let done = 0;
  for (const unit of statements(source, tokens)) {
    const start = unit[0]?.range.start;
    const end = unit.at(-1)?.range.end;
    if (start === undefined || end === undefined) continue;
    fitted += source.slice(done, start);
    const from = source.lastIndexOf("\n", start - 1) + 1;
    const to = source.indexOf("\n", end);
    const span = source.slice(from, to < 0 ? source.length : to);
    const fits = span.split("\n").every((written) => written.length <= width);
    const indent = start - from;
    fitted +=
      fits || span.includes("//")
        ? source.slice(start, end)
        : print(sequenceDoc(source, nodesOf(unit), width - indent), width, indent);
    done = end;
  }
  fitted += source.slice(done);
  return sameTokens(source, fitted) ? fitted : source;
}

/**
 * The tokens cut into statements, after each `;` outside brackets. Statements
 * that share a line are kept together, since the line is what must fit.
 */
function statements(source: string, tokens: readonly Token[]): Token[][] {
  const units: Token[][] = [[]];
  let depth = 0;
  for (const token of tokens) {
    units.at(-1)?.push(token);
    if (token.text in closers) depth += 1;
    else if (Object.values(closers).includes(token.text)) depth = Math.max(0, depth - 1);
    else if (token.text === ";" && depth === 0) units.push([]);
  }
  const lineOf = (offset: number) => source.slice(0, offset).split("\n").length;
  const merged: Token[][] = [];
  for (const unit of units) {
    const previous = merged.at(-1);
    const before = previous?.at(-1);
    const head = unit[0];
    if (head === undefined) continue;
    if (
      previous !== undefined &&
      before !== undefined &&
      lineOf(before.range.end) === lineOf(head.range.start)
    ) {
      previous.push(...unit);
    } else {
      merged.push(unit);
    }
  }
  return merged;
}

function sameTokens(left: string, right: string): boolean {
  try {
    const texts = (source: string) => tokenize(source).map((token) => token.text);
    const [a, b] = [texts(left), texts(right)];
    return a.length === b.length && a.every((value, index) => value === b[index]);
  } catch {
    return false;
  }
}

/** The line's tokens with each matched bracket as one node; an unmatched one stays a token. */
function nodesOf(tokens: readonly Token[]): Node[] {
  const top: Node[] = [];
  const open: { readonly token: Token; readonly items: Node[] }[] = [];
  const current = () => open.at(-1)?.items ?? top;
  for (const token of tokens) {
    if (token.text in closers) {
      open.push({ token, items: [] });
      continue;
    }
    const frame = open.at(-1);
    if (frame !== undefined && closers[frame.token.text] === token.text) {
      open.pop();
      current().push({ kind: "bracket", open: frame.token, items: frame.items, close: token });
      continue;
    }
    current().push({ kind: "token", token });
  }
  // A bracket closed on a later line is plain text here.
  while (open.length > 0) {
    const frame = open.pop();
    if (frame === undefined) break;
    current().push({ kind: "token", token: frame.token }, ...frame.items);
  }
  return top;
}

const first = (node: Node): Token => (node.kind === "token" ? node.token : node.open);
const last = (node: Node): Token => (node.kind === "token" ? node.token : node.close);
/** The spacing between 2 tokens; a line break there becomes one space, as it's laid out again. */
const gap = (written: string, before: Token, after: Token) => {
  const between = written.slice(before.range.end, after.range.start);
  return between.includes("\n") ? " " : between;
};
const isToken = (node: Node | undefined, ...texts: string[]) =>
  node?.kind === "token" && texts.includes(node.token.text);

/**
 * The nodes of one level, split into items at `;` and `,` (each keeps its
 * separator), joined by lines that break together. `room` is the width an
 * item has, where it is known (a line's own items); inside a bracket the
 * items break with the bracket, and their room is not known.
 */
function sequenceDoc(written: string, nodes: readonly Node[], room: number | null): Doc {
  const items: Node[][] = [[]];
  // The names of `exists a, b { … }` are one item, up to the block.
  let binding = false;
  for (const node of nodes) {
    const item = items.at(-1);
    item?.push(node);
    if (isToken(node, "exists")) binding = true;
    if (node.kind === "bracket") binding = false;
    if (isToken(node, ";") || (isToken(node, ",") && !binding)) {
      items.push([]);
      binding = false;
    }
  }
  const filled = items.filter((item) => item.length > 0);
  const docs: Doc[] = [];
  filled.forEach((item, index) => {
    const previous = filled[index - 1];
    const before = previous?.at(-1);
    const start = item[0];
    if (before !== undefined && start !== undefined) {
      docs.push(line(gap(written, last(before), first(start))));
    }
    docs.push(itemDoc(written, item, room));
  });
  return room === null ? concat(...docs) : group(concat(...docs));
}

/** The nodes on one line, as written but for line breaks. */
function flatText(written: string, nodes: readonly Node[]): string {
  return nodes
    .map((node, index) => {
      const before = nodes[index - 1];
      const space = before === undefined ? "" : gap(written, last(before), first(node));
      if (node.kind === "token") return space + node.token.text;
      const head = node.items[0];
      const tail = node.items.at(-1);
      const inside =
        head === undefined || tail === undefined
          ? gap(written, node.open, node.close)
          : gap(written, node.open, first(head)) +
            flatText(written, node.items) +
            gap(written, last(tail), node.close);
      return space + node.open.text + inside + node.close.text;
    })
    .join("");
}

/**
 * One item: a definition whose function head can't fit breaks after `:=`;
 * then it splits after `=>` (unless the body is a block), or after the `:=`
 * of a function definition `f(p): t := e`, then after `|`, then before
 * `then` and `else`.
 */
function itemDoc(written: string, nodes: readonly Node[], room: number | null): Doc {
  const define = nodes.findIndex((node) => isToken(node, ":="));
  const [name, group] = nodes;
  // Verse's definition form: a name, then its parameter's brackets.
  const definesFunction =
    define > 1 &&
    name?.kind === "token" &&
    name.token.kind === "identifier" &&
    group?.kind === "bracket" &&
    group.open.text === "(";
  const writtenArrow = nodes.findIndex((node) => isToken(node, "=>"));
  const arrow =
    definesFunction && (writtenArrow < 0 || writtenArrow > define) ? define : writtenArrow;
  if (room !== null && define >= 0 && arrow > define) {
    if (flatText(written, nodes.slice(0, arrow + 1)).length > room) {
      return split(written, [nodes.slice(0, define + 1), nodes.slice(define + 1)], (part) =>
        part[0] === nodes[0] ? plain(written, part) : itemDoc(written, part, room - INDENT),
      );
    }
  }
  // A body that is a block stays after `=>`, and the block breaks instead.
  const body = nodes.slice(arrow + 1).filter((node) => !isToken(node, ";", ","));
  const block = body.length === 1 && body[0]?.kind === "bracket" && body[0].open.text === "{";
  if (arrow >= 0 && arrow < nodes.length - 1 && !block) {
    return split(written, [nodes.slice(0, arrow + 1), nodes.slice(arrow + 1)], (part) =>
      part[0] === nodes[0] ? plain(written, part) : itemDoc(written, part, null),
    );
  }
  const bars = cut(nodes, (_node, index) => isToken(nodes[index - 1], "|"));
  if (bars.length > 1) return split(written, bars, (part) => plain(written, part));
  const branches = cut(nodes, (node) => isToken(node, "then", "else"));
  if (branches.length > 1) return split(written, branches, (part) => plain(written, part));
  return plain(written, nodes);
}

/** The nodes cut before each one that `starts` a new part. */
function cut(
  nodes: readonly Node[],
  starts: (node: Node | undefined, index: number) => boolean,
): Node[][] {
  const parts: Node[][] = [];
  nodes.forEach((node, index) => {
    if (index === 0 || !starts(node, index)) {
      if (parts.length === 0) parts.push([]);
      parts.at(-1)?.push(node);
    } else {
      parts.push([node]);
    }
  });
  return parts;
}

/** The first part, then the others indented, each after a line that breaks with the rest. */
function split(written: string, parts: readonly Node[][], each: (part: Node[]) => Doc): Doc {
  const [head, ...tail] = parts;
  if (head === undefined) return text("");
  const docs: Doc[] = [];
  let previous = head;
  for (const part of tail) {
    const before = previous.at(-1);
    const start = part[0];
    if (before !== undefined && start !== undefined) {
      docs.push(line(gap(written, last(before), first(start))));
    }
    docs.push(each(part));
    previous = part;
  }
  return group(concat(each(head), nest(concat(...docs))));
}

/** Nodes as written, with each bracket a group of its own. */
function plain(written: string, nodes: readonly Node[]): Doc {
  return concat(
    ...nodes.flatMap((node, index) => {
      const before = nodes[index - 1];
      const space = before === undefined ? [] : [text(gap(written, last(before), first(node)))];
      return [...space, nodeDoc(written, node)];
    }),
  );
}

function nodeDoc(written: string, node: Node): Doc {
  if (node.kind === "token") return text(node.token.text);
  const { open, items, close } = node;
  const head = items[0];
  const tail = items.at(-1);
  if (head === undefined || tail === undefined) {
    return text(open.text + gap(written, open, close) + close.text);
  }
  return group(
    concat(
      text(open.text),
      nest(concat(line(gap(written, open, first(head))), sequenceDoc(written, items, null))),
      line(gap(written, last(tail), close)),
      text(close.text),
    ),
  );
}

type Mode = "flat" | "break";
interface Command {
  readonly indent: number;
  readonly mode: Mode;
  readonly doc: Doc;
}

/** Wadler's layout: a group is flat when it and what follows it up to the next break fit. */
function print(doc: Doc, width: number, indent: number): string {
  let out = "";
  let column = indent;
  const stack: Command[] = [{ indent, mode: "break", doc }];
  for (let command = stack.pop(); command !== undefined; command = stack.pop()) {
    const { indent: at, mode, doc: current } = command;
    switch (current.kind) {
      case "text":
        out += current.text;
        column += current.text.length;
        break;
      case "concat":
        for (let index = current.docs.length - 1; index >= 0; index--) {
          const part = current.docs[index];
          if (part !== undefined) stack.push({ indent: at, mode, doc: part });
        }
        break;
      case "nest":
        stack.push({ indent: at + INDENT, mode, doc: current.doc });
        break;
      case "line":
        if (mode === "flat") {
          out += current.flat;
          column += current.flat.length;
        } else {
          out = out.trimEnd() + "\n" + " ".repeat(at);
          column = at;
        }
        break;
      case "group": {
        const flat: Command = { indent: at, mode: "flat", doc: current.doc };
        stack.push(fits(width - column, flat, stack) ? flat : { ...flat, mode: "break" });
        break;
      }
    }
  }
  return out;
}

function fits(remaining: number, next: Command, rest: readonly Command[]): boolean {
  const todo: Command[] = [next];
  let restIndex = rest.length;
  let left = remaining;
  while (left >= 0) {
    let command = todo.pop();
    if (command === undefined) {
      if (restIndex === 0) return true;
      restIndex -= 1;
      command = rest[restIndex];
      if (command === undefined) return true;
    }
    const { mode, doc } = command;
    switch (doc.kind) {
      case "text":
        left -= doc.text.length;
        break;
      case "concat":
        for (let index = doc.docs.length - 1; index >= 0; index--) {
          const part = doc.docs[index];
          if (part !== undefined) todo.push({ ...command, doc: part });
        }
        break;
      case "nest":
      case "group":
        todo.push({ ...command, doc: doc.doc });
        break;
      case "line":
        if (mode === "break") return true;
        left -= doc.flat.length;
        break;
    }
  }
  return false;
}
