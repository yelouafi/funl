import { builtinNames } from "./ast.ts";
import type { Atom } from "./ast.ts";
import { ParseError } from "./source.ts";
import type { SourceRange } from "./source.ts";

export interface Token {
  readonly kind: "integer" | "char" | "string" | "identifier" | "symbol" | "keyword" | "eof";
  /**
   * The token as written. A char or string token keeps its quotes, so its
   * text never equals a symbol such as "}"; literalCodePoints decodes it.
   */
  readonly text: string;
  readonly range: SourceRange;
}

/**
 * The escapes of the authors' parser (CharEsc): `\r`, `\n` and `\t`, and a
 * backslash before any of its specials, which stands for that character.
 * Both char and string literals take them. Any other backslash is an error,
 * as there: their pCharEsc consumes the backslash and then fails, and
 * Parsec does not backtrack over it. In a string, `{` must be escaped:
 * Verse writes interpolation `"a{e}b"` there, which funl does not support.
 */
const escapes: ReadonlyMap<string, string> = new Map([
  ["r", "\r"],
  ["n", "\n"],
  ["t", "\t"],
  ...["'", '"', "\\", "{", "}", "#", "<", ">", "&", "~"].map((special): [string, string] => [
    special,
    special,
  ]),
]);

/**
 * Scans a char (quote `'`) or string (quote `"`) literal starting at offset,
 * whose character there is the quote. Returns its code points and where it
 * ends, past the closing quote, or throws a ParseError. As in the authors'
 * parser (pPrintable) a literal holds printable characters only: a tab, or
 * anything but a C0 control or DEL, so a raw newline ends no literal but is
 * an error. Their pPrintable also rejects `<#` and `#>`, the marks of block
 * comments, which funl does not have (docs/departures.md).
 */
function scanQuoted(
  source: string,
  offset: number,
  quote: "'" | '"',
): { readonly codePoints: readonly string[]; readonly end: number } {
  const what = quote === "'" ? "character literal" : "string literal";
  const codePoints: string[] = [];
  let at = offset + 1;
  const fail = (message: string, start: number, end: number): never => {
    throw new ParseError(message, source, { start, end });
  };
  for (;;) {
    const point = source.codePointAt(at);
    if (point === undefined) return fail(`Unterminated ${what}.`, offset, at);
    const character = String.fromCodePoint(point);
    const width = character.length;
    if (character === "\n" || character === "\r") {
      return fail(`Unterminated ${what}: a literal cannot span lines (write \\n).`, offset, at);
    }
    if (quote === "'" && codePoints.length === 1) {
      if (character === "'") return { codePoints, end: at + 1 };
      return fail("A character literal holds exactly one character.", offset, at + width);
    }
    if (quote === '"' && character === '"') return { codePoints, end: at + 1 };
    if ((point < 0x20 && character !== "\t") || point === 0x7f) {
      return fail(`A ${what} cannot hold a control character.`, at, at + width);
    }
    if (character === "\\") {
      const escaped = source.codePointAt(at + 1);
      const next = escaped === undefined ? undefined : String.fromCodePoint(escaped);
      const meaning = next === undefined ? undefined : escapes.get(next);
      if (next === undefined || meaning === undefined) {
        const shown = next === undefined || next === "\n" ? "" : next;
        return fail(
          `Unknown escape \\${shown}: write \\r, \\n, \\t, or a backslash before one of ' " \\ { } # < > & ~.`,
          at,
          at + 1 + (next?.length ?? 0),
        );
      }
      codePoints.push(meaning);
      at += 1 + (next?.length ?? 0);
      continue;
    }
    // An unescaped { starts Verse's interpolation, "a{e}b", which funl does
    // not support. A } alone is a character, as the authors' pStringChar
    // reads it.
    if (quote === '"' && character === "{") {
      return fail("String interpolation is not supported: write \\{ for a literal {.", at, at + 1);
    }
    // As in the authors' pCharLit, any printable character may stand
    // between the quotes, the quote itself too: ''' is the quote character.
    // Two quotes with nothing between are no literal.
    if (quote === "'" && character === "'" && source[at + 1] !== "'") {
      return fail(
        "A character literal holds exactly one character (write \\' or ''' for a quote).",
        offset,
        at + 1,
      );
    }
    codePoints.push(character);
    at += width;
  }
}

/** The code points a char or string token stands for, its escapes decoded. */
export function literalCodePoints(token: Token): readonly string[] {
  const quote = token.kind === "char" ? "'" : '"';
  return scanQuoted(token.text, 0, quote).codePoints;
}

/** A character as funl writes it, `'a'`, escaped so that it parses back. */
export function charText(value: string): string {
  return `'${escapeCharacter(value, "'")}'`;
}

/** A string, a tuple of characters, as funl writes it: `"ab"`. */
export function stringText(characters: readonly string[]): string {
  return `"${characters.map((character) => escapeCharacter(character, '"')).join("")}"`;
}

function escapeCharacter(character: string, quote: "'" | '"'): string {
  switch (character) {
    case "\\":
      return "\\\\";
    case "\n":
      return "\\n";
    case "\r":
      return "\\r";
    case "\t":
      return "\\t";
    case quote:
      return `\\${quote}`;
    case "{":
    case "}":
      return quote === '"' ? `\\${character}` : character;
    default:
      return character;
  }
}

export const keywords: ReadonlySet<string> = new Set([
  "exists",
  "fail",
  "all",
  "one",
  "if",
  "for",
  "then",
  "else",
  "var",
  "set",
  "check",
  "type",
  "where",
  // The wildcard, a term that matches anything (Essential Verse's MWild).
  "_",
  // Built-in functions: values, but reserved so a program cannot rebind them.
  ...builtinNames,
]);

export function tokenize(source: string): readonly Token[] {
  const tokens: Token[] = [];
  let offset = 0;
  while (offset < source.length) {
    const rest = source.slice(offset);
    const ignored = /^(?:\s+|\/\/[^\r\n]*)/.exec(rest)?.[0];
    if (ignored !== undefined) {
      offset += ignored.length;
      continue;
    }
    const first = rest[0];
    if (first === "'" || first === '"') {
      const { end } = scanQuoted(source, offset, first);
      tokens.push({
        kind: first === "'" ? "char" : "string",
        text: source.slice(offset, end),
        range: { start: offset, end },
      });
      offset = end;
      continue;
    }
    const integer = /^\d+/.exec(rest)?.[0];
    const identifier = /^[A-Za-z_][A-Za-z_0-9]*/.exec(rest)?.[0];
    // `>=>` is `>` then `=>`, as in `(x)<decides>=> x`; nothing else continues `>=` with `>`.
    const symbol = /^(?::=|=>|<=|>(?==>)|>=|[(){}[\],;|=+*<>:-])/.exec(rest)?.[0];
    const text = integer ?? identifier ?? symbol;
    if (text === undefined) {
      throw new ParseError(`Unexpected character ${JSON.stringify(rest[0])}.`, source, {
        start: offset,
        end: offset + 1,
      });
    }
    tokens.push({
      kind:
        integer !== undefined
          ? "integer"
          : identifier !== undefined
            ? keywords.has(text)
              ? "keyword"
              : "identifier"
            : "symbol",
      text,
      range: { start: offset, end: offset + text.length },
    });
    offset += text.length;
  }
  tokens.push({ kind: "eof", text: "", range: { start: offset, end: offset } });
  return tokens;
}

/**
 * A tuple of character atoms as the string literal it was parsed from,
 * `"ab"`; null for any other items, and for (), which is shown as ().
 */
export function atomStringText(items: readonly Atom[]): string | null {
  if (items.length === 0) return null;
  const characters: string[] = [];
  for (const item of items) {
    if (item.kind !== "char") return null;
    characters.push(item.value);
  }
  return stringText(characters);
}
