import { builtinNames } from "./ast.ts";
import { ParseError } from "./source.ts";
import type { SourceRange } from "./source.ts";

export interface Token {
  readonly kind: "integer" | "identifier" | "symbol" | "keyword" | "eof";
  readonly text: string;
  readonly range: SourceRange;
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
