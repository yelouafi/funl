import { describe, expect, it } from "vite-plus/test";
import { piecesBetween, syntaxPieces } from "./syntax.tsx";
import type { SyntaxMode } from "./syntax.tsx";

const kinds = (text: string, mode: SyntaxMode = "source") =>
  syntaxPieces(text, mode).flatMap((piece) =>
    piece.kind === null ? [] : [[piece.text, piece.kind]],
  );

describe("syntax colouring", () => {
  it("cuts the text into pieces that join back to it", () => {
    const text = "x := 1 | 2; // pick\nf(\"a|b\", 'c')";
    expect(
      syntaxPieces(text)
        .map((piece) => piece.text)
        .join(""),
    ).toBe(text);
  });

  it("colours keywords, numbers, choices, literals and comments", () => {
    expect(kinds('exists x; x = 1 | 2; s := "if | 3" // then 4')).toEqual([
      ["exists", "keyword"],
      ["1", "number"],
      ["|", "choice"],
      ["2", "number"],
      ['"if | 3"', "literal"],
      ["// then 4", "comment"],
    ]);
  });

  it("tells a character literal from a name's prime", () => {
    expect(kinds("c := 'a'; x' := 1")).toEqual([
      ["'a'", "literal"],
      ["1", "number"],
    ]);
    expect(kinds("'1 = $f; x' = 1", "core")).toEqual([
      ["'1", "internal"],
      ["$f", "internal"],
      ["1", "number"],
    ]);
  });

  it("reads source as the lexer does: a prime ends a name, and core names stay plain", () => {
    // The lexer reads `if` then the character 'a'.
    expect(kinds("if'a'")).toEqual([
      ["if", "keyword"],
      ["'a'", "literal"],
    ]);
    expect(kinds("'1 = $f")).toEqual([["1", "number"]]);
  });

  it("keeps a literal or a comment to its line", () => {
    const escaped = String.raw`c := '\n'`;
    expect(kinds(escaped)).toEqual([[escaped.slice(5), "literal"]]);
    // A raw newline ends a character literal, as the lexer says.
    expect(kinds("c := '\n'")).toEqual([]);
    expect(kinds("// a\rb := 1")).toEqual([
      ["// a", "comment"],
      ["1", "number"],
    ]);
  });

  it("colours text cut at a mark as it colours the whole", () => {
    const text = 'x := "ab\\qcd"; y := 1 | 2';
    const pieces = syntaxPieces(text);
    const after = piecesBetween(pieces, 10, text.length);
    expect(after.map((piece) => piece.text).join("")).toBe(text.slice(10));
    expect(after.filter((piece) => piece.kind === "choice")).toHaveLength(1);
  });

  it("keeps an unclosed string to its line while it is typed", () => {
    expect(kinds('s := "ab\n1')).toEqual([
      ['"ab', "literal"],
      ["1", "number"],
    ]);
  });
});
