import { keywords } from "../lexer.ts";

/** How a stretch of funl source is coloured; plain text is left uncoloured. */
export type SyntaxKind = "keyword" | "number" | "literal" | "choice" | "comment" | "internal";

export interface SyntaxPiece {
  readonly text: string;
  readonly kind: SyntaxKind | null;
}

/**
 * Source as the user writes it, or the core view, which also prints names
 * the lowering made: `'1`, `x'`, `$f`. The lexer rejects those, so in source
 * a prime ends a name, as it does for the lexer (`x'a'` is `x` then `'a'`).
 */
export type SyntaxMode = "source" | "core";

/**
 * Colour by pattern rather than with the lexer: text being edited is often
 * not a whole program. Literals and comments come first, so that a name, a
 * number or `//` inside one is not taken apart; none spans lines.
 */
const stringOrComment = String.raw`"(?:[^"\\\r\n]|\\.)*"?|\/\/[^\r\n]*`;
const character = String.raw`'(?:\\.|[^\\\r\n])'`;
const patterns: Record<SyntaxMode, RegExp> = {
  source: new RegExp(String.raw`(${stringOrComment}|${character}|[A-Za-z_]\w*|\d+|\|)`, "gu"),
  // In core a quote after a name is its prime, not a character literal.
  core: new RegExp(
    String.raw`(${stringOrComment}|(?<![\w'])${character}|'?[A-Za-z_][\w']*|'\d+|\$\w+|\d+|\|)`,
    "gu",
  ),
};

function kindOf(token: string): SyntaxKind | null {
  if (keywords.has(token)) return "keyword";
  if (token === "|") return "choice";
  if (token.startsWith("//")) return "comment";
  if (/^\d+$/.test(token)) return "number";
  if (token.startsWith('"') || /^'(?:\\.|[^\\])'$/u.test(token)) return "literal";
  // Names the lowering made, in the core view, start with ' or $.
  if (/^['$]/.test(token)) return "internal";
  return null;
}

/** The text cut into coloured and plain pieces; the pieces join back to the text. */
export function syntaxPieces(text: string, mode: SyntaxMode = "source"): readonly SyntaxPiece[] {
  // split puts the matched tokens at odd indices and the text between at even.
  return text
    .split(patterns[mode])
    .map((token, index) => ({ text: token, kind: index % 2 === 1 ? kindOf(token) : null }))
    .filter((piece) => piece.text !== "");
}

/**
 * The pieces that fall within `from..to` of the text they were cut from, cut
 * at those bounds. Colouring the whole text first and cutting after keeps a
 * mark from changing how what follows it is coloured.
 */
export function piecesBetween(
  pieces: readonly SyntaxPiece[],
  from: number,
  to: number,
): readonly SyntaxPiece[] {
  const found: SyntaxPiece[] = [];
  let offset = 0;
  for (const piece of pieces) {
    const start = offset;
    offset += piece.text.length;
    const cut = piece.text.slice(Math.max(0, from - start), Math.max(0, to - start));
    if (cut !== "") found.push({ text: cut, kind: piece.kind });
  }
  return found;
}

/** Coloured pieces as text and token spans. */
export function SyntaxPieces({ pieces }: { readonly pieces: readonly SyntaxPiece[] }) {
  return pieces.map((piece, index) =>
    piece.kind === null ? (
      piece.text
    ) : (
      <span key={index} data-token={piece.kind}>
        {piece.text}
      </span>
    ),
  );
}

/** funl source with its keywords, literals, choices and comments coloured. */
export function Syntax({
  text,
  mode = "source",
}: {
  readonly text: string;
  readonly mode?: SyntaxMode;
}) {
  return <SyntaxPieces pieces={syntaxPieces(text, mode)} />;
}
