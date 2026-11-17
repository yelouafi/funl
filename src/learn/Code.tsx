import { SyntaxPieces, piecesBetween, syntaxPieces } from "../ui/syntax.tsx";
import type { SourceRange } from "../source.ts";

/** A stretch of the text to set apart, such as a diagnostic's culprit. */
export interface Mark extends SourceRange {
  readonly kind: string;
}

/**
 * The text cut at every boundary of the marks, each piece with the kinds of
 * the marks over it, innermost last. Pieces are in order and cover the text.
 */
export function pieces(
  text: string,
  marks: readonly Mark[],
): readonly { readonly start: number; readonly text: string; readonly kinds: readonly string[] }[] {
  const cuts = new Set<number>([0, text.length]);
  for (const mark of marks) {
    cuts.add(Math.max(0, Math.min(text.length, mark.start)));
    cuts.add(Math.max(0, Math.min(text.length, mark.end)));
  }
  const sorted = [...cuts].sort((a, b) => a - b);
  const found = [];
  for (let index = 0; index + 1 < sorted.length; index++) {
    const start = sorted[index] ?? 0;
    const end = sorted[index + 1] ?? start;
    if (start === end) continue;
    const kinds = marks
      .filter((mark) => mark.start <= start && end <= mark.end)
      .map((mark) => mark.kind);
    found.push({ start, text: text.slice(start, end), kinds });
  }
  return found;
}

/** funl source with its keywords, literals, choices and comments coloured, and marks as data-mark. */
export function Code({
  text,
  marks = [],
  offsets = false,
}: {
  readonly text: string;
  readonly marks?: readonly Mark[];
  /** Wrap every piece in a span carrying its offset, to find what the pointer is over. */
  readonly offsets?: boolean;
}) {
  // Colour the whole text, then cut it at the marks.
  const coloured = syntaxPieces(text);
  const within = (piece: { readonly start: number; readonly text: string }) =>
    piecesBetween(coloured, piece.start, piece.start + piece.text.length);
  return pieces(text, marks).map((piece) =>
    offsets ? (
      <span
        key={piece.start}
        data-offset={piece.start}
        data-mark={piece.kinds.filter(Boolean).join(" ") || undefined}
      >
        <SyntaxPieces pieces={within(piece)} />
      </span>
    ) : piece.kinds.length === 0 ? (
      <SyntaxPieces key={piece.start} pieces={within(piece)} />
    ) : (
      <span key={piece.start} data-mark={piece.kinds.join(" ")}>
        <SyntaxPieces pieces={within(piece)} />
      </span>
    ),
  );
}
