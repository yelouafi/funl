import { keywords } from "../lexer.ts";
import type { SourceRange } from "../source.ts";

/** A stretch of the text to set apart, such as a diagnostic's culprit. */
export interface Mark extends SourceRange {
  readonly kind: string;
}

function Tokens({ text }: { readonly text: string }) {
  return text.split(/(\/\/[^\n]*|[A-Za-z_]\w*|\b\d+\b|\|)/g).map((token, index) => {
    const kind = token.startsWith("//")
      ? "comment"
      : keywords.has(token)
        ? "keyword"
        : token === "|"
          ? "choice"
          : /^\d+$/.test(token)
            ? "number"
            : null;
    return kind === null ? (
      token
    ) : (
      <span key={index} data-token={kind}>
        {token}
      </span>
    );
  });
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

/** funl source with its keywords, numbers and choices coloured, and marks as data-mark. */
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
  return pieces(text, marks).map((piece) =>
    offsets ? (
      <span
        key={piece.start}
        data-offset={piece.start}
        data-mark={piece.kinds.filter(Boolean).join(" ") || undefined}
      >
        <Tokens text={piece.text} />
      </span>
    ) : piece.kinds.length === 0 ? (
      <Tokens key={piece.start} text={piece.text} />
    ) : (
      <span key={piece.start} data-mark={piece.kinds.join(" ")}>
        <Tokens text={piece.text} />
      </span>
    ),
  );
}
