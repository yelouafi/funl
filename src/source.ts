/** Half-open UTF-16 offsets into the original source, compatible with String.slice. */
export interface SourceRange {
  readonly start: number;
  readonly end: number;
}

/**
 * A program that names a variable no binder binds, found before it runs.
 * The range is the name's, when the program came from source.
 */
export class ScopeError extends Error {
  readonly range: SourceRange | null;

  constructor(message: string, range: SourceRange | null) {
    super(message);
    this.name = "ScopeError";
    this.range = range;
  }
}

export class ParseError extends SyntaxError {
  readonly range: SourceRange;
  readonly line: number;
  readonly column: number;

  constructor(message: string, source: string, range: SourceRange) {
    const lines = source.slice(0, range.start).split(/\r\n|\r|\n/);
    const line = lines.length;
    const column = (lines.at(-1)?.length ?? 0) + 1;
    super(`${message} (${line}:${column})`);
    this.name = "ParseError";
    this.range = range;
    this.line = line;
    this.column = column;
  }
}
