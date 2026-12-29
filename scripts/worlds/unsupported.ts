import type { SourceRange } from "../../src/source.ts";

/** Something the core language has no translation for. */
export class Unsupported extends Error {
  /** The smallest expression around it, if known. */
  at: SourceRange | undefined;
}
/** Say of whatever turns out to be unsupported that it is at this place. */
export function locating<Result>(at: SourceRange | undefined, make: () => Result): Result {
  try {
    return make();
  } catch (error) {
    if (error instanceof Unsupported) error.at ??= at;
    throw error;
  }
}
