import { validateScope } from "../ast.ts";
import { printCore } from "../coreView.ts";
import { infer } from "../infer.ts";
import { parse } from "../parser.ts";
import { ParseError, ScopeError } from "../source.ts";
import type { SourceRange } from "../source.ts";

/** Why a source cannot run, found before any machine starts. */
export interface SourceProblem {
  readonly message: string;
  readonly range: SourceRange | null;
}

/**
 * Whether a source parses and binds every name it uses, as the machine
 * checks before it runs, and whether the views the debugger draws of it can
 * be drawn: a program nested too deeply overflows the stack there. Every
 * program the debugger shows passes this first, whether typed, saved or
 * linked; one that does not stays in the editor.
 */
export function checkSource(source: string): SourceProblem | null {
  try {
    const program = parse(source);
    validateScope(program);
    printCore(program);
    infer(program);
    return null;
  } catch (error) {
    return {
      message:
        error instanceof RangeError
          ? "The program is too large to show."
          : error instanceof Error
            ? error.message
            : "The program could not be read.",
      range: error instanceof ParseError || error instanceof ScopeError ? error.range : null,
    };
  }
}
