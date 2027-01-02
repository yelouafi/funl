import { subexpressions } from "../../src/ast.ts";
import type { Expression } from "../../src/index.ts";

/** Whether a value of this program may be a character: if not, then no value of it is one. */
export const mentionsLetters = (program: Expression): boolean =>
  program.kind === "char" ||
  (program.kind === "builtin" && (program.name === "char" || program.name === "string")) ||
  subexpressions(program).some(mentionsLetters);
