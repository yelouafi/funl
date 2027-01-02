/** Run a compiled program, or write it as a module for other programs to use. See `compile.ts`. */
import { Script } from "node:vm";
import { charText, stringText } from "../../src/lexer.ts";
import type { Expression } from "../../src/index.ts";
import { compiled, runtime, Uncompiled } from "./compile.ts";

const isList = (value: unknown): value is readonly unknown[] => Array.isArray(value);
const isCharacter = (value: unknown): value is string => typeof value === "string";
/** A value as the Machine writes it. */
function textOf(value: unknown): string {
  if (isCharacter(value)) return charText(value);
  if (!isList(value)) return typeof value === "function" ? "<function>" : String(value);
  if (value.length > 0 && value.every(isCharacter)) return stringText([...value]);
  return value.length === 1 ? `(${textOf(value[0])},)` : `(${value.map(textOf).join(", ")})`;
}

export type JavaScriptRun =
  | { readonly answers: readonly string[] }
  | { readonly stopped: string }
  /** It can't be compiled, and this is why. */
  | { readonly uncompiled: string };
/** All answers of a proved program without its tests. */
export function runAsJavaScript(
  program: Expression,
  proved: ReadonlySet<string>,
  time: number,
): JavaScriptRun {
  try {
    const { body } = compiled(program, proved);
    const script = new Script(
      `"use strict"; (() => { ${runtime}\n${body}\nreturn [...main()]; })()`,
    );
    const answers: unknown = script.runInThisContext({ timeout: time });
    return { answers: isList(answers) ? answers.map(textOf) : [] };
  } catch (error) {
    if (error instanceof Uncompiled) return { uncompiled: error.message };
    // The Machine has no such limit.
    if (error instanceof RangeError) return { uncompiled: "calls that are nested this deep" };
    return { stopped: error instanceof Error ? error.message : String(error) };
  }
}

/** A function for other programs: its name, the version that tests what it is given, and its parameters. */
export interface Entry {
  readonly name: string;
  readonly version: string;
  readonly arity: number;
  readonly isSingle: boolean;
}
const conversion = `
/** Integers may be numbers or bigints, and a string is the tuple of its characters. */
const from = (x) => {
  if (typeof x === "bigint") return x;
  if (Number.isSafeInteger(x)) return BigInt(x);
  if (typeof x === "string") return [...x];
  if (Array.isArray(x)) return x.map(from);
  throw new TypeError("This is no integer, text or list: " + String(x));
};`;
/**
 * A module with these functions. They test what they are given, as nothing is proved of their
 * callers, and give \`undefined\` if they reject that or have no answer.
 */
export function moduleOf(
  program: Expression,
  proved: ReadonlySet<string>,
  entries: readonly Entry[],
): string {
  const { body, exported } = compiled(
    program,
    proved,
    entries.map(({ version }) => version),
  );
  const functions = entries.map(({ name, version, arity, isSingle }) => {
    const names = Array.from({ length: arity }, (_, at) => `x${at}`);
    const given = arity === 1 ? "from(x0)" : `from([${names.join(", ")}])`;
    const call = `${exported.get(version) ?? ""}(${given})`;
    return `const ${name}$ = (${names.join(", ")}) => ${isSingle ? call : `[...${call}]`};`;
  });
  return [
    "// Made from a proved program. Its functions take numbers, bigints, strings and arrays, and give",
    "// bigints, arrays and characters. What is undefined was rejected, or has no answer.",
    runtime.trim(),
    conversion.trim(),
    body,
    // The functions may use values of the program.
    "const [first] = main();",
    ...functions,
    `export { ${[...entries.map(({ name }) => `${name}$ as ${name}`), "first as default"].join(", ")} };`,
    "",
  ].join("\n");
}
