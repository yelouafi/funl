/** Run a compiled program, or write it as a module for other programs to use. See `compile.ts`. */
import { Script } from "node:vm";
import { charText, stringText } from "../../src/lexer.ts";
import type { Expression } from "../../src/index.ts";
import { compiled, noTuple, runtime, Uncompiled } from "./compile.ts";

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
    const message = error instanceof Error ? error.message : String(error);
    if (message === noTuple) return { uncompiled: "a call that waits for its argument" };
    return { stopped: message };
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
/** A single character. A string is a text, which is another value: the tuple of its characters. */
class Character {
  constructor(text) {
    if (typeof text !== "string" || [...text].length !== 1) throw new TypeError("This is no single character: " + String(text));
    this.text = text;
    Object.freeze(this);
  }
  toString() { return this.text; }
}
const char = (text) => new Character(text);
/** Integers may be numbers or bigints. */
const from = (x) => {
  if (x instanceof Character) return x.text;
  if (typeof x === "bigint") return x;
  if (Number.isSafeInteger(x)) return BigInt(x);
  if (typeof x === "string") return [...x];
  if (Array.isArray(x)) return x.map(from);
  throw new TypeError("This is no integer, character, text or list: " + String(x));
};
/** An answer, so that it can be given to the next function. */
const to = (x) => {
  if (isCharacter(x)) return char(x);
  if (!isTuple(x)) return x;
  return x.length > 0 && isText(x) ? x.join("") : x.map(to);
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
    return `const ${name}$ = (${names.join(", ")}) => ${isSingle ? `to(${call})` : `[...${call}].map(to)`};`;
  });
  // A module has one thing called so, and a function of the program goes first.
  const hasDefault = entries.some(({ name }) => name === "default");
  const exports = [
    "char",
    ...entries.map(({ name }) => `${name}$ as ${name}`),
    ...(hasDefault ? [] : ["first as default"]),
  ];
  return [
    "// Made from a proved program. Its functions take and give integers, as numbers or bigints, texts as",
    '// strings, single characters as char("a"), and arrays. The empty text is [], the empty array.',
    "// They give undefined if they reject something or have no answer, and an array of their answers if",
    "// they may have several.",
    runtime.trim(),
    conversion.trim(),
    body,
    // The functions may use values of the program.
    "const [first] = [...main()].slice(0, 1).map(to);",
    ...functions,
    `export { ${exports.join(", ")} };`,
    "",
  ].join("\n");
}
