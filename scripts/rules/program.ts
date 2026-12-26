// A funl program with promises, as Coq definitions, and its Machine runs.
import assert from "node:assert/strict";
import { Machine, parse } from "../../src/index.ts";
import { toCoq, translate } from "./translate.ts";

export type Data = number | readonly number[];
export interface Program {
  readonly source: string;
  /**
   * One line per definition, oldest first: its name, then its directions.
   * "+tuple -tuple by 0 succeeds" takes a tuple and gives one, recurses on
   * argument 0 and has one answer. "-tuple<" is shorter than the measure.
   * The last place of a function is its result. A relation has none.
   */
  readonly promises: Readonly<Record<string, readonly string[]>>;
}
interface Place {
  readonly input: boolean;
  readonly kind: "tuple" | "number";
  readonly shorter: boolean;
}

function placesOf(direction: string): Place[] {
  return [...direction.matchAll(/([+-])(tuple|number)(<?)/g)].map((match) => ({
    input: match[1] === "+",
    kind: match[2] === "tuple" ? "tuple" : "number",
    shorter: match[3] === "<",
  }));
}

function promiseText(direction: string): string {
  const places = placesOf(direction).map(({ input, kind, shorter }) => {
    const sort = kind === "tuple" ? "Tuple" : "Number";
    return input ? `In_ ${sort}` : `Out (Info ${sort} Any ${shorter ? "(Some 1)" : "None"})`;
  });
  const measure = /by (\d+)/.exec(direction)?.[1];
  const effect = /(succeeds|decides|iterates)$/.exec(direction)?.[1];
  if (effect === undefined) throw new Error(`No effect in "${direction}"`);
  const constructor = effect.charAt(0).toUpperCase() + effect.slice(1);
  const by = measure === undefined ? "None" : `(Some ${measure})`;
  return `Promise [${places.join(";")}] ${by} ${constructor}`;
}

/** Parameter counts in funl. A relation promises as many places as it has. */
function relationsOf(program: Program): Set<string> {
  const names = new Set<string>();
  for (const [name, directions] of Object.entries(program.promises)) {
    const parameters = new RegExp(`(?:^|[;\\s])${name}\\(([^)]*)\\)`).exec(program.source)?.[1];
    if (parameters === undefined) throw new Error(`No definition of ${name}`);
    const width = placesOf(directions[0] ?? "").length;
    if (parameters.split(",").length === width) names.add(name);
  }
  return names;
}

/** Coq definitions named after the program, and the library, newest first. */
export function coqProgram(program: Program, prefix: string) {
  const definitions = translate(`${program.source}\n0`, relationsOf(program));
  const names: string[] = [];
  const lines = definitions.map((definition) => {
    const promises = (program.promises[definition.name] ?? []).map(promiseText);
    const text = `Definition ${prefix}_${definition.name} := Rel [${promises.join("; ")}]\n  (${toCoq(definition, names)}).`;
    names.push(definition.name);
    return text;
  });
  assert.deepEqual(names, Object.keys(program.promises));
  return {
    lines,
    library: `[${names
      .map((name) => `${prefix}_${name}`)
      .reverse()
      .join(";")}]`,
  };
}

export const nested = (data: Data): string =>
  typeof data === "number"
    ? String(data)
    : data.reduceRight<string>((rest, item) => `(${item}, ${rest})`, "()");
export const coqValue = (data: Data): string =>
  typeof data === "number" ? `Some (Num ${data})` : `Some (Tup [${data.join(";")}])`;

/** The items of a printed tuple, at its top level. */
function items(text: string): string[] {
  assert.ok(text.startsWith("(") && text.endsWith(")"), text);
  const found: string[] = [];
  let depth = 0;
  let start = 1;
  for (let at = 1; at < text.length; at++) {
    const character = text[at];
    if (character === "(") depth++;
    if ((character === "," && depth === 0) || at === text.length - 1) {
      if (at > start) found.push(text.slice(start, at).trim());
      start = at + 1;
    } else if (character === ")") depth--;
  }
  return found;
}
function read(text: string): Data {
  if (/^\d+$/.test(text)) return Number(text);
  const list: number[] = [];
  for (let rest = text; rest !== "()";) {
    const [head, tail] = items(rest);
    assert.ok(head !== undefined && tail !== undefined && /^\d+$/.test(head), text);
    list.push(Number(head));
    rest = tail;
  }
  return list;
}

export interface MachineRun {
  readonly status: string;
  /** Every place of every answer, in order. Empty unless the run completed. */
  readonly rows: readonly (readonly Data[])[];
}
/** Call the last definition of the program. An undefined place is unknown. */
export function machineRun(
  program: Program,
  given: readonly (Data | undefined)[],
  steps = 400_000,
): MachineRun {
  const name = Object.keys(program.promises).at(-1) ?? "";
  const places = given.map((data, at) => (data === undefined ? `o${at}` : nested(data)));
  const unknown = places.filter((_, at) => given[at] === undefined);
  const args = relationsOf(program).has(name) ? places : places.slice(0, -1);
  const call = `${name}[${args.join(",")}]`;
  const goal = args.length === places.length ? call : `${places.at(-1)} = ${call}`;
  const query = `${unknown.length > 0 ? `exists ${unknown.join(",")} ` : ""}{ ${goal}; (0, ${unknown.map((o) => `(${o}, `).join("")}()${")".repeat(unknown.length)}) }`;
  const run = new Machine(parse(`${program.source}\n${query}`)).run(steps);
  if (run.status !== "complete") return { status: run.status, rows: [] };
  const rows = run.answers.map((answer) => {
    let rest = items(answer.text)[1] ?? "";
    return given.map((data) => {
      if (data !== undefined) return data;
      const [value, more] = items(rest);
      rest = more ?? "";
      return read(value ?? "");
    });
  });
  return { status: run.status, rows };
}
export const coqRows = (rows: MachineRun["rows"]): string =>
  `[${rows.map((row) => `Answer [${row.map(coqValue).join(";")}]`).join(";")}]`;
