/**
 * Long tables as functions. `letters := "abc…z"` is written out wherever it is used, so a search in it
 * has 26 ways to go on, and two have 676. As `letters'table() := "abc…z"` it is looked at once, and what
 * uses it relies on what is so of all rows: how many there are, and what is in each column. That says
 * less, so this is for what isn't proved with the table itself.
 */
import { freeVariables } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { partsOf } from "./program.ts";
import type { Lambda } from "./program.ts";

/** A table with fewer values than this is as good where it is used. */
const fewestValues = 12;
const sizeOf = (value: Expression): number => {
  switch (value.kind) {
    case "integer":
    case "char":
      return 1;
    case "tuple":
      return value.items.reduce((size, item) => size + sizeOf(item), 0);
    default:
      return -Infinity;
  }
};
const tableOf = (name: string): string => `${name}'table`;
export const isTable = (name: string): boolean => name.endsWith("'table");

/** The program with its long tables as functions, or null if no function uses one. */
export function withTables(program: Expression): Expression | null {
  const { functions, others } = partsOf(program);
  const tables = new Map<string, Atom>();
  for (const step of others)
    if (step.kind === "equal" && step.left.kind === "variable" && step.right.kind === "tuple")
      if (sizeOf(step.right) >= fewestValues) tables.set(step.left.name, step.right);
  const used = new Set<string>();
  const inFunction = (lambda: Lambda): Lambda => {
    const free = freeVariables(lambda);
    const names = [...tables.keys()].filter((name) => free.has(name));
    for (const name of names) used.add(name);
    const body = names.reduce<Expression>(
      (rest, name) => ({ kind: "exists", name, body: looked(rest, name, domainOf(lambda)) }),
      lambda.body,
    );
    return { ...lambda, body };
  };
  const visit = (rest: Expression): Expression => {
    if (rest.kind === "exists") return { ...rest, body: visit(rest.body) };
    if (rest.kind !== "sequence") return rest;
    const { first } = rest;
    const second = visit(rest.second);
    if (first.kind !== "equal" || first.left.kind !== "variable") return { ...rest, second };
    const { name } = first.left;
    if (first.right.kind === "lambda" && functions.get(name) === first.right)
      return { ...rest, first: { ...first, right: inFunction(first.right) }, second };
    return { ...rest, second };
  };
  const made = visit(program);
  if (used.size === 0) return null;
  return [...used].reduce<Expression>((rest, name) => {
    const table = tables.get(name);
    if (table === undefined) return rest;
    const left: Atom = { kind: "variable", name: tableOf(name) };
    const right: Lambda = {
      kind: "lambda",
      parameter: { kind: "name", name: "_'" },
      body: table,
      declared: { effect: "succeeds", domain: 0 },
    };
    const first: Expression = { kind: "equal", left, right };
    return { kind: "exists", name: tableOf(name), body: { kind: "sequence", first, second: rest } };
  }, made);
}
const domainOf = ({ declared }: Lambda): number => declared?.domain ?? 0;
/** A function's body that gets the table once its parameters are taken apart. */
function looked(body: Expression, name: string, domain: number): Expression {
  if (body.kind === "exists") return { ...body, body: looked(body.body, name, domain) };
  if (domain > 0 && body.kind === "sequence")
    return { ...body, second: looked(body.second, name, domain - 1) };
  const callee: Atom = { kind: "variable", name: tableOf(name) };
  const call: Expression = { kind: "apply", callee, argument: { kind: "tuple", items: [] } };
  const first: Expression = { kind: "equal", left: { kind: "variable", name }, right: call };
  return { kind: "sequence", first, second: body };
}
