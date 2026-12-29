// How much of the guide and the catalogue the proved checker covers, and
// whether the functions it proves behave as promised on the Machine.
// node scripts/worlds-corpus.ts [--all]
import { snippets } from "../src/learn/snippets.ts";
import { catalog } from "../src/ui/catalog.ts";
import { compare } from "./worlds/compare.ts";
import { proveProgram } from "./worlds/prove.ts";

const showAll = process.argv.includes("--all");
const text = (value: unknown) =>
  JSON.stringify(value, (_, each: unknown) => (typeof each === "bigint" ? Number(each) : each));
const sources = [
  ...Object.entries(snippets).map(([name, { source }]) => ({ name, source })),
  ...catalog.map(({ id, source }) => ({ name: id, source })),
];
const seen = new Set<string>();
const totals = { proved: 0, refused: 0, unsupported: 0 };
let runs = 0;
let problems = 0;
for (const { name, source } of sources) {
  for (const proof of proveProgram(source)) {
    const { definition, outcome } = proof;
    const key =
      definition === undefined
        ? `${source} ${proof.name}`
        : text([definition.body, definition.accepts, definition.count, definition.gives]);
    if (seen.has(key)) continue;
    seen.add(key);
    totals[outcome.kind]++;
    const compared = compare(source, proof);
    runs += compared.runs;
    problems += compared.problems.length;
    for (const problem of compared.problems.slice(0, 3)) console.log(`PROBLEM ${name}: ${problem}`);
    if (outcome.kind === "unsupported")
      console.log(`${name} ${proof.name}: not covered, ${outcome.what}`);
    else if (outcome.kind === "refused")
      console.log(`${name} ${proof.name}: ${outcome.complaint.reason}`);
    else if (showAll) console.log(`${name} ${proof.name}: proved`);
  }
}
console.log({ ...totals, runs, problems });
if (problems > 0) process.exitCode = 1;
