// How much of the guide, the catalogue and ordinary programs the proved checker covers, and
// whether the functions it proves behave as promised on the Machine.
// node scripts/worlds-corpus.ts [--all] [--examples]
import { snippets } from "../src/learn/snippets.ts";
import { catalog } from "../src/ui/catalog.ts";
import { compare, compareUntested } from "./worlds/compare.ts";
import {
  byReviewer,
  dependent,
  dependentUnseen,
  lemmas,
  madeByOthers,
  ordinary,
  typed,
  typedUnseen,
  unseen,
} from "./worlds/examples.ts";
import { limitSearch } from "./worlds/core.ts";
import { proveProgram } from "./worlds/prove.ts";

const showAll = process.argv.includes("--all");
/** What a definition says. Where it was written makes no difference. */
const text = (value: unknown) =>
  JSON.stringify(value, (key, each: unknown) =>
    key === "origin" ? undefined : typeof each === "bigint" ? Number(each) : each,
  );
const numbered = (name: string, programs: readonly string[]) =>
  programs.map((source, at) => ({ name: `${name} ${at + 1}`, source }));
const examples = [
  ...numbered("ordinary", ordinary),
  ...numbered("unseen", unseen),
  ...numbered("typed", typed),
  ...numbered("typed unseen", typedUnseen),
  ...numbered("made", madeByOthers),
  ...numbered("dependent", dependent),
  ...numbered("dependent unseen", dependentUnseen),
  ...numbered("lemma", lemmas),
  ...numbered("by reviewer", byReviewer),
];
const taught = [
  ...Object.entries(snippets).map(([name, { source }]) => ({ name, source })),
  ...catalog.map(({ id, source }) => ({ name: id, source })),
];
const sources = process.argv.includes("--examples") ? examples : taught;
const seen = new Set<string>();
const totals = { proved: 0, refused: 0, unsupported: 0 };
let runs = 0;
let untestedRuns = 0;
let problems = 0;
for (const { name, source } of sources) {
  // Some checks of functions that can't be proved never come to an end.
  limitSearch(60);
  const proofs = proveProgram(source);
  limitSearch(Infinity);
  const untested = compareUntested(source, proofs);
  untestedRuns += untested.runs;
  problems += untested.problems.length;
  for (const problem of untested.problems.slice(0, 3)) console.log(`PROBLEM ${name}: ${problem}`);
  for (const proof of proofs) {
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
    for (const call of compared.unfinished) console.log(`UNFINISHED ${name}: ${call}`);
    for (const problem of compared.problems.slice(0, 3)) console.log(`PROBLEM ${name}: ${problem}`);
    if (outcome.kind === "unsupported")
      console.log(`${name} ${proof.name}: not covered, ${outcome.what}`);
    else if (outcome.kind === "refused")
      console.log(`${name} ${proof.name}: ${outcome.complaint.reason}`);
    else if (showAll) console.log(`${name} ${proof.name}: proved`);
  }
}
console.log({ ...totals, runs, untestedRuns, problems });
if (problems > 0) process.exitCode = 1;
