// Check a funl program with the proved checker.
// node scripts/worlds.ts FILE [SECONDS], or - to read the program from standard input
import { readFileSync } from "node:fs";
import { ParseError, ScopeError } from "../src/source.ts";
import { isSearchStopped, limitSearch } from "./worlds/core.ts";
import { explain, neverAnswers } from "./worlds/explain.ts";
import { isFine, proveProgram } from "./worlds/prove.ts";
import type { Proof } from "./worlds/prove.ts";
import { mainName } from "./worlds/translate.ts";

/** One slow function should not take the results of the others with it. */
const [file, limit = "300"] = process.argv.slice(2);
const seconds = Number(limit);
if (file === undefined || !(seconds > 0)) {
  console.error("node scripts/worlds.ts FILE [SECONDS]");
  process.exit(2);
}
limitSearch(seconds);
function sourceOf(path: string): string {
  try {
    return readFileSync(path === "-" ? 0 : path, "utf8");
  } catch (error) {
    console.error(error instanceof Error ? error.message : error);
    process.exit(2);
  }
}
const source = sourceOf(file);
/** Programs that take longer than this show how far the search is. */
const patience = 5_000;
const started = Date.now();
const said = {
  proved: "a proof is found, to be approved at the end",
  refused: "no proof is found so far",
  unsupported: "not covered so far",
};
/** The search goes round, so only what has changed is said again: the outcome last known. */
const shown = new Map<string, string>();
function showProgress(proof: Proof): void {
  const { name, outcome } = proof;
  const passed = Date.now() - started;
  const isNews = shown.get(name) !== outcome.kind && shown.get(name) !== "proved";
  if (!isNews || (outcome.kind !== "proved" && isFine(proof))) return;
  shown.set(name, outcome.kind);
  if (passed <= patience) return;
  console.error(`(${Math.round(passed / 1_000)} s) ${name}: ${said[outcome.kind]}`);
}
function proofsOf(program: string): readonly Proof[] {
  try {
    return proveProgram(program, undefined, showProgress);
  } catch (error) {
    if (!(error instanceof ParseError || error instanceof ScopeError)) throw error;
    console.error(error.message);
    process.exit(2);
  }
}
const proofs = proofsOf(source);
if (isSearchStopped() && !proofs.every(isFine))
  console.log(
    `Some proofs took more than their share of ${seconds} seconds. More time may prove more.`,
  );
// To say why something isn't proved takes questions as well. Each function has its own time for
// that, or the last ones would get none.
for (const proof of proofs) {
  limitSearch(60);
  console.log(explain(source, proof, proofs));
}
// What gives a function is checked where it is used. Entries that the checker made, such as
// `list<bit>`, aren't counted, nor is the program itself.
const isWritten = ({ name }: Proof): boolean => /^\w+$/.test(name);
const checked = proofs.filter(
  (proof) => isWritten(proof) && (proof.outcome.kind === "proved" || !isFine(proof)),
);
const provedCount = checked.filter(({ outcome }) => outcome.kind === "proved").length;
const empty = checked.filter(neverAnswers).map(({ name }) => name);
if (empty.length > 0) console.log(`Never has an answer: ${empty.join(", ")}.`);
const makers = proofs.filter(
  (proof) => isWritten(proof) && proof.outcome.kind !== "proved" && isFine(proof),
);
if (makers.length > 0)
  console.log(
    `Not counted, as each gives a function: ${makers.map(({ name }) => name).join(", ")}.`,
  );
if (proofs.some((proof) => proof.outcome.kind === "refused" && !isFine(proof)))
  console.log(
    "Where something is not proved, the case shown is the one where the search stopped. What is missing may be elsewhere.",
  );
const main = proofs.find(({ name }) => name === mainName);
const isMainProved = main === undefined || main.outcome.kind === "proved";
console.log(
  `${provedCount} of ${checked.length} functions and types proved${isMainProved ? "" : ", but not the program itself"}. What is proved is what is listed, and says nothing of what was meant.`,
);
if (!proofs.every(isFine)) process.exitCode = 1;
