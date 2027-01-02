// Check a funl program with the proved checker.
// node scripts/worlds.ts FILE [SECONDS] [--run] [--js MODULE] [--thorough], or - to read the program from standard input
import { readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { ParseError, ScopeError } from "../src/source.ts";
import type { Run } from "./worlds/compare.ts";
import { contradictionIn, moduleFor, runFast } from "./worlds/compare.ts";
import { Uncompiled } from "./worlds/compile.ts";
import { forgetAnswers, isSearchStopped, limitSearch, rememberIn } from "./worlds/core.ts";
import { explain, neverAnswers, titleOf } from "./worlds/explain.ts";
import { memoryIn } from "./worlds/memory.ts";
import { isFine, notConfirmed, proveProgram } from "./worlds/prove.ts";
import type { Proof } from "./worlds/prove.ts";
import { afterVar, mainName } from "./worlds/translate.ts";

/** One slow function should not take the results of the others with it. */
const { values: options, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    run: { type: "boolean", default: false },
    /** Write a module with the proved functions. */
    js: { type: "string" },
    /** Prove the program once more before that, to leave out the tests of calls `f[x]` too. */
    thorough: { type: "boolean", default: false },
  },
});
const [file, limit = "300"] = positionals;
const seconds = Number(limit);
if (file === undefined || !(seconds > 0)) {
  console.error("node scripts/worlds.ts FILE [SECONDS] [--run] [--js MODULE] [--thorough]");
  process.exit(2);
}
limitSearch(seconds);
const pathOf = (relative: string): string => fileURLToPath(new URL(relative, import.meta.url));
rememberIn(memoryIn(pathOf("../.worlds/answers.txt"), pathOf("./worlds/quick.cjs")));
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
/** How long the search was busy with each function. Those that call each other are searched together. */
const spent = new Map<string, number>();
let lastSearched = started;
/** The search goes round, so only what has changed is said again: the outcome last known. */
const shown = new Map<string, string>();
function showProgress(proof: Proof): void {
  const { name, outcome } = proof;
  const now = Date.now();
  spent.set(name, (spent.get(name) ?? 0) + now - lastSearched);
  lastSearched = now;
  const passed = now - started;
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
    // The parser and the rewriters go down one level for each step of a body. Nothing is approved by then.
    const isTooDeep = error instanceof RangeError && /call stack/.test(error.message);
    if (!(isTooDeep || error instanceof ParseError || error instanceof ScopeError)) throw error;
    console.error(
      isTooDeep
        ? "Not covered: a function with so many steps, or nested so deep. Nothing is proved."
        : error.message,
    );
    process.exit(2);
  }
}
const isConfirmed = ({ outcome }: Proof): boolean =>
  outcome.kind !== "unsupported" || outcome.what !== notConfirmed;
let proofs = proofsOf(source);
if (!proofs.every(isConfirmed)) {
  // The search relies on what it remembers, and the check at the end doesn't.
  console.error(
    "What earlier runs have found doesn't hold, so it is forgotten, and all is searched again.",
  );
  forgetAnswers();
  limitSearch(seconds);
  proofs = proofsOf(source);
}
if (isSearchStopped() && !proofs.every(isFine))
  console.log(
    `Some proofs took more than their share of ${seconds} seconds. More time may prove more, and a new run goes on from here.`,
  );
if (lastSearched - started > patience) {
  const timeOf = ({ name }: Proof): number => spent.get(name) ?? 0;
  const slowest = [...proofs].sort((one, other) => timeOf(other) - timeOf(one)).slice(0, 3);
  const times = slowest.map((proof) => `${titleOf(proof)} ${Math.round(timeOf(proof) / 1_000)} s`);
  console.log(`The search took longest for: ${times.join(", ")}.`);
}
// To say why something isn't proved takes questions as well. Each function has its own time for
// that, or the last ones would get none. They share as much as the search had, but get 3 seconds at least.
const unproved = proofs.filter((proof) => !isFine(proof)).length;
const secondsToExplain = Math.min(60, Math.max(3, seconds / Math.max(1, unproved)));
for (const proof of proofs) {
  limitSearch(secondsToExplain);
  console.log(explain(source, proof, proofs));
}
// What gives a function is checked where it is used. Entries that the checker made, such as
// `list<bit>`, aren't counted, nor is the program itself.
const isWritten = ({ name }: Proof): boolean => /^\w+$/.test(name.replace(afterVar, ""));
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
/** The program is run as written too. If that goes another way, the checker has a fault. */
function findContradiction(run?: Run): boolean {
  const found = main?.outcome.kind === "proved" ? contradictionIn(source, run) : null;
  if (found === null) return false;
  console.log(`THE CHECKER IS WRONG: ${found}. Don't rely on any proof of this program.`);
  process.exitCode = 1;
  return true;
}
// What is not proved may need the tests, so nothing of it is run without them.
if (main?.outcome.kind !== "proved") {
  if (options.run || options.js !== undefined)
    console.log("Nothing is run or written, as the program itself is not proved.");
} else if (!findContradiction()) {
  limitSearch(seconds);
  if (options.run) {
    const run = runFast(source, proofs, seconds, options.thorough);
    if ("stopped" in run) console.log(`The run stopped (${run.how}): ${run.stopped}.`);
    else {
      const answers = run.answers.length === 0 ? "no answer" : run.answers.join(" | ");
      console.log(`Run without needless tests, ${run.how}: ${answers}`);
      findContradiction(run);
    }
  }
  if (options.js !== undefined) {
    try {
      writeFileSync(options.js, moduleFor(source, proofs, options.thorough));
      console.log(`Written: ${options.js}`);
    } catch (error) {
      if (!(error instanceof Uncompiled)) throw error;
      console.log(`No module is written, as there is no JavaScript for ${error.message}.`);
      process.exitCode = 1;
    }
  }
}
