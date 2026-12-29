// Check a funl program with the proved checker.
// node scripts/worlds.ts FILE, or - to read the program from standard input
import { readFileSync } from "node:fs";
import { ParseError } from "../src/source.ts";
import { explain, isFine } from "./worlds/explain.ts";
import { proveProgram } from "./worlds/prove.ts";
import type { Proof } from "./worlds/prove.ts";

const [file] = process.argv.slice(2);
if (file === undefined) {
  console.error("node scripts/worlds.ts FILE");
  process.exit(2);
}
const source = readFileSync(file === "-" ? 0 : file, "utf8");
/** Programs that take longer than this show how far the search is. */
const patience = 5_000;
const started = Date.now();
const said = {
  proved: "a proof is found, to be approved at the end",
  refused: "no proof is found",
  unsupported: "not covered",
};
function showProgress({ name, outcome }: Proof): void {
  const passed = Date.now() - started;
  if (passed > patience)
    console.error(`(${Math.round(passed / 1_000)} s) ${name}: ${said[outcome.kind]}`);
}
function proofsOf(program: string): readonly Proof[] {
  try {
    return proveProgram(program, undefined, showProgress);
  } catch (error) {
    if (!(error instanceof ParseError)) throw error;
    console.error(error.message);
    process.exit(2);
  }
}
const proofs = proofsOf(source);
for (const proof of proofs) console.log(explain(source, proof, proofs));
if (!proofs.every(isFine)) process.exitCode = 1;
