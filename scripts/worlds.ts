// Check a funl program with the proved checker.
// node scripts/worlds.ts FILE, or - to read the program from standard input
import { readFileSync } from "node:fs";
import { ParseError } from "../src/source.ts";
import { approved, explain } from "./worlds/explain.ts";
import { proveProgram } from "./worlds/prove.ts";
import type { Proof } from "./worlds/prove.ts";

const [file] = process.argv.slice(2);
if (file === undefined) {
  console.error("node scripts/worlds.ts FILE");
  process.exit(2);
}
const source = readFileSync(file === "-" ? 0 : file, "utf8");
function proofsOf(program: string): readonly Proof[] {
  try {
    return proveProgram(program);
  } catch (error) {
    if (!(error instanceof ParseError)) throw error;
    console.error(error.message);
    process.exit(2);
  }
}
const proofs = proofsOf(source);
for (const proof of proofs) console.log(explain(source, proof, proofs));
if (!approved(proofs)) throw new Error("The checker does not approve what it proved in parts.");
if (proofs.some(({ outcome }) => outcome.kind !== "proved")) process.exitCode = 1;
