// Random relations over tuples. Coq says which ones it approves, and the
// Machine must give those the same answers in the same order.
//   node scripts/checked-rules-fuzz.ts <directory with the compiled Rule modules> [seed] [programs]
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { writeFileSync } from "node:fs";
import { join } from "node:path";
import {
  coqProgram,
  coqRows,
  coqValue,
  machineRun,
  type Data,
  type Program,
} from "./rules/program.ts";

const directory = process.argv[2];
if (directory === undefined) throw new Error("Give the directory of the compiled modules.");
const seed = Number(process.argv[3] ?? 1);
const wanted = Number(process.argv[4] ?? 6000);

let state = seed;
/** Mulberry32, so that a seed names a run. */
function random(): number {
  state = (state + 0x6d2b79f5) | 0;
  let mixed = Math.imul(state ^ (state >>> 15), 1 | state);
  mixed = (mixed + Math.imul(mixed ^ (mixed >>> 7), 61 | mixed)) ^ mixed;
  return ((mixed ^ (mixed >>> 14)) >>> 0) / 4294967296;
}
function one<T>(choices: readonly T[]): T {
  const chosen = choices[Math.floor(random() * choices.length)];
  if (chosen === undefined) throw new Error("No choices");
  return chosen;
}
const tuple = () => one(["x", "x", "y", "y", "t", "t", "q", "r"]);
const number = () => one(["a", "a", "b"]);
function goal(depth: number): string {
  const pick = random();
  if (pick < 0.1) return `${tuple()} = ()`;
  if (pick < 0.45) return `${tuple()} = (${number()},${tuple()})`;
  if (pick < 0.55) return `${tuple()} = ${tuple()}`;
  if (pick < 0.6) return one([`${number()} = 0`, `${number()} > 0`, `${number()} = ${number()}`]);
  if (pick < 0.65) return `${number()} = ${number()} + ${number()}`;
  if (pick < 0.85) return `f[${tuple()},${tuple()}]`;
  if (pick < 0.93 || depth === 0) return `ap[${tuple()},${tuple()},${tuple()}]`;
  return `((${goals(depth - 1, 2)}) | (${goals(depth - 1, 2)}))`;
}
function goals(depth: number, most: number): string {
  const count = 1 + Math.floor(random() * most);
  return Array.from({ length: count }, () => goal(depth)).join("; ");
}
const append = `ap(x: any, y: any, z: any) :=
  (x = (); y = z) | (exists a,t,r { x = (a,t); z = (a,r); ap[t,y,r] });`;
const shapes = [
  "+tuple -tuple by 0 iterates",
  "+tuple -tuple by 0 decides",
  "+tuple -tuple by 0 succeeds",
  "-tuple +tuple by 1 iterates",
  "+tuple +tuple by 0 decides",
  "+tuple +tuple by 1 decides",
];
function program(): Program {
  const branch = () => `(exists a,b,t,q,r { ${goals(1, 5)} })`;
  const base = one(["(x = (); y = ())", "(x = (); y = x)", branch()]);
  // y is an argument of a relation, or the result of a function.
  const definition =
    random() < 0.5
      ? `f(x: any, y: any) := ${base} | ${branch()};`
      : `f(x: any) := exists y { (${base} | ${branch()}); y };`.replaceAll(
          /f\[(\w),(\w)\]/g,
          "$2 = f[$1]",
        );
  return {
    source: `${append} ${definition}`,
    promises: {
      ap: ["+tuple +tuple -tuple by 0 succeeds", "-tuple -tuple +tuple by 2 iterates"],
      f: [random() < 0.5 ? one(shapes.slice(0, 1)) : one(shapes)],
    },
  };
}

const header = "Require Import RuleSound.\nImport ListNotations.\n";
function coq(file: string, text: string): string {
  writeFileSync(join(directory ?? ".", `${file}.v`), header + text);
  return execFileSync("coqc", [`${file}.v`], {
    cwd: directory,
    encoding: "utf8",
    maxBuffer: 1 << 28,
  });
}

const programs = Array.from({ length: wanted }, program);
const compiled = programs.map((each, at) => coqProgram(each, `p${at}`));
const own = compiled.map(({ lines }) => {
  const line = lines[1];
  assert.ok(line !== undefined);
  return line;
});
const shared = compiled[0]?.lines[0]?.replace("p0_ap", "ap") ?? "";
// For each program, the offered directions: 1 forwards, 2 backwards, 4 both known.
const verdicts = coq(
  `Fuzz${seed}a`,
  `${shared}\n${own.join("\n")}
Definition offers f w := existsb (fun m => if kindsEq (wants m) w then true else false)
  (offered [f;ap] 0).
Definition word f := (if offers f [Some Tuple;None] then 1 else 0) +
  (if offers f [None;Some Tuple] then 2 else 0) +
  (if offers f [Some Tuple;Some Tuple] then 4 else 0).
Eval vm_compute in [${programs.map((_, at) => `word p${at}_f`).join(";")}].`,
);
const words = [...verdicts.slice(0, verdicts.lastIndexOf("]")).matchAll(/\d+/g)].map(Number);
assert.equal(words.length, programs.length);

const small: readonly Data[] = [[], [0], [1], [0, 1], [1, 0], [1, 1, 0]];
const checks: string[] = [];
const problems: string[] = [];
let answers = 0;
let runs = 0;
programs.forEach((each, at) => {
  const word = words[at] ?? 0;
  if (word === 0) return;
  const requests: (Data | undefined)[][] = [];
  if ((word & 1) !== 0) requests.push(...small.map((xs) => [xs, undefined]));
  if ((word & 2) !== 0) requests.push(...small.map((ys) => [undefined, ys]));
  if ((word & 4) !== 0) requests.push(...small.flatMap((xs) => small.map((ys) => [xs, ys])));
  for (const given of requests) {
    const run = machineRun(each, given, 200_000);
    runs++;
    answers += run.rows.length;
    if (run.status !== "complete") {
      problems.push(`${run.status} on ${JSON.stringify(given)}: ${each.source}`);
      continue;
    }
    const row = given.map((data) => (data === undefined ? "None" : coqValue(data)));
    checks.push(`(${at}, runs [p${at}_f;ap] 0 [${row.join(";")}], ${coqRows(run.rows)})`);
  }
});
// A known value at an output must act as a call followed by a comparison.
const twins = words.flatMap((word, at) => (word === 5 ? [`(${at}, runs [p${at}_f;ap] 0)`] : []));
const kept = own.filter((_, at) => (words[at] ?? 0) > 0);
const differing = coq(
  `Fuzz${seed}b`,
  `${shared}\n${kept.join("\n")}
Definition small := [${small.map((data) => `[${String(data).replaceAll(",", ";")}]`).join(";")}].
Definition sameRun (a b:trace row) : {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.
Eval vm_compute in map (fun c => fst (fst c))
  (filter (fun c => if sameRun (snd (fst c)) (snd c) then false else true)
  [${checks.join(";\n")}])
  ++ map fst (filter (fun c => negb (forallb (fun xs => forallb (fun ys =>
       if sameRun (snd c [Some (Tup xs);Some (Tup ys)])
         (filter (fun e => if sameRun [e] [Answer [Some (Tup xs);Some (Tup ys)]] then true else false)
            (snd c [Some (Tup xs);None])) then true else false) small) small))
  [${twins.join(";\n")}]).`,
);
const bad = [...differing.slice(0, differing.lastIndexOf(":")).matchAll(/\d+/g)].map(Number);
for (const at of new Set(bad))
  problems.push(`different answers, or a test unlike its comparison: ${programs[at]?.source}`);
const approved = words.filter((word) => word > 0).length;
const tested = words.filter((word) => (word & 4) !== 0).length;
const backwards = words.filter((word) => (word & 2) !== 0).length;
console.log(
  `seed ${seed}: ${wanted} programs, ${approved} approved, ${tested} with both known, ${backwards} backwards, ` +
    `${runs} runs, ${answers} answers, ${problems.length} problems`,
);
for (const problem of problems.slice(0, 8)) console.log(problem);
process.exitCode = problems.length === 0 ? 0 : 1;
