// Ordinary funl programs, their promises, and what the checker must say.
// Each complete, ordered Machine run becomes an equality in Coq.
import assert from "node:assert/strict";
import {
  coqProgram,
  coqRows,
  coqValue,
  machineRun,
  type Data,
  type Program,
} from "./rules/program.ts";
import { translate } from "./rules/translate.ts";

const append = `ap(x: any, y: any, z: any) :=
  (x = (); y = z) | (exists a,t,r { x = (a,t); z = (a,r); ap[t,y,r] });`;
const join = "+tuple +tuple -tuple by 0 succeeds";
const cuts = "-tuple -tuple +tuple by 2 iterates";
const reverse = `rev(x: any) := (x = (); ()) | (exists a,t,r { x = (a,t); ap[rev[t],(a,()),r]; r });`;
const select = `sel(x: any, rest: any) := exists a,t {
  x = (a,t); ((rest = t; a) | exists q { rest = (a,q); sel[t,q] }) };`;
const lists = "+tuple -tuple by 0 succeeds";
const counts = "+tuple -number by 0 succeeds";

interface Case extends Program {
  readonly name: string;
  readonly approved: boolean;
  /** The places of the last definition to try, t a tuple, n a number, - unknown. */
  readonly calls: readonly string[];
}
const cases: readonly Case[] = [
  {
    name: "append",
    source: append,
    promises: { ap: [join, cuts] },
    approved: true,
    // The last three were not declared. They are tests found by the checker.
    calls: ["tt-", "--t", "ttt", "-tt", "t-t"],
  },
  {
    name: "reverse",
    source: append + reverse,
    promises: { ap: [join], rev: [lists] },
    approved: true,
    calls: ["t-", "tt"],
  },
  {
    name: "endless",
    source: `${append} rev(x: any) := exists a,t,r { x = (a,t); ap[rev[t],(a,()),r]; r };`,
    promises: { ap: [join], rev: [lists] },
    approved: false,
    calls: [],
  },
  {
    name: "filter",
    source: `filt(x: any) := (x = (); ()) |
      (exists a,t { x = (a,t); ((a = 0; filt[t]) | (a > 0; (a,filt[t]))) });`,
    promises: { filt: [lists] },
    approved: true,
    calls: ["t-", "tt"],
  },
  {
    name: "overlap",
    // Both branches keep a zero, so some tuples have two answers.
    source: `filt(x: any) := (x = (); ()) |
      (exists a,t { x = (a,t); ((a = 0; filt[t]) | (a,filt[t])) });`,
    promises: { filt: [lists] },
    approved: false,
    calls: [],
  },
  {
    name: "permutations",
    source: `${select} perm(x: any) := (x = (); ()) |
      exists rest,a { a = sel[x,rest]; (a, perm[rest]) };`,
    promises: {
      sel: ["+tuple -tuple< -number by 0 iterates"],
      perm: ["+tuple -tuple by 0 iterates"],
    },
    approved: true,
    calls: ["t-", "tt"],
  },
  {
    name: "unmeasured",
    // The same, without saying that the rest is shorter.
    source: `${select} perm(x: any) := (x = (); ()) |
      exists rest,a { a = sel[x,rest]; (a, perm[rest]) };`,
    promises: {
      sel: ["+tuple -tuple -number by 0 iterates"],
      perm: ["+tuple -tuple by 0 iterates"],
    },
    approved: false,
    calls: [],
  },
  {
    name: "palindrome",
    source: `${append + reverse} pal(x: any) := x = rev[x];`,
    promises: { ap: [join], rev: [lists], pal: ["+tuple -tuple decides"] },
    approved: true,
    calls: ["t-"],
  },
  {
    name: "tails",
    // REVIEW-29, finding 1: the call names y, not the tail.
    source: `p(x: any, y: any) := (x = ()) | (exists a,t { x = (a,t); t = y; p[y,y] });`,
    promises: { p: ["+tuple +tuple by 0 decides"] },
    approved: true,
    calls: ["tt"],
  },
  {
    name: "interleave",
    // The two inputs shrink in turn. The checker wants one that always does.
    source: `mix(x: any, y: any) := (x = (); y) | (exists a,t { x = (a,t); (a, mix[y,t]) });`,
    promises: { mix: [join] },
    approved: false,
    calls: [],
  },
  {
    name: "rotate",
    source: `${append} rot(z: any) := exists p,q,r { ap[p,q,z]; ap[q,p,r]; r };`,
    promises: { ap: [join, cuts], rot: ["+tuple -tuple iterates"] },
    approved: true,
    calls: ["t-"],
  },
  {
    name: "length",
    source: `len(x: any) := (x = (); 0) | (exists a,t { x = (a,t); len[t] + 1 });`,
    promises: { len: [counts] },
    approved: true,
    calls: ["t-", "tn"],
  },
  {
    name: "sum",
    source: `sm(x: any) := (x = (); 0) | (exists a,t { x = (a,t); a + sm[t] });`,
    promises: { sm: [counts] },
    approved: true,
    calls: ["t-", "tn"],
  },
  {
    name: "accumulator",
    source: `ra(x: any, y: any) := (x = (); y) | (exists a,t { x = (a,t); ra[t,(a,y)] });`,
    promises: { ra: [join] },
    approved: true,
    calls: ["tt-"],
  },
  {
    name: "member",
    source: `mem(e: any, x: any) := exists a,t { x = (a,t); ((e = a) | mem[e,t]) };`,
    promises: { mem: ["-number +tuple -number by 1 iterates"] },
    approved: true,
    calls: ["-t-", "nt-"],
  },
  {
    name: "early",
    // Only a known result stops this recursion, and the Machine compares the
    // result after the body has run.
    source: `f(x: any) := exists r,a,q { r = (a,q); q = f[x]; r };`,
    promises: { f: ["+tuple +tuple by 1 decides"] },
    approved: false,
    calls: [],
  },
  {
    name: "guided",
    // The same recursion on an argument, which is known from the start.
    source: `f(x: any, r: any) := (r = ()) | exists a,q { r = (a,q); f[x,q] };`,
    promises: { f: ["+tuple +tuple by 1 decides"] },
    approved: true,
    calls: ["tt"],
  },
];

function tuples(values: readonly number[], depth: number): number[][] {
  if (depth === 0) return [[]];
  return [[], ...values.flatMap((x) => tuples(values, depth - 1).map((xs) => [x, ...xs]))];
}
/** The more tuples a call takes, the smaller they are. */
function requests(call: string): (Data | undefined)[][] {
  const known = call.split("").filter((place) => place === "t").length;
  const data = known <= 1 ? tuples([0, 1, 7], 3) : tuples([0, 1], known === 2 ? 3 : 2);
  const choices = call.split("").map((place): (Data | undefined)[] => {
    if (place === "-") return [undefined];
    if (place === "n") return [0, 1, 2, 7];
    return data;
  });
  return choices.reduce<(Data | undefined)[][]>(
    (rows, next) => rows.flatMap((row) => next.map((place) => [...row, place])),
    [[]],
  );
}

// Programs outside the subset, with a word of the message.
for (const [source, relations, word] of [
  ["r(x: any, y: any) := x = y; t(x: any, y: any) := r[x,x] = r[y,y]; 0", ["r", "t"], "value"],
  ["r(x: any) := x = (); t(x: any) := r[x] = (); 0", ["r", "t"], "value"],
  ["inc(x: any) := x + 1; h(inc: any) := inc[0]; 0", [], "call to a value"],
  ["f(x: any) := x - 1; 0", [], "operator"],
] as const)
  assert.throws(() => translate(source, new Set(relations)), new RegExp(word), source);

let runs = 0;
console.log("Require Import RuleChecker.\nImport ListNotations.");
for (const test of cases) {
  const { lines, library } = coqProgram(test, test.name);
  console.log(`\n${lines.join("\n")}`);
  console.log(`Definition ${test.name} := ${library}.`);
  console.log(
    `Example ${test.name}_verdict : approved ${test.name} = ${test.approved}.\nProof. vm_compute. reflexivity. Qed.`,
  );
  const checks = test.calls.flatMap(requests).map((given) => {
    const run = machineRun(test, given);
    assert.equal(run.status, "complete", `${test.name} ${JSON.stringify(given)}`);
    runs++;
    const row = given.map((data) => (data === undefined ? "None" : coqValue(data)));
    return { request: `[${row.join(";")}]`, rows: coqRows(run.rows) };
  });
  if (checks.length > 0)
    console.log(
      `Example ${test.name}_runs : map (runs ${test.name} 0)\n` +
        `  [${checks.map(({ request }) => request).join(";\n   ")}] =\n` +
        `  [${checks.map(({ rows }) => rows).join(";\n   ")}].\nProof. vm_compute. reflexivity. Qed.`,
    );
}
console.error(`${cases.length} programs, ${runs} Machine runs`);
