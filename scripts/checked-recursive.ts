// Translate observed Machine traces into Coq equalities. The Machine
// encodes a flat tuple by a chain of pairs ending in the empty tuple.
import assert from "node:assert/strict";
import { Machine, parse } from "../src/index.ts";

const base = "(xs = (); zs = ys)";
const copy = "(exists a,t,r { xs = (a,t); zs = (a,r); rel[t,ys,r] })";
const flip =
  "(exists a,b,t,r { xs = (a,t); zs = (b,r); ((a = 0; b = 1) | (a = 1; b = 0)); rel[t,ys,r] })";
const swap =
  "(xs = (); ((ys = (); zs = ()) | (exists a { ys = (a,()); zs = (a,()) }) | " +
  "(exists a,b,t { ys = (a,(b,t)); zs = (b,(a,t)) })))";
const stepZero = "(exists t,r { xs = (0,t); zs = (0,r); rel[t,ys,r] })";
const stop = (h: number) => "(xs = (); exists t { zs = (" + h + ",t); ys = zs })";

type Program = {
  coq: string;
  clauses: readonly string[];
  calls?: "branching" | "stopping";
};
const programs: readonly Program[] = [
  { coq: "appendLib appendRel", clauses: [base, copy] },
  { coq: "appendLib twiceAppend", clauses: [base, base, copy] },
  { coq: "bitLib mapBits", clauses: [base, flip] },
  { coq: "swapLib swappedSuffix", clauses: [swap, copy] },
  // Keep the duplicating example small. Its split trace grows exponentially.
  { coq: "appendLib duplicateEach", clauses: [base, copy, copy], calls: "branching" },
  ...[0, 1].map((h): Program => ({
    coq: "alphabet (stop " + h + ")",
    clauses: [stop(h), stepZero],
    calls: "stopping",
  })),
];

const list = (xs: readonly (number | string)[]) => "[" + xs.join(";") + "]";
const nested = (xs: readonly number[]) =>
  xs.reduceRight<string>((tail, h) => "(" + h + ", " + tail + ")", "()");

function frame(text: string) {
  const values = [...text.matchAll(/[0-9]+/g)].map((m) => Number(m[0]));
  assert.equal(nested(values), text);
  return "(ground " + list(values) + ")";
}

function parts(text: string) {
  let depth = 0;
  assert.ok(text.startsWith("(") && text.endsWith(")"));
  for (let i = 1; i < text.length - 1; i++) {
    if (text[i] === "(") depth++;
    if (text[i] === ")") depth--;
    if (text[i] === "," && depth === 0) {
      assert.equal(text[i + 1], " ");
      return "Parts " + frame(text.slice(1, i)) + " " + frame(text.slice(i + 2, -1));
    }
  }
  throw new Error("Expected two tuples in " + text);
}

function inputs(depth: number, alphabet = [0, 1, 7]): number[][] {
  if (depth === 0) return [[]];
  const tails = inputs(depth - 1, alphabet);
  return [[], ...alphabet.flatMap((h) => tails.map((t) => [h, ...t]))];
}

let runs = 0;
console.log(
  "Require Import TupleRecursiveChecks TupleRecursion TuplePatternAgreement TuplePatternChecks Review26Checks. Import ListNotations.",
);
for (const { coq, clauses, calls } of programs) {
  const source = "rel(xs: any, ys: any, zs: any) := " + clauses.join(" | ") + "; ";
  function compare(query: string, request: string, decode: (text: string) => string) {
    const result = new Machine(parse(source + query)).run();
    assert.equal(result.status, "complete", source + query);
    const trace = result.answers.map((answer) => decode(answer.text));
    console.log(
      "Example recursive" +
        ++runs +
        " : runRecursive " +
        coq +
        " (" +
        request +
        ") = " +
        list(trace) +
        ". Proof. vm_compute. reflexivity. Qed.",
    );
  }
  for (const xs of calls === "stopping" ? [] : inputs(2)) {
    for (const ys of inputs(2)) {
      compare(
        "exists z { rel[" + nested(xs) + "," + nested(ys) + ",z]; z }",
        "Join " + list(xs) + " " + list(ys),
        (s) => "Built " + frame(s),
      );
    }
  }
  const splits = calls === "stopping" ? inputs(4, [0, 1, 2]) : inputs(3);
  if (!calls) splits.push(Array.from({ length: 12 }, (_, i) => i % 2));
  for (const zs of splits) {
    compare("exists x,y { rel[x,y," + nested(zs) + "]; (x,y) }", "Split " + list(zs), parts);
  }
}
assert.equal(runs, 4 * 210 + 209 + 2 * 121);
