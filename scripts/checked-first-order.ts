// These are ordinary Machine definitions. Each complete, ordered answer
// trace becomes an equality against the independently written Coq body.
import assert from "node:assert/strict";
import { Machine, parse } from "../src/index.ts";

const append =
  "ap(x: any,y: any,z: any) := (x = (); y = z) | " +
  "(exists a,t,r { x = (a,t); z = (a,r); ap[t,y,r] }); ";
const reverse =
  "rev(x: any,z: any) := (x = (); z = ()) | " +
  "(exists a,t,r { x = (a,t); rev[t,r]; ap[r,(a,()),z] }); ";
const accumulator =
  "ra(x: any,y: any,z: any) := (x = (); z = y) | " + "(exists a,t { x = (a,t); ra[t,(a,y),z] }); ";
const filter =
  "filt(x: any,z: any) := (x = (); z = ()) | " +
  "(exists a,t,r { x = (a,t); ((a = 0; filt[t,z]) | (a > 0; z = (a,r); filt[t,r])) }); ";
const length =
  "len(x: any,z: any) := (x = (); z = 0) | " +
  "(exists a,t,r { x = (a,t); len[t,r]; z = r + 1 }); ";
const sum =
  "sm(x: any,z: any) := (x = (); z = 0) | " + "(exists a,t,r { x = (a,t); sm[t,r]; z = a + r }); ";
const twice =
  "tw(x: any,z: any) := (x = (); z = 1) | " +
  "(exists a,t,l,r { x = (a,t); tw[t,l]; tw[t,r]; z = l + r }); ";
const rotate = "rot(z: any,out: any) := exists p,q { ap[p,q,z]; ap[q,p,out] }; ";
const suffix = "turn(z: any,out: any) := exists p,q,r { ap[p,q,z]; rot[q,r]; ap[p,r,out] }; ";
const last =
  "lastOne(x: any,y: any,z: any) := (x = (); exists e { y = (e,()); z = y }) | " +
  "(exists a,t,r { x = (a,t); z = (a,r); lastOne[t,y,r] }); ";
const lastFirst = "move(z: any,out: any) := exists p,q { lastOne[p,q,z]; ap[q,p,out] }; ";

type Tuple = readonly number[];
const list = (xs: readonly (number | string)[]) => "[" + xs.join(";") + "]";
const nested = (xs: Tuple) => xs.reduceRight<string>((r, x) => "(" + x + ", " + r + ")", "()");
const tuple = (xs: Tuple) => "t " + list(xs);
function decode(text: string): number[] {
  const xs = [...text.matchAll(/[0-9]+/g)].map((m) => Number(m[0]));
  assert.equal(nested(xs), text);
  return xs;
}
function number(text: string) {
  assert.match(text, /^(0|[1-9][0-9]*)$/);
  return "n " + text;
}
function pair(text: string): [number[], number[]] {
  assert.ok(text.startsWith("(") && text.endsWith(")"));
  let depth = 0;
  for (let i = 1; i < text.length - 1; i++) {
    if (text[i] === "(") depth++;
    if (text[i] === ")") depth--;
    if (text[i] === "," && depth === 0) {
      assert.equal(text[i + 1], " ");
      return [decode(text.slice(1, i)), decode(text.slice(i + 2, -1))];
    }
  }
  throw new Error("Expected two tuples in " + text);
}
function inputs(depth: number): Tuple[] {
  if (depth === 0) return [[]];
  const tails = inputs(depth - 1);
  return [[], ...[0, 1, 7].flatMap((x) => tails.map((xs) => [x, ...xs]))];
}
let runs = 0;
function compare(source: string, call: string, answer: (s: string) => string) {
  const r = new Machine(parse(source)).run(400_000);
  assert.equal(r.status, "complete", source);
  const rows = r.answers.map((a) => answer(a.text));
  console.log(
    "Example match" +
      ++runs +
      " : " +
      call +
      " = " +
      list(rows) +
      ". Proof. vm_compute. reflexivity. Qed.",
  );
}

console.log("Require Import FirstOrderChecks. Import ListNotations.");
const small = [...inputs(3), [1, 2, 3]];
for (const xs of small) {
  const z = nested(xs);
  const split = "exists p,q { ap[p,q," + z + "]; (p,q) }";
  compare(append + split, "evaluate [append] 0 [None;None;" + tuple(xs) + "]", (text) => {
    const [p, q] = pair(text);
    return "Answer " + list([tuple(p), tuple(q), tuple(xs)]);
  });
  for (const [name, source, lib, numeric] of [
    ["rev", append + reverse, "[reverse;append]", false],
    ["filt", filter, "[filterZeros]", false],
    ["len", length, "[tupleLength]", true],
    ["sm", sum, "[sum]", true],
    ["tw", twice, "[twiceTail]", true],
    ["rot", append + rotate, "[rotate;append]", false],
    ["turn", append + rotate + suffix, "suffixLib", false],
  ] as const) {
    compare(
      source + "exists r { " + name + "[" + z + ",r]; r }",
      "oneResult " + lib + " " + list(xs),
      (text) => "Answer " + list([tuple(xs), numeric ? number(text) : tuple(decode(text))]),
    );
  }
  for (const ys of [[], [7], [1, 0]]) {
    for (const [name, source, lib] of [
      ["ap", append, "append"],
      ["ra", accumulator, "reverseAcc"],
    ] as const) {
      compare(
        source + "exists r { " + name + "[" + z + "," + nested(ys) + ",r]; r }",
        "evaluate [" + lib + "] 0 " + list([tuple(xs), tuple(ys), "None"]),
        (text) => "Answer " + list([tuple(xs), tuple(ys), tuple(decode(text))]),
      );
    }
  }
}
assert.equal(runs, 41 * 14);

// Review 28 runs on the earlier, specialized language.
console.log(
  "Require Import Review28Checks TupleComposition TupleTraversal TupleRotate Review26Checks.",
);
for (const xs of [...inputs(4), [1, 2, 3]]) {
  const z = nested(xs);
  compare(
    last + "exists p,q { lastOne[p,q," + z + "]; (p,q) }",
    "runRecursive sameLib (lastOne atMostLength) (Split " + list(xs) + ")",
    (text) => {
      const [p, q] = pair(text);
      return "Parts (ground " + list(p) + ") (ground " + list(q) + ")";
    },
  );
  compare(
    append + last + lastFirst + "exists r { move[" + z + ",r]; r }",
    "runQuery [appendEntry;lastEntry] lastFirst " + list(xs),
    (text) => "Built (ground " + list(decode(text)) + ")",
  );
}
assert.equal(runs, 41 * 14 + 122 * 2);
