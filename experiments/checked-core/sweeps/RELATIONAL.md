# Replay the relational examples

Run from the repository root with Node 24. The first two blocks check
the existing Machine and verifier. The [direct comparison](#compare-coq-directly-with-the-machine)
also runs the separate [Coq checker](../RELATIONAL-TARGETS.md).

## Review 22

This runs the [reviewer's 57 rows](../REVIEW-22.md#appendix-runs) without
creating a file. Expect `57 rows, 0 mismatches`. A few rows compare the
printed names of fresh variables, which can change.

````sh
sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-22.md |
  sed '1d;$d' | node --input-type=module-typescript
````

## Generation, tests and shared variables

The first part reproduces the **126 runs** behind the original note.
It checks 14 examples, then seven queries for each ordered pair of
literals from 0 through 3. The second part checks the new examples.
It also enumerates 81 relations by choosing two ordered rows from
the nine pairs over 1, 2 and 3, allowing repeats. For each relation
it compares two independent outputs, one shared variable and an
explicit equality after generation. Every comparison checks completion
and the entire ordered answer list, including duplicates.

```sh
node --input-type=module <<'JS'
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { Machine, parse } from "./src/index.ts";
import { linkedProgram } from "./src/ui/programs.ts";

const note = readFileSync("experiments/checked-core/RELATIONAL-TARGETS.md", "utf8");
const links = new Map([...note.matchAll(/^\[(\w+)\]: (https:.*)$/gm)].map(
  ([, key, url]) => [key, linkedProgram(new URL(url).hash).source]
));
let runs = 0;
function check(source, expected, status = "complete") {
  const result = new Machine(parse(source)).run();
  assert.equal(result.status, status, source);
  assert.deepEqual(result.answers.map(a => a.text), expected, source);
  runs++;
}

const pick = "pick(x: any) := (x = 1) | (x = 2);\n";
const pair = (x,y) => "(" + x + ", " + y + ")";
check(links.get("twice"), ["1","2"]);
check(links.get("independent"), ["(1, 1)","(1, 2)","(2, 1)","(2, 2)"]);
check(links.get("duplicate"), ["1","1","1","1"]);
check(links.get("isolation"), ["2"]);
check(links.get("missing"), ["2"], "stuck");
check(links.get("overlap"), ["2"]);
check(pick + "exists x,y { pick[x]; y = x; x = y; (x,y) }", ["(1, 1)","(2, 2)"]);
check(pick + "exists x,y { pick[x]; pick[y]; x = y; (x,y) }", ["(1, 1)","(2, 2)"]);
for (const [a, b, answers] of [[1,2,["1","2"]], [3,4,[]]]) {
  check(pick + "keep(x: any) := (x = " + a + ") | (x = " + b + ");\n" +
    "exists x { pick[x]; keep[x]; x }", answers);
}
check("1 | 2", ["1","2"]);
check("1 | 1", ["1","1"]);
check(pick + "pick[()]", []);
check("append(xs: any, ys: any) := (xs = (); ys) | " +
  "(exists h, t { xs = (h, t); r := append[t, ys]; (h, r) }); " +
  "exists a,b { (1, (2, ())) = append[a,b]; (a,b) }",
  ["((), (1, (2, ())))","((1, ()), (2, ()))","((1, (2, ())), ())"]);
for (const a of [0,1,2,3]) for (const b of [0,1,2,3]) {
  const def = "pick(x: any) := (x = " + a + ") | (x = " + b + ");\n";
  const generated = [String(a),String(b)];
  check(def + "exists x { pick[x]; x }", generated);
  for (const n of [0,1,2,3,4]) {
    check(def + "pick[" + n + "]", generated.filter(x => x === String(n)));
  }
  check(def + "exists x { pick[x]; pick[x]; x }",
    generated.flatMap(x => generated.filter(y => x === y)));
}
assert.equal(runs, 126);
console.log("Original examples:", runs);

check(links.get("meet"), ["2"]);
check(links.get("edge"), ["(1, 2)","(2, 1)"]);
check(links.get("alias"), []);
check(links.get("diagonal"), []);
const edge = "edge(x: any, y: any) := (x = 1; y = 2) | (x = 2; y = 1);\n";
check(edge + "exists y { edge[1,y]; y }", ["2"]);
check(edge + "exists x { edge[x,1]; x }", ["2"]);
check(edge + "(edge[1,2]; 99)", ["99"]);
check(edge + "(edge[1,1]; 99)", []);
const fan = "fan(x: any, y: any) := (x = 1; y = 2) | (x = 2; y = 9) | " +
  "(x = 1; y = 2) | (x = 1; y = 1);\n";
check(fan + "exists x,y { fan[x,y]; (x,y) }", ["(1, 2)","(2, 9)","(1, 2)","(1, 1)"]);
check(fan + "exists y { fan[1,y]; y }", ["2","2","1"]);

const numbers = [1,2,3];
const pairs = numbers.flatMap(x => numbers.map(y => [x,y]));
const counts = [0,0,0];
const arm = ([x,y]) => "(x = " + x + "; y = " + y + ")";
for (const first of pairs) for (const second of pairs) {
  const rows = [first,second];
  const def = "edge(x: any, y: any) := " + rows.map(arm).join(" | ") + ";\n";
  const equal = rows.filter(([x,y]) => x === y).map(([x]) => String(x));
  check(def + "exists x,y { edge[x,y]; (x,y) }", rows.map(([x,y]) => pair(x,y)));
  check(def + "exists x { edge[x,x]; x }", equal);
  check(def + "exists x,y { edge[x,y]; x = y; x }", equal);
  counts[equal.length]++;
}
assert.deepEqual(counts, [36,36,9]);
console.log("Relations giving zero, one or two shared answers:", counts);
console.log("Total Machine runs:", runs);
JS
```

Expect 379 runs in this block. The counts also follow by hand. Of nine
possible rows, three have equal components and six have different
components. There are `6 × 6 = 36` choices with no equal row,
`2 × 6 × 3 = 36` with one and `3 × 3 = 9` with two.

## Compare Coq directly with the Machine

Use the proof directory from the [build](../README.md#reproduce). Run
from the repository root, with `proofdir` set to its absolute path.
This block generates Coq assertions from the Machine's answers. It
covers all 81 two-row relations above in all four modes. For each slot
try fresh and the inputs 1, 2 and 3. Require the entire ordered list,
including repeated rows, and the exact transparent count. The general
proof about the checker is independent of this comparison.

```sh
node --input-type=module > "$proofdir/ModeProbes.v" <<'PROBES'
import assert from "node:assert/strict";
import { Machine, parse } from "./src/index.ts";

console.log(`Require Import ModeChecks.
Import ListNotations.
Definition range2 a b := Spec [a;b] 0 (Some 2).
Definition binary a b c d := Def Transparent
  [Spec [false;false] 2 (Some 2);range2 true false;
   range2 false true;range2 true true]
  (Or (Then (bindTo x a) (bindTo y b)) (Then (bindTo x c) (bindTo y d))).
Definition inspectRow d s :=
  (run (program [d]) edgeXY s, infer [d] edgeXY s).
`);
const ns = [1,2,3];
const entries = [null, ...ns];
const cell = n => n == null ? "None" : "Some " + n;
const arms = ns.flatMap(x => ns.map(y => [x,y]));
let runs = 0;
for (const [a,b] of arms) for (const [c,d] of arms) {
  const def = "edge(x: any, y: any) := (x = " + a + "; y = " + b +
    ") | (x = " + c + "; y = " + d + ");\n";
  const checks = [];
  for (const x of entries) for (const y of entries) {
    const query = "exists x,y { " + (x == null ? "" : "x = " + x + "; ") +
      (y == null ? "" : "y = " + y + "; ") + "edge[x,y]; (x,y) }";
    const result = new Machine(parse(def + query)).run();
    assert.equal(result.status, "complete", def + query);
    const rows = result.answers.map(answer => {
      const m = /^\(([1-3]), ([1-3])\)$/.exec(answer.text);
      assert(m, answer.text);
      return "row " + m[1] + " " + m[2];
    });
    const entry = "[" + cell(x) + ";" + cell(y) + "]";
    checks.push("inspectRow rel " + entry + " = ([" + rows.join(";") +
      "], exact " + rows.length + ")");
    runs++;
  }
  const args = [a,b,c,d];
  console.log("Example probe" + args.join("") + " : let rel := binary " +
    args.join(" ") + " in\n" + checks.join(" /\\\n") +
    ".\nProof. vm_compute. repeat split. Qed.");
}
assert.equal(runs, 1296);
PROBES
(cd "$proofdir" && coqc ModeProbes.v && coqchk -bytecode-compiler yes -silent ModeProbes)
```

A successful run checks 1,296 calls. This sample covers the selected
numeric arguments only. The [Review 23 interpreter](../REVIEW-23.md#appendix-interpreter-and-tests)
has a larger, separate corpus. To replay it expect 63 checks and zero
mismatches.

````sh
sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-23.md |
  sed '1d;$d' | node --input-type=module-typescript
````
