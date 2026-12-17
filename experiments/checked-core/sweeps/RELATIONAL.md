# Replay the relational examples

Run both blocks at the repository root with Node 24. These are checks
of the existing Machine and verifier. The [design targets](../RELATIONAL-TARGETS.md)
describe a separate verifier that has yet to be built.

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
