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

## Review 24 and the hidden counts

From `experiments/checked-core` with the current relational modules
compiled in `$proofdir`, run the [Review 24 corpus](../REVIEW-24.md#appendix-comparison-harness)
and [visibility check](ModeVisibility.v).

```sh
JOBS=3 bash sweeps/Review24.sh "$proofdir"
```

The script uses the review's generator and expected totals. On refused
programs the reference interpreter reports an offending operation. The
corresponding comparison is against the **monitor**, which still checks
output promises. Accepted traces and the safety sweep use the public
evaluator. [Review24Checks.v](../Review24Checks.v) replaces the old
single cases with the revised diagnostics and erasure tests.

The corpus has 107,672 programs. All 74,552 accepted transparent queries
have exact counts. In the comparison using contracts of zero to
unbounded, 63 of those queries lose acceptance when definitions are
hidden. The last test keeps the directions fixed and checks that all
63 become acceptable with every definition still hidden if the oldest
generator, `fail | fail`, promises zero answers.

## Tuple patterns on the Machine

Run from the **repository root** using an absolute `proofdir` containing
`TuplePatternChecks.vo`. The Machine represents lists by nested pairs
ending in `()`. Coq uses flat lists of numbers. The script reads the
Machine's ordered answers, including duplicates, and turns them into
Coq assertions. The original 252 runs cover both directions of three
relations on every list over 1, 2 and 3 through length three, plus two
longer tails. Another 88 runs address a gap from Review 25. Three
clauses rotate a prefix of width three, each testing a different tag.
The checker must see that at most one succeeds, whether the tag is
first on the left or second on the right. Two extra inputs put the
sparse tag 100 on each side with a nonempty tail.

```sh
node --input-type=module > "$proofdir/TupleProbes.v" <<'TUPLES'
import assert from "node:assert/strict";
import { Machine, parse } from "./src/index.ts";

const tag = "tag(xs: any, ys: any) := exists h { ys = (h,xs); ((h = 1) | (h = 2)) };";
const twice = tag + " twice(xs: any, ys: any) := tag[xs,ys] | tag[xs,ys];";
const swap = "swap2(xs: any, ys: any) := (xs = (); ys = ()) | " +
  "(exists h { xs = (h, ()); ys = (h, ()) }) | " +
  "(exists a,b,t { xs = (a,(b,t)); ys = (b,(a,t)) });";
const rotate = "rotate(xs: any, ys: any) := " + [1,2,100].map(n =>
  "(exists a,b,t { xs = (" + n + ",(a,(b,t))); ys = (b,(" + n + ",(a,t))) })"
).join(" | ") + ";";
const nested = xs => xs.reduceRight((t, h) => "(" + h + ", " + t + ")", "()");
const list = xs => "[" + xs.join(";") + "]";
function read(text) {
  const xs = [...text.matchAll(/[0-9]+/g)].map(m => Number(m[0]));
  assert.equal(nested(xs), text);
  return "tupleRow " + list(xs);
}
const inputs = [[]];
for (let n = 1; n <= 3; n++) {
  for (const xs of inputs.filter(xs => xs.length === n - 1))
    for (const a of [1,2,3]) inputs.push([a,...xs]);
}
inputs.push(Array(16).fill(1), Array(32).fill(3));
console.log("Require Import TuplePatternChecks TuplePatterns ModeChecks. Import ListNotations.");
console.log(`
Definition rotateCase n := Def Transparent
  [Spec [true;true;true;false;false;false] 0 (Some 1);
   Spec [false;false;false;true;true;true] 0 (Some 1)]
  (Then (bindTo (Slot 0) n) (Then (bindTo (Slot 4) n)
    (Then (Eq (Slot 1) (Slot 5)) (Eq (Slot 2) (Slot 3))))).
Definition rotateLib := map rotateCase [1;2;100].
Definition rotate3 := TuplesOf [fwd 0 1;TuplePatternChecks.rev 0 1]
  [Pattern 3 3 Rest 0;Pattern 3 3 Rest 1;Pattern 3 3 Rest 2].
Example rotateBounds : certifyTuples rotateLib rotate3 = exact 0.
Proof. vm_compute. reflexivity. Qed.`);
let runs = 0;
for (const [src, name, coq, cases] of [
  [tag, "tag", "[pick Declared] tag", inputs],
  [twice, "twice", "[pick Declared] twiceTag", inputs],
  [swap, "swap2", "swapLib swapTwo", inputs],
  [rotate, "rotate", "rotateLib rotate3", [...inputs,[100,7,4,8],[4,100,7,8]]]
]) for (const xs of cases) for (const way of ["Forward", "Backward"]) {
  const args = way === "Forward" ? nested(xs) + ",r" : "r," + nested(xs);
  const query = src + " exists r { " + name + "[" + args + "]; r }";
  const result = new Machine(parse(query)).run();
  assert.equal(result.status, "complete", query);
  const answers = result.answers.map(a => read(a.text));
  console.log("Example tupleProbe" + ++runs + " : runTuples " + coq + " " + way +
    " " + list(xs) + " = " + list(answers) + ". Proof. vm_compute. reflexivity. Qed.");
}
assert.equal(runs, 340);
TUPLES
(cd "$proofdir" && coqc TupleProbes.v && coqchk -bytecode-compiler yes -silent TupleProbes)
```

## Review 25

Use an absolute `proofdir` from the [relational build](../RELATIONAL-TARGETS.md#try-the-checker).
Use separate directories for the Review 24 and 25 corpora since each
generates modules named `CmpBase` and `Cmp0` through `Cmp7` with
different expectations. Run from `experiments/checked-core`.

```sh
JOBS=3 bash sweeps/Review25.sh "$proofdir"
```

Append `numeric` or `tuple` for just that part. [The script](Review25.sh)
uses the [Review 25 appendix](../REVIEW-25.md#appendix-tests) with two
changes for tuple checking. The revised single examples are part of
[Review25Checks.v](../Review25Checks.v), leaving the appendix's
adversarial sweeps and law checks intact. The expected number of
definitions passing both observed ranges increases from 498 to 506.

- The numeric comparison runs 107,672 programs. The public evaluator
  runs 83,065 without a fault. All 74,552 accepted transparent queries
  have exact counts. [Open25.v](Open25.v) checks the additional split
  of 7,325 examples involving open returns.
- The tuple comparison checks 40,480 Machine runs and 36,432 count
  promises over 506 definitions. The count comparison allows uncertainty.
  A separate assertion checks acceptance of both observed ranges for
  **every** definition. The other sweeps check 11,088 candidate cases,
  agreement for 264 relations and the eight laws with problematic operands.

The numeric comparison uses the independent interpreter. To compare
it directly with the Machine, run the differential portion of the
[Review 23 script](../REVIEW-23.md#appendix-interpreter-and-tests) from
the repository root, as modified for the public evaluator. Expect
83,065 agreements. Stop before the old interpreter's assertions.

````sh
sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-23.md |
  sed '1d;$d' |
  sed '/throw new Refused("reject", "an arm returns/d; /const sortedClasses =/,$d' |
  node --input-type=module-typescript
````

## Recursive relations

From the repository root, use the same absolute `proofdir` with
`TupleCompositionChecks.vo` compiled.

```sh
node scripts/checked-recursive.ts > "$proofdir/RecursiveProbes.v"
(cd "$proofdir" && coqc RecursiveProbes.v && coqchk -bytecode-compiler yes -silent RecursiveProbes)
```

[checked-recursive.ts](../../../scripts/checked-recursive.ts) turns 1,869
completed Machine runs into Coq trace assertions.

- Append, repeated base, bit flip and swapped suffix each have 169 joins
  on lists through length two, 40 splits through length three and one
  split at length 12. The swapped suffix exercises a two-element
  prefix in the base.
- Repeated head has 169 joins and 40 splits. The long split is omitted
  because the answer count grows exponentially.
- The two stopping rules have 121 splits each, over 0, 1 and 2 through
  length four. These compare even the relation with a refuted count.
  The original append and transformation cases use 0, 1 and 7.
- Review 27 adds 256 runs. Try the repeated head with and without a
  three-element base clause that always fails. Each version has 32 splits
  (binary inputs through length four and `[1,2,3,0]`) and 96 joins on the
  same prefixes with three middle tuples. These compare raw evaluations,
  including joins outside the split-only declaration. They use a 100,000
  step allowance because the extra clause can take a four-element split
  past the default 10,000 steps. This checks ordered answers, leaving
  evaluation cost unconstrained.
- [Composed queries](../TUPLE-COMPOSITION.md) add 322 runs with the
  same 100,000 step allowance. Rotate uses all 121 inputs over 0, 1 and
  7 through length four, plus `[1,2,3]`. On the 40 inputs through length
  three we also rotate twice, rejoin in the original order, flip the bits
  of the suffix before joining, return two copies per cut and insert one
  of two tags. Each of these five queries has its own trace assertion
  per input.

A mismatch of order, multiplicity, contents or completion fails the
comparison. These finite tests complement the
[proofs for arbitrary lengths](../RECURSIVE-TUPLES.md).

## Review 26

Use the absolute `proofdir` from the [relational build](../RELATIONAL-TARGETS.md#try-the-checker).
Run from `experiments/checked-core`.

```sh
bash sweeps/Review26.sh "$proofdir"
```

[Review26.sh](Review26.sh) reuses the
[review's generator](../REVIEW-26.md#appendix-tests), replacing the
finite upper projection in its comparison with the equivalent optional
one. The single examples are now in [Review26Checks.v](../Review26Checks.v).
The replay keeps the adversarial candidate pool and request sets.
[Safety26.v](Safety26.v) shares each certificate across requests. Its
`same_inference` lemma checks the cached lookup against `inferRecursive`.
A missing result for an accepted direction also fails the test.

| Check                                                                        | Result                                                           |
| ---------------------------------------------------------------------------- | ---------------------------------------------------------------- |
| Machine on 30 relations, 52 joins and 40 splits each                         | 2,760 ordered traces agree                                       |
| 144 finite ranges per relation and direction                                 | All accepted proposals cover the observations across 8,640 tests |
| Relations with at least one accepted finite range in each direction          | 22 of 30                                                         |
| Both directions with safety alone                                            | 30 of 30                                                         |
| 71,280 candidate modes from 20 bases, 22 heads, 81 ranges and two directions | 5,044 accepted, previously 628                                   |
| All accepted modes on the sampled requests                                   | No faults, incomplete answers or count violations                |

[Coverage26.v](Coverage26.v) checks that the same eight rows lack a
verified finite range in each direction. This is a statement about
the proposed ranges. For a copying base and a doubled head the
[general proof](../Review26Checks.v) rules out any affine upper bound.

## Review 27

After the [relational build](../RELATIONAL-TARGETS.md#try-the-checker),
run from `experiments/checked-core`.

```sh
bash sweeps/Review27.sh "$proofdir"
```

[Review27.sh](Review27.sh) extracts the search from the
[review appendix](../REVIEW-27.md#appendix-tests). It keeps the original
unit relation private in this pool so that changing the examples to use
a transparent helper does not change the test. The single examples now
live in [Review27Checks.v](../Review27Checks.v).

[Outcomes27.v](Outcomes27.v) uses a successful certificate once per
declaration across its concrete requests. `cached_outcome` proves that
this computes the review's original outcome for every candidate.
The review's observation set is independent of the diagnostic budget.
It includes 160 joins and 121 splits, each tried in its own direction.

| Check                                                    | Result |
| -------------------------------------------------------- | -----: |
| 33 bases × 28 heads × 39 contracts × 2 directions        | 72,072 |
| Accepted, all sampled calls within their declared bounds | 10,993 |
| Accepted with a bad sampled call                         |      0 |
| Rejected with a real witness                             | 57,887 |
| Rejected with a bad witness                              |      0 |
| Unproved                                                 |  3,192 |
| Other                                                    |      0 |

These totals exercise the default list of requests. The
[coherence theorem](../TupleCertificates.v) covers any shared list
under its component and visibility assumptions. The finite sweep
also includes hidden definitions.

## Review 28

Use the [relational build](../RELATIONAL-TARGETS.md#try-the-checker).
In the experiment directory run the following command.

```sh
bash sweeps/Review28.sh "$proofdir"
```

The replay extracts both searches from the [review](../REVIEW-28.md).
[Outcomes28.v](Outcomes28.v) shares the declaration check across the
363 requests for each accepted declaration. `cached_reports` proves
that the original and cached checks flag exactly the same declarations
in the same order. Both final statements are the reviewer's. Coq
checks the totals and `coqchk` rechecks the proofs. Of 110,160 candidate declarations, 2,116 pass,
including 12 that require the hint. No checked declaration breaks
its promise on the tested inputs. Of 21,881 pipelines, 1,290 pass
at some tested size. No accepted summary is broken by a tested run.
This reproduces the original `analyzeQuery` experiment. The newer
structural checks, the individual examples, the proof ruling out every
old hint for the last element and the new private starts are in
[Review28Checks.v](../Review28Checks.v).

## First-order recursion

From the repository root, after the relational build, run

```sh
node scripts/checked-first-order.ts > "$proofdir/Orders.v"
(cd "$proofdir" && coqc Orders.v && coqchk -bytecode-compiler yes -silent Orders)
```

[checked-first-order.ts](../../../scripts/checked-first-order.ts)
produces 818 assertions. Each Machine run must finish within 400,000
steps. The assertions compare all returned rows in order, including
duplicates. Flat tuples in the Coq model use the existing nested pair
encoding on the Machine.

- For each of the 40 tuples over 0, 1 and 7 through length three and
  the extra tuple `[1,2,3]`, compare splitting, reverse, filtering
  zeros, length, sum, the two-call recurrence, rotate and rotateSuffix.
  Compare append and reverse with an accumulator on the same inputs
  paired with each of three second arguments. These 574 comparisons
  use [the first-order language](../FIRST-ORDER.md).
- For the 121 tuples through length four and `[1,2,3]`, compare
  splitting off the last element and moving it to the front. These
  244 runs use the earlier traversal and composition models.

The Machine uses positive and zero guards on naturals in the filter.
The comparisons test specific encodings. They do not prove a general
translation from Funl.
