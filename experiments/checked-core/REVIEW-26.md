# Twenty-sixth review, of the recursive tuples and the answer to REVIEW-25 at b95daf1

A check of what `b95daf1` adds to the relational experiment:

- recursion on tuples: [RECURSIVE-TUPLES.md](RECURSIVE-TUPLES.md),
  [TupleRecursion.v](TupleRecursion.v),
  [TupleRecursiveAgreement.v](TupleRecursiveAgreement.v),
  [TupleRecursiveChecks.v](TupleRecursiveChecks.v) and
  [TupleBridge.v](TupleBridge.v);
- tuple clauses checked on one shared input:
  [TupleSamples.v](TupleSamples.v), the rewritten
  [TuplePatterns.v](TuplePatterns.v) and
  [TuplePrecision.v](TuplePrecision.v);
- in the numeric part, a new enumeration of cases
  ([ModeCases.v](ModeCases.v)), a hint beside "unproved"
  ([ModeChecker.v](ModeChecker.v)) and
  [ModeSpecialise.v](ModeSpecialise.v);
- [Review25Checks.v](Review25Checks.v), the replay
  [sweeps/Review25.sh](sweeps/Review25.sh) and the Machine comparison
  [scripts/checked-recursive.ts](../../scripts/checked-recursive.ts);
- the revised notes and the "Follow-up to Review 25" in
  [docs/departures.md](../../docs/departures.md#relational-experiment).

[REVIEW-25.md](REVIEW-25.md) covers the commit before.

The decisions recorded in `docs/departures.md` are the owner's. This
review takes them as given and checks that the Coq model does what they
say. `4bd8780` is still not reviewed, by the owner's choice. Its modules
are part of the build below and compile.

The short version:

- The commit builds under Coq 8.16.1 and 8.18.0 with no axiom.
- I found no soundness problem, in the recursion, in the rewritten
  tuple checker or in the new enumeration of numeric cases.
- Every finding of REVIEW-25 is answered. Finding 3 (one relation, two
  verdicts) is answered by a theorem.
- The recursive checker is sound for every input, with no fuel. Its
  limits are of precision: the spelling of a component can decide the
  verdict (finding 1), a relation whose count doubles gets no
  certificate at all (finding 2), a count that depends on more than the
  length stays loose (finding 3), and a false promise reads "unproved"
  (finding 4).

I adopted nothing. The tests are in the
[appendix](#appendix-tests). Coq checks every total.

## Verified

- **Build.** The recipe of the README passes under Coq 8.16.1 and under
  8.18.0: 152 modules, 819 statements reported as closed under the
  global context, no axiom, and the kernel check `coqchk` passes.
- **The agent's replays.** `sweeps/Review25.sh` and `sweeps/Review24.sh`
  pass (Coq 8.18.0). The second matters because the enumeration of
  numeric cases changed underneath it. See
  [the note on the replay](#the-replay-of-review-25).
- **The agent's Machine comparisons.** 630 runs of three recursive
  relations and 340 runs of four tuple relations become Coq examples.
  They compile and pass `coqchk` (Coq 8.18.0).
- **The three "try" blocks.** They print what the three notes say.
- **Links.** The 236 relative links and anchors of the three notes, the
  replay file, the README and `docs/departures.md` resolve.
- **The record of the decisions.** The block "Follow-up to Review 25" is
  implemented as written.
- **The notes against the Coq source.** Each claim that names a theorem
  or an example matches it.
- **Cost.** A relation with three inputs and the literal 1000 certifies
  in 0.005 s. REVIEW-24 estimated a billion cases for it.

The tests of the appendix, at `b95daf1`:

| Test                                             |                     Size | Result                                                                                                                         |
| ------------------------------------------------ | -----------------------: | ------------------------------------------------------------------------------------------------------------------------------ |
| Recursive relations against the Machine          | 30 relations, 2,760 runs | Every run gives the same answers in the same order in Coq and on the Machine, joining and splitting.                           |
| Count promises against the Machine's counts      |           8,640 promises | Every accepted promise contains every count the Machine gave. 8 relations have no accepted promise in either direction.        |
| Search for a counterexample to `recursive_sound` |        71,280 candidates | 628 accepted. None faults, returns an unbound element or leaves its promise on a join of up to three or a split of up to four. |

The first two rows are new evidence. The last one only confirms that
the theorem says what I read in it.

## What the commit adds

A family of relations on three tuples. `B` and `H` are tuple relations
of the earlier layer.

```text
R([], y, z)           if B(y, z)
R(a :: x, y, b :: z)  if H([a], [b]), R(x, y, z)
```

It runs in two directions. Joining takes `x` and `y` and returns `z`.
Splitting takes `z` and returns every pair `x`, `y`. With `B` and `H`
both "the two tuples are equal", this is append. A promise is a pair of
lines `a + b·n`, a smallest and a largest number of answers, where `n`
is the length of the tuple the direction consumes.

## What the new theorems say

In plain words, with nothing left out.

- **`recursive_sound`.** No hypothesis, no fuel. For every request: if
  the checker returns bounds, the run has no fault, every tuple it
  returns is fully bound, and the number of answers is within the
  bounds. The proof is an induction on the input tuple.
- **`recursive_agreement`.** If both directions are accepted: the number
  of times `z` is returned when joining `x` and `y` is the number of
  times the pair `x`, `y` is returned when splitting `z`. It says
  nothing about the order of different answers.
- **`append_forward`, `append_backward`, `every_cut_once`, `reappend`.**
  For append and every tuple: joining gives the concatenation once.
  Splitting a tuple of length `n` gives its `n+1` cuts, shortest first
  part first. Joining any of them gives the tuple back.
- **`TupleBridge.v`.** Both directions of this append give the answers
  of the two older ground programs, when those get enough fuel.
- **`transparent_counts`.** For tuple patterns over a certified numeric
  library whose bodies are all transparent: a promised count is
  accepted exactly when it holds for every input. `clause_coherence`
  follows: two ways to write the clauses that give the same number of
  answers on every input get the same verdict.
- **`no_interval_only_checker`.** No sound checker that sees only the
  mode tables of the two guards can accept "at most one answer" for
  `flip` written as two clauses. Another pair of guards has the same
  tables and gives two answers.
- **`accepted_directions_agree`.** Agreement between the two directions
  of a tuple pattern now needs only that both are accepted. The third
  mode, with everything known, is no longer required.
- **`public_rejected_definition`.** The witness of a rejected numeric
  definition is now stated on the evaluator that runs bodies alone.

## What happened to the findings of REVIEW-25

| Finding of REVIEW-25                               | At `b95daf1`                                                                                                                                              |
| -------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 1. The note counts the old programs                | Answered. The note gives 83,065, 8,513 and 24,607, with the example. `sweeps/Open25.v` splits the 7,325.                                                  |
| 2. After a hidden call everything reads unproved   | Answered. The verdict is unchanged. `explainQuery` returns it with a possible cause. The sentence in `docs/departures.md` is corrected.                   |
| 3. One tuple relation, two spellings, two verdicts | Answered, by checking all clauses on one input and by `transparent_counts`. The 8 definitions of my test are accepted. With hidden guards it is unproved. |
| 4. Where the tuple layer stops                     | Recursion is added as a separate family. A tuple pattern now looks into a transparent body. Composing tuple goals in a query is listed as open.           |
| 5. Cost                                            | Answered. The cases follow the number of different constants, not their size.                                                                             |

Two items of my "not checked" list are also settled:
`public_rejected_definition` and `accepted_directions_agree`.

## Findings

### 1. The spelling of a component can decide the verdict

Append can be written with two heads that do the same thing.

```text
append(a :: x, y, b :: z)  if  the tuple [a] is the tuple [b],  append(x, y, z)
append(a :: x, y, b :: z)  if  a = b,                           append(x, y, z)
```

The commit uses the first: `H` copies a tuple of any length. With it,
append is accepted with exactly one answer when joining and exactly
`n+1` when splitting. With the second, `H` relates one element to one
element. The two give the same run on every request
(`two_heads_one_append` in the appendix). The checker accepts the
exact counts for the first and reports the second as unproved. For the
second it proves only "at most one" and "between 1 and `n+1`"
(`the_head_is_judged_on_every_tuple`).

The cause: the checker reads the promise written on `H`, and that
promise has to hold for tuples of every length. "One element to one
element" gives no answer on an empty tuple, so its promise is 0 to 1.
The recursion only ever gives `H` a tuple of one element, where it
always succeeds once.

The written promise decides even when nothing is hidden. Append with
its base promised "0 to 1 answers" instead of "exactly 1" is unproved
too (`the_written_interval_decides`). The tuple layer below looks into
transparent bodies since this commit. The recursive layer does not look
into its components.

This is the kind of result the owner asked to avoid: two programs with
the same meaning and different verdicts. Judging `H` on tuples of one
element would remove the first case.

### 2. A relation whose count doubles gets no certificate

```text
R(a :: x, y, b :: z)  if  (b = a | b = a),  R(x, y, z)
```

With two answers for each element, joining a tuple of length `n` gives
`2^n` answers. A promise needs a line as its largest count, and no line
stays above `2^n`. Of 625 ranges, none is accepted in either direction
(`doubling_has_no_contract`).

The run is as safe as append: no fault, every answer fully bound. But
"no fault" is only certified together with a count, so nothing can be
said about this relation. In the generated test, 8 of the 30 relations
are in this position. The numeric contracts allow "no largest count".
The recursive ones do not.

### 3. A count that depends on more than the length stays loose

```text
R([], [], [])
R(a :: x, y, a :: z)  if  R(x, y, z)
```

Splitting `z` has exactly one answer, `x = z` and `y = []`, for every
tuple (`whole_has_one_split`). The checker proves only "between 0 and
`n+1`" (`one_split_is_unproved`).

The cause: the base succeeds only when the rest of the tuple is empty.
Its promise, 0 to 1, forgets when. The recursion offers the base once
at every position, so the checker adds one possible answer per
position. Only the last position can succeed.

### 4. A false promise reads "unproved"

"Splitting with append gives exactly one answer" is false: splitting
`[1]` gives two. The checker reports unproved
(`a_false_promise_is_unproved`). The note says that a failed induction
check gives unproved.

The numeric layer and the tuple patterns report a false count as
rejected, with an input that shows it. Here a small input would show it
too. So the same mistake has two words, depending on the layer.

### 5. Smaller points

- **A hint can name what no body reaches.** For
  `pick[1]; pick[2]; pick[3]; read x` with hidden `pick`, the hint is
  "bad read". `impossible_read` proves that no certified body reaches
  that read (`a_hint_is_not_evidence`). The note says that a hint is
  not evidence.
- **The family is fixed syntax.** A recursive relation has exactly
  these two clauses. It cannot be called from a query, from a tuple
  pattern or from another recursive relation. The note says so.
- **Cost still grows with the number of different constants.** A
  relation with four inputs and 16 different literals takes 1.3 s to
  certify, against 0.05 s with 8. The note says so.

<a id="the-replay-of-review-25"></a>**The replay of REVIEW-25.**
`sweeps/Review25.sh` runs the appendix of REVIEW-25 with two changes.
It removes the single examples whose values changed, and
`Review25Checks.v` restates each with its new value. It changes the
expected total of the tuple test from 498 exact ranges and 8 unproved
to 506 and 0. Both are fair: the second is the improvement that
`transparent_counts` proves. The numeric totals are unchanged.

## For the owner

1. Finding 1: decide whether `H` should be judged on tuples of one
   element, and whether the recursive layer should look into
   transparent components as the tuple layer now does.
2. Finding 2: decide whether "no fault, every answer bound" should be
   certifiable without a largest count.
3. Findings 3 and 4 are limits to record. For finding 4, running a
   false promise on small inputs would give a witness and the word
   "rejected".
4. Contract shapes were an open question. This commit takes one
   position on it: lines in the length of one tuple.
5. Still open from earlier reviews: the demand policy under `One`, and
   how widely to state the sharing guarantee.

## Not checked

- `4bd8780` beyond the fact that its modules compile.
- The agent's replays and Machine comparisons under Coq 8.16.1.
- A search for a counterexample to the rewritten tuple checker. I
  relied on `samples_cover`, on `tuple_sound` and on the replay of the
  506 definitions.
- The proofs inside `TupleBridge.v` and `ModeSpecialise.v`, beyond their
  statements and the fact that they compile with no axiom.
- The count of 8,910,720 rows that the note gives for the old
  enumeration.
- Recursive relations whose components have fronts wider than one
  element, against the Machine.
- The rewriter of Essential Verse. Its behaviour is taken from funl's
  documents.
- The README beyond its new paragraphs, its links and its build recipe.

## Appendix: tests

Run from the root of the repository:

````sh
proofdir=$(mktemp -d)
cp experiments/checked-core/Mode*.v experiments/checked-core/Review2[45]Checks.v \
  experiments/checked-core/Tuple*.v "$proofdir/"
sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-26.md |
  sed '1d;$d' | proofdir="$proofdir" node --input-type=module-typescript
(
  set -e
  cd "$proofdir"
  for m in Core Counts Frames Cases Checker Sound Overlay Agreement Erasure Evidence Checks
  do
    coqc "Mode$m.v"
  done
  coqc Review24Checks.v
  coqc ModeSpecialise.v
  coqc TupleSamples.v
  coqc TuplePatterns.v
  coqc TuplePrecision.v
  coqc TuplePatternAgreement.v
  coqc TuplePatternChecks.v
  coqc Review25Checks.v
  coqc TupleRecursion.v
  coqc TupleRecursiveAgreement.v
  coqc TupleRecursiveChecks.v
  coqc RecBase.v
  for k in 0 1 2 3 4 5
  do
    coqc "Rec$k.v"
  done
  coqc RecTotal.v
  coqc Probes26.v
  coqchk -bytecode-compiler yes -silent RecTotal Rec0 Rec1 Rec2 Rec3 Rec4 Rec5 Probes26
)
````

The script prints `30 recursive relations, 2760 Machine runs`. The Coq
part takes about four minutes. It prints `Closed under the global
context` for the modules of the commit and nothing else when it
succeeds. All of it was compiled and checked with `coqchk` under Coq
8.16.1 and 8.18.0.

How to read the files:

- `RecBase.v` holds seven numeric relations. The script combines five
  base cases `B` with six head relations `H`. For each of the 30
  relations it writes the recursive program in Funl, with tuples as
  nested pairs, and runs it on the Machine: 52 joins of tuples over 1,
  2 and 3, and the 40 splits of tuples of up to three elements.
  `Rec0.v` to `Rec5.v` state, one example per relation, that
  `runRecursive` gives the same ordered answers.
- `RecTotal.v` takes the smallest and largest number of answers the
  Machine gave at each length, and asks the checker about 144 ranges
  for each relation and direction. The example `totals` reads: every
  component certifies, 30 relations, 144 ranges, 30 relations where
  every accepted range contains every count of the Machine, 22 with an
  accepted range when joining, 22 when splitting.
- `Probes26.v` holds the single programs of the findings and the search
  of the last row.

```ts
// REVIEW-26. Run from the root of the repository with proofdir set to the
// directory that holds the compiled modules.
//
// Part 1 generates recursive relations from five base cases and six head
// relations, runs each on the Machine in both directions and writes the
// answers as Coq assertions about runRecursive (RecBase.v, Rec0.v to Rec5.v)
// and about certifyRecursive (RecTotal.v).
// Part 2 writes Probes26.v, the single programs of the findings and a search
// for a counterexample to recursive_sound.
import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import { Machine, parse } from "./src/index.ts";

const proofdir = process.env["proofdir"];
assert.ok(proofdir, "set proofdir to the directory that holds the compiled modules");

// ---------------------------------------------------------------- Part 1

const pick = (a: string) => `((${a} = 1) | (${a} = 2))`;
// The numeric library, by index.
const library = [
  "Def Declared [Spec [] 1 (Some 1)] Skip",
  "pick Declared",
  "Def Transparent [io 1 1; oi 1 1; ii 0 1] (Eq x y)",
  "Def Transparent [io 0 1; oi 0 1; ii 0 1] (to 1 2)",
  "Def Transparent [io 0 1; oi 0 1; ii 0 1] (to 2 1)",
  "Def Transparent [io 0 1; oi 0 1; ii 0 1] (Or (to 1 2) (to 2 1))",
  "Def Transparent [Spec [false;false] 4 (Some 4); Spec [true;true] 0 (Some 1); io 0 2; oi 0 2] " +
    "(Then (offer 1 2) (Or (bindTo y 1) (bindTo y 2)))",
];
// A component: its clauses, its tight contract in both directions, its Funl text.
type Part = { name: string; rules: string; modes: string; funl: string };
// B(ys, zs)
const bases: Part[] = [
  { name: "copy", rules: "[Pattern 0 0 Rest 0]", modes: "[fwd 1 1; back 1 1]", funl: "zs = ys" },
  {
    name: "copyTwice",
    rules: "[Pattern 0 0 Rest 0; Pattern 0 0 Rest 0]",
    modes: "[fwd 2 2; back 2 2]",
    funl: "((zs = ys) | (zs = ys))",
  },
  {
    name: "bothEmpty",
    rules: "[Pattern 0 0 End 0]",
    modes: "[fwd 0 1; back 0 1]",
    funl: "(ys = (); zs = ())",
  },
  {
    name: "tagged",
    rules: "[Pattern 0 1 Rest 1]",
    modes: "[fwd 2 2; back 0 1]",
    funl: `(exists h { zs = (h, ys); ${pick("h")} })`,
  },
  { name: "never", rules: "[]", modes: "[fwd 0 0; back 0 0]", funl: "fail" },
];
// H([a], [b])
const heads: Part[] = [
  { name: "copy", rules: "[Pattern 0 0 Rest 0]", modes: "[fwd 1 1; back 1 1]", funl: "b = a" },
  { name: "same", rules: "[Pattern 1 1 End 2]", modes: "[fwd 0 1; back 0 1]", funl: "a = b" },
  {
    name: "flipTwoClauses",
    rules: "[Pattern 1 1 End 3; Pattern 1 1 End 4]",
    modes: "[fwd 0 1; back 0 1]",
    funl: "((a = 1; b = 2) | (a = 2; b = 1))",
  },
  {
    name: "flipOneClause",
    rules: "[Pattern 1 1 End 5]",
    modes: "[fwd 0 1; back 0 1]",
    funl: "((a = 1; b = 2) | (a = 2; b = 1))",
  },
  {
    name: "anyPair",
    rules: "[Pattern 1 1 End 6]",
    modes: "[fwd 0 2; back 0 2]",
    funl: `(${pick("a")}; ${pick("b")})`,
  },
  {
    name: "copyTwice",
    rules: "[Pattern 0 0 Rest 0; Pattern 0 0 Rest 0]",
    modes: "[fwd 2 2; back 2 2]",
    funl: "((b = a) | (b = a))",
  },
];

const nested = (xs: number[]) => xs.reduceRight<string>((t, h) => `(${h}, ${t})`, "()");
const list = (xs: (number | string)[]) => "[" + xs.join(";") + "]";
function tuple(text: string): string {
  const values = [...text.matchAll(/[0-9]+/g)].map((m) => Number(m[0]));
  assert.equal(nested(values), text);
  return `(ground ${list(values)})`;
}
/** Splits the text of a pair of tuples at its top-level comma. */
function pair(text: string): string {
  let depth = 0;
  for (let i = 1; i < text.length - 1; i++) {
    if (text[i] === "(") depth++;
    if (text[i] === ")") depth--;
    if (text[i] === "," && depth === 0)
      return `Parts ${tuple(text.slice(1, i))} ${tuple(text.slice(i + 2, -1))}`;
  }
  throw new Error("expected a pair of tuples: " + text);
}
/** Every list over 1, 2 and 3 of at most the given length, shortest first. */
function upTo(length: number): number[][] {
  const all: number[][] = [[]];
  for (let n = 1; n <= length; n++) {
    for (const tail of all.filter((t) => t.length === n - 1)) {
      for (const h of [1, 2, 3]) all.push([h, ...tail]);
    }
  }
  return all;
}
function run(source: string): string[] {
  const result = new Machine(parse(source)).run();
  assert.equal(result.status, "complete", source);
  return result.answers.map((a) => a.text);
}

const chunks = 6;
const files = Array.from({ length: chunks }, () => [
  "Require Import RecBase. Import ListNotations.",
]);
const observed: string[] = [];
let runs = 0;
let index = 0;
for (const base of bases) {
  for (const head of heads) {
    const source =
      `rel(xs: any, ys: any, zs: any) := (xs = (); ${base.funl}) | ` +
      `(exists a,b,t,r { xs = (a, t); zs = (b, r); ${head.funl}; rel[t, ys, r] });\n`;
    const relation = `(Recur (TuplesOf ${base.modes} ${base.rules}) (TuplesOf ${head.modes} ${head.rules})`;
    const lines = files[index % chunks]!;
    // counts[direction][n] = smallest and largest number of answers at size n
    const counts: Map<number, [number, number]>[] = [new Map(), new Map()];
    const note = (direction: number, n: number, count: number) => {
      const seen = counts[direction]!.get(n) ?? [count, count];
      counts[direction]!.set(n, [Math.min(seen[0], count), Math.max(seen[1], count)]);
    };
    const requests: string[] = [];
    const expected: string[] = [];
    for (const xs of upTo(2)) {
      for (const ys of upTo(1)) {
        const got = run(`${source}exists z { rel[${nested(xs)}, ${nested(ys)}, z]; z }`);
        runs++;
        note(0, xs.length, got.length);
        requests.push(`Join ${list(xs)} ${list(ys)}`);
        expected.push(list(got.map((t) => "Built " + tuple(t))));
      }
    }
    for (const zs of upTo(3)) {
      const got = run(`${source}exists x, y { rel[x, y, ${nested(zs)}]; (x, y) }`);
      runs++;
      note(1, zs.length, got.length);
      requests.push(`Split ${list(zs)}`);
      expected.push(list(got.map(pair)));
    }
    lines.push(
      `Example r${index} : map (runRecursive lib ${relation} None None)) ${list(requests)} = ${list(expected)}.`,
      "Proof. vm_compute. reflexivity. Qed.",
    );
    const table = (m: Map<number, [number, number]>) =>
      list([...m.entries()].map(([n, [lo, hi]]) => `(${n},${lo},${hi})`));
    observed.push(
      `(TuplesOf ${base.modes} ${base.rules}, TuplesOf ${head.modes} ${head.rules}, ${table(counts[0]!)}, ${table(counts[1]!)})`,
    );
    index++;
  }
}

const baseFile = `Require Export TupleRecursiveAgreement TuplePatternChecks ModeChecks.
Import ListNotations.
Definition io l u := Spec [true;false] l (Some u).
Definition oi l u := Spec [false;true] l (Some u).
Definition ii l u := Spec [true;true] l (Some u).
Definition back l u := oi l u.
Definition to a b := Then (bindTo x a) (bindTo y b).
Definition lib := ${list(library)}.
Example library_certified : certify lib = exact 0. Proof. vm_compute. reflexivity. Qed.
`;
const totals = `Require Import RecBase NArith. Import ListNotations.
(* Each row: B, H, then for the forward and the backward direction the
   smallest and largest number of answers the Machine gave at each size. *)
Definition sizes := list (nat * nat * nat).
Definition observed : list (tupleDefinition * tupleDefinition * sizes * sizes) := ${list(observed)}.
Definition componentsCertify :=
  forallb (fun r => let '(b,h,_,_) := r in ok (certifyTuples lib b) && ok (certifyTuples lib h)) observed.
Definition lines := flat_map (fun i => map (Line i) [0;1;2]) [0;1;2;3].
Definition ranges := flat_map (fun l => map (Between l) lines) lines.
Definition claim b h (w:way) r :=
  certifyRecursive lib (match w with
    | Forward => Recur b h (Some r) None
    | Backward => Recur b h None (Some r) end).
Definition contains r (seen:sizes) :=
  forallb (fun '(n,lo,hi) => (atSize (minimum r) n <=? lo) && (hi <=? atSize (maximum r) n)) seen.
(* An accepted claim contains every count the Machine gave. *)
Definition honest b h w seen :=
  forallb (fun r => if ok (claim b h w r) then contains r seen else true) ranges.
Definition accepted b h w := length (filter (fun r => ok (claim b h w r)) ranges).
Definition row (r:tupleDefinition * tupleDefinition * sizes * sizes) :=
  let '(b,h,f,k) := r in
  (honest b h Forward f && honest b h Backward k, accepted b h Forward, accepted b h Backward).
Definition rows := Eval vm_compute in map row observed.
Example totals :
  (componentsCertify, length rows, length ranges,
   length (filter (fun '(h,_,_) => h) rows),
   length (filter (fun '(_,f,_) => 0 <? f) rows),
   length (filter (fun '(_,_,k) => 0 <? k) rows))
  = (true, 30, 144, 30, 22, 22).
Proof. vm_compute. reflexivity. Qed.
`;
// ---------------------------------------------------------------- Part 2
const probes = `(* The single programs of REVIEW-26. *)
Require Import TupleRecursiveChecks TupleRecursiveAgreement TuplePatternChecks ModeChecks.
Require Import ModeEvidence Review24Checks Review25Checks NArith.
Import ListNotations.

(* Finding 1. Two spellings of the head of append. appendRel copies a whole
   tuple. Here the head says: one element on the left equals one on the right. *)
Definition same := Def Transparent [io 1 1; oi 1 1; ii 0 1] (Eq x y).
Definition sameLib := [unchanged; same].
Definition oneElement := [Pattern 1 1 End 1].
Definition appendBy modes := Recur (copyAt 0) (TuplesOf modes oneElement).
Definition usual := [fwd 0 1; back 0 1].
Example the_head_is_judged_on_every_tuple :
  certifyTuples sameLib (TuplesOf [fwd 1 1; back 1 1] oneElement) = Problem CountViolation /\\
  certifyTuples sameLib (TuplesOf usual oneElement) = exact 0 /\\
  certifyRecursive sameLib (appendBy usual (Some (exactlyLine oneAnswer)) None)
    = Problem Inconclusive /\\
  certifyRecursive sameLib (appendBy usual None (Some (exactlyLine splits)))
    = Problem Inconclusive /\\
  certifyRecursive sameLib
    (appendBy usual (Some (Between (Line 0 0) oneAnswer)) (Some (Between oneAnswer splits)))
    = exact 0 /\\
  certifyRecursive appendLib appendRel = exact 0.
Proof. vm_compute. repeat split. Qed.
Theorem two_heads_one_append q :
  runRecursive sameLib (appendBy [] None None) q = runRecursive appendLib appendRel q.
Proof.
  destruct q as [xs ys|xs]; cbn [runRecursive]; induction xs as [|a xs IH];
    try reflexivity; cbn [traverse]; rewrite IH; reflexivity.
Qed.
(* The same append with its base promised to give 0 to 1 answers. *)
Definition looseCopy := TuplesOf usual [Pattern 0 0 Rest 0].
Example the_written_interval_decides :
  certifyTuples appendLib looseCopy = exact 0 /\\
  certifyRecursive appendLib
    (Recur looseCopy (copyAt 0) (forwardMode appendRel) (backwardMode appendRel))
    = Problem Inconclusive.
Proof. vm_compute. repeat split. Qed.

(* Finding 2. Two answers for each element. *)
Definition twoHeads := TuplesOf [fwd 2 2; back 2 2] [Pattern 0 0 Rest 0; Pattern 0 0 Rest 0].
Definition someLines := flat_map (fun i => map (Line i) [0;1;2;3;4]) [0;1;2;3;4].
Definition someRanges := flat_map (fun l => map (Between l) someLines) someLines.
Definition acceptedRanges (claim:range -> recursive) :=
  length (filter (fun r => ok (certifyRecursive appendLib (claim r))) someRanges).
Definition doubling := Recur (copyAt 0) twoHeads None None.
Example doubling_has_no_contract :
  certifyTuples appendLib twoHeads = exact 0 /\\ length someRanges = 625 /\\
  acceptedRanges (fun r => Recur (copyAt 0) twoHeads (Some r) None) = 0 /\\
  acceptedRanges (fun r => Recur (copyAt 0) twoHeads None (Some r)) = 0 /\\
  map (fun xs => length (runRecursive appendLib doubling (Join xs [])))
    [[]; [1]; [1;1]; [1;1;1]] = [1; 2; 4; 8].
Proof. vm_compute. repeat split. Qed.

(* Finding 3.  R([], [], []).  R(a :: x, y, a :: z) if R(x, y, z). *)
Definition bothEmpty := TuplesOf usual [Pattern 0 0 End 0].
Definition whole b := Recur bothEmpty (copyAt 0) None b.
Example one_split_is_unproved :
  certifyTuples appendLib bothEmpty = exact 0 /\\
  certifyRecursive appendLib (whole (Some (exactlyLine oneAnswer))) = Problem Inconclusive /\\
  certifyRecursive appendLib (whole (Some (Between (Line 0 0) oneAnswer)))
    = Problem Inconclusive /\\
  certifyRecursive appendLib (whole (Some (Between (Line 0 0) splits))) = exact 0.
Proof. vm_compute. repeat split. Qed.
Theorem whole_has_one_split zs :
  runRecursive appendLib (whole None) (Split zs) = [Parts (ground zs) []].
Proof.
  cbn [runRecursive]. induction zs as [|a zs IH]; [reflexivity|].
  cbn [traverse]. rewrite IH. reflexivity.
Qed.

(* Finding 4. A false promise. The tuple layer rejects one, with a witness. *)
Example a_false_promise_is_unproved :
  certifyRecursive appendLib
    (Recur (copyAt 0) (copyAt 0) None (Some (exactlyLine oneAnswer))) = Problem Inconclusive /\\
  runRecursive appendLib appendRel (Split [1]) = [Parts [] [Some 1]; Parts [Some 1] []] /\\
  certifyTuples swapLib (TuplesOf [fwd 1 1] [Pattern 2 2 Rest 2]) = Problem CountViolation.
Proof. vm_compute. repeat split. Qed.

(* Finding 5. The hint beside an uncertain path. *)
Example a_hint_is_not_evidence :
  explainQuery [pick Declared] guarded3 fresh = (Problem UncertainPath, Some BadRead) /\\
  run (program [pick Declared]) guarded3 fresh = [] /\\
  explainQuery [q; pick Declared] (Then (Call 1 [Lit 1]) qy) pair
    = (Problem UncertainPath, Some MissingMode) /\\
  explainQuery [q; pick Declared] (Then (Call 1 [x]) qy) pair = (Problem MissingMode, None) /\\
  explainQuery [pick Declared] allBad pair = (Problem UncertainPath, Some BadRead).
Proof. vm_compute. repeat split. Qed.

(* A search for a counterexample to recursive_sound. Every base and head
   below that certifies, with 81 ranges and both directions. An accepted
   relation is run on every Join whose first tuple has up to three elements
   and on every Split of a tuple of up to four, over 0, 1 and 7. *)
Definition twice := Def Transparent [io 2 2; oi 2 2; ii 0 2] (Or (Eq x y) (Eq x y)).
Definition lib : list definition :=
  [unchanged; atMostOne (to 0 1); atMostOne (to 1 0); same; twice; pick Declared].
Definition tables : list (list contract) :=
  [[fwd 1 1; back 1 1]; usual; [fwd 0 2; back 0 2]; [fwd 2 2; back 2 2];
   [Spec [true;false] 0 None; Spec [false;true] 0 None]].
Definition headRules : list (list clause) :=
  [[Pattern 0 0 Rest 0]; [Pattern 1 1 Rest 1]; [Pattern 1 1 End 3]; [Pattern 1 1 Rest 4];
   [Pattern 0 0 End 0]; [Pattern 1 1 Rest 1; Pattern 1 1 Rest 2];
   [Pattern 0 0 Rest 0; Pattern 1 1 End 3]; [Pattern 1 1 Rest 2; Pattern 1 1 Rest 2];
   [Pattern 2 2 Rest 0; Pattern 1 1 Rest 3]].
Definition baseRules : list (list clause) :=
  [[Pattern 0 0 Rest 0]; [Pattern 0 0 End 0]; [Pattern 1 1 Rest 1]; [Pattern 0 1 Rest 5];
   [Pattern 0 0 Rest 0; Pattern 0 0 Rest 0]; [Pattern 0 0 End 0; Pattern 1 1 Rest 3];
   [Pattern 0 1 Rest 5; Pattern 0 0 End 0]; [Pattern 1 0 Rest 0]].
Definition certified rules := filter (fun d => ok (certifyTuples lib d))
  (flat_map (fun r => map (fun t => TuplesOf t r) tables) rules).
Definition lines := flat_map (fun a => map (Line a) [0;1;2]) [0;1;2].
Definition ranges := flat_map (fun a => map (Between a) lines) lines.
Definition candidates := flat_map (fun b => flat_map (fun h => flat_map (fun r =>
   [(Recur b h (Some r) None, Forward); (Recur b h None (Some r), Backward)]) ranges)
   (certified headRules)) (certified baseRules).
Fixpoint lists (values:list nat) (n:nat) : list (list nat) :=
  match n with
  | 0 => [[]]
  | S k => lists values k ++ flat_map (fun l => map (fun a => a::l) values)
             (filter (fun l => length l =? k) (lists values k))
  end.
Definition inRange l (u:option nat) n :=
  (l <=? n) && match u with Some m => n <=? m | None => true end.
Definition valid w (a:solution) :=
  match w, a with
  | Forward, Built z => forallb present z
  | Backward, Parts p m => forallb present p && forallb present m
  | _, _ => false
  end.
Definition requests w :=
  match w with
  | Forward => flat_map (fun xs => map (Join xs) [[]; [0]; [1;7]]) (lists [0;1;7] 3)
  | Backward => map Split (lists [0;1;7] 4)
  end.
Definition wrong (c:recursive * way) :=
  let '(d,w) := c in
  existsb (fun r => match inferRecursive lib d r with
    | Problem _ => false
    | Bounds l u => let t := runRecursive lib d r in
        negb (forallb (valid w) t && inRange l u (length t))
    end) (requests w).
Definition accepted := filter (fun c => ok (certifyRecursive lib (fst c))) candidates.
Example no_accepted_recursive_relation_breaks_its_promise :
  (N.of_nat (length (certified baseRules)), N.of_nat (length (certified headRules)),
   N.of_nat (length candidates), N.of_nat (length accepted),
   N.of_nat (length (filter wrong accepted)))
  = (20, 22, 71280, 628, 0)%N.
Proof. vm_compute. reflexivity. Qed.
`;

writeFileSync(`${proofdir}/RecBase.v`, baseFile);
files.forEach((lines, k) => writeFileSync(`${proofdir}/Rec${k}.v`, lines.join("\n") + "\n"));
writeFileSync(`${proofdir}/RecTotal.v`, totals);
writeFileSync(`${proofdir}/Probes26.v`, probes);
console.log(`${index} recursive relations, ${runs} Machine runs, written to ${proofdir}`);
```
