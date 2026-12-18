# Twenty-fifth review, of the erased evaluator and the tuple patterns at 0ffc3f0

A check of what `0ffc3f0` adds to the relational experiment:

- the evaluator that runs bodies alone, with [ModeErasure.v](ModeErasure.v)
  and [ModeEvidence.v](ModeEvidence.v);
- [Review24Checks.v](Review24Checks.v) and the replay
  [sweeps/Review24.sh](sweeps/Review24.sh);
- the tuple patterns: [TUPLE-PATTERNS.md](TUPLE-PATTERNS.md),
  [TuplePatterns.v](TuplePatterns.v),
  [TuplePatternAgreement.v](TuplePatternAgreement.v) and
  [TuplePatternChecks.v](TuplePatternChecks.v);
- the revised [RELATIONAL-TARGETS.md](RELATIONAL-TARGETS.md) and the
  "Decisions after Review 24" in
  [docs/departures.md](../../docs/departures.md#relational-experiment).

[REVIEW-24.md](REVIEW-24.md) covers the commit before.

The decisions recorded in `docs/departures.md` are the owner's. This
review takes them as given, including the start of the tuple
experiment, and checks that the Coq model does what they say. `4bd8780`
is still not reviewed, by the owner's choice. Its modules are part of
the build below and compile.

The short version:

- The commit builds under Coq 8.16.1 and 8.18.0 with no axiom.
- I found no soundness problem, in the numeric part or in the tuple
  part. Each new theorem says what the documents say it says.
- Findings 2, 5 and 6 of REVIEW-24 are answered by theorems. Findings 1,
  3 and 4 are recorded as limits. Finding 7 (cost) is not addressed.
- The evaluator now runs bodies alone, so more programs run without a
  fault than before. The note still gives the old count of programs
  that run and are refused: 1,188. It is now 8,513 (finding 1).
- After a hidden call that may fail, every problem is reported with the
  same word, "unproved" (finding 2).
- The tuple layer is sound and small. One relation written in two ways
  can get two verdicts (finding 3), and the layer stops before anything
  that looks at the whole tuple (finding 4).

I adopted nothing. The tests are in the
[appendix](#appendix-tests). Coq checks every total.

## Verified

- **Build.** The recipe of the README passes under Coq 8.16.1 and under
  8.18.0: 144 modules, 798 statements reported as closed under the
  global context, no axiom, and the kernel check `coqchk` passes.
- **The agent's replay of REVIEW-24.** `sweeps/Review24.sh` passes (Coq
  8.18.0) with the totals of REVIEW-24. See
  [the note on the replay](#the-replay-of-review-24).
- **The agent's tuple comparison.** The last block of
  [sweeps/RELATIONAL.md](sweeps/RELATIONAL.md#tuple-patterns-on-the-machine)
  turns 252 Machine runs into Coq examples. They compile and pass
  `coqchk` (Coq 8.18.0).
- **"Try the checker" and "Try it".** Both blocks print what the two
  notes say.
- **Links.** The 200 relative links and anchors of the two notes, the
  replay file, the README and `docs/departures.md` resolve.
- **The record of the decisions.** The block "Decisions after Review 24"
  is implemented as written, except for one sentence (finding 2).
- **The notes against the Coq source.** Each claim that names a theorem
  or an example matches it, in both notes and in the new paragraphs of
  the README.

The tests of the appendix, at `0ffc3f0`:

| Test                                                         |                         Size | Result                                                                                                                                      |
| ------------------------------------------------------------ | ---------------------------: | ------------------------------------------------------------------------------------------------------------------------------------------- |
| The new evaluator against the interpreter of REVIEW-23       |             107,672 programs | With one refusal removed from the interpreter, no disagreement. 83,065 programs run without a fault, 24,607 have one.                       |
| That interpreter against the Machine                         |             107,672 programs | The Machine gives the same ordered answers on all 83,065.                                                                                   |
| Checker, with the best mode table each relation can certify  |             107,672 programs | 74,552 accepted, each with the exact count. 8,513 run without a fault and are refused (finding 1).                                          |
| Declared against transparent                                 |             107,672 programs | As in REVIEW-24: declared never accepts what transparent refuses, 63 the other way.                                                         |
| Tuple definitions against the Machine                        | 506 definitions, 40,480 runs | Every run gives the same ordered tuples in Coq and on the Machine.                                                                          |
| Tuple count claims against the Machine's counts              |                36,432 claims | Every accepted claim contains every count the Machine gave. Every rejected claim misses one. For 8 definitions the exact range is unproved. |
| Search for a counterexample to `tuple_sound`                 |                 11,088 cases | 1,156 accepted. None faults, returns an unbound element or leaves its bounds on a tuple of up to four elements.                             |
| `tuple_agreement` on every pair of tuples up to length three |                264 relations | Both directions count the same, always.                                                                                                     |
| The eight laws of the note, with operands that have problems |     120 unary, 4,608 ternary | Both sides give the same run and the same report, always.                                                                                   |

The first six rows are new evidence. The last three only confirm that
theorems say what I read in them.

## What the new theorems say

In plain words, with nothing left out.

The numeric part:

- **`same_bodies` and `erase_accepted`.** The public evaluator `program`
  looks only at the bodies. A second evaluator, `monitored`, also checks
  the listed modes and that each return binds every argument. If `infer`
  returns bounds, the two give the same trace. So `infer_sound`,
  `certified_modes`, `mode_agreement` and `no_double` now speak about
  the evaluator that never reads a declaration.
- **`rejected_query`.** In a certified library, with any visibility: if
  the report on a query is a reject, the run of that query contains that
  fault.
- **`rejected_definition`.** If a definition is rejected and the rest of
  the library certifies, there is a listed mode and a concrete input for
  which the monitored run has that fault or leaves the promised count.
  "Monitored" matters here: a return with an unbound output is a fault
  of the monitor only.
- **`query_exact`.** If every body is transparent and `infer` returns
  bounds, they are the exact number of answers.
- **`impossible_read` and `unproved_for_every_body`.** For the query
  `pick[1]; pick[2]; pick[3]; read x`: no certified body with the two
  modes of `pick` can reach the read, and the checker reports unproved
  for every hidden body.

Nothing is proved about a report of unsupported or unproved. The note
says so.

The tuple part. A relation on two tuples is a list of clauses. A clause
takes a fixed number of elements at the front of each tuple, relates
them by one numeric relation, and then either requires both tuples to
end or requires the two remainders to be the same tuple.

- **`tuple_sound`.** No hypothesis. For every input tuple, of any length
  and with any numbers: if the checker returns bounds for a direction,
  the run in that direction has no fault, every tuple it returns is
  fully bound, and the number of answers is within the bounds. The
  checker looks at lengths 0 to k+1, where k is the widest front, and
  `bounds_stable` proves that longer tuples behave as length k+1.
- **`tuple_counterexample`.** With a certified numeric library, a
  rejected count has a witness: a tuple of zeros, no longer than k+1.
- **`tuple_agreement`.** With a certified numeric library whose
  relations list both directions and the mode with everything known:
  the number of times `ys` is returned from `xs` going forward is the
  number of times `xs` is returned from `ys` going backward. This is
  about one pair of tuples. It says nothing about the order of
  different answers. The note says so.
- **`tuple_erasure`.** The clauses and the numeric bodies alone decide
  the run.

## What happened to the findings of REVIEW-24

| Finding of REVIEW-24                       | At `0ffc3f0`                                                                                                                      |
| ------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------- |
| 1. A mode has to hold for every input      | Recorded as a limit, with its price. The price needs an update (finding 1).                                                       |
| 2. "Reject" at a declared call             | Answered. The report is now unproved, and `rejected_query` proves that a reject is a fault of the run. See finding 2.             |
| 3. A true count can stay unproved          | Recorded in the table of section 4 of the note.                                                                                   |
| 4. Where the report words leave the rule   | Clarified. The ranking applies inside one definition or query, and the note says so. The causes for a front end stay open.        |
| 5. The evaluator reads the mode table      | Answered, by the owner's decision and by `erase_accepted`.                                                                        |
| 6. Gaps between the theorems and the prose | Answered. `rejected_query`, `rejected_definition` and `query_exact` are new. The two laws by `reflexivity` are now "definitions". |
| 7. Cost                                    | Not addressed. See finding 5.                                                                                                     |

## Findings

### 1. More programs run than before, and the note counts the old ones

```text
d(x: any) := 99;
exists x { d[x]; x = 1; x }
```

`d` succeeds without binding `x`, and the caller binds it afterwards.
The Machine answers 1. The new evaluator answers 1 too. The checker
refuses the program: the mode "`x` unknown" cannot be listed, because
the return leaves `x` unbound, and the call then has no mode
(`bound_by_the_caller` in the appendix).

At `7cf6820` the evaluator itself stopped at such a return, so this
program counted as refused by both. Now the rule "a successful return
binds every output" belongs to the checker alone, as the decision after
Review 24 asks. The corpus shows what that changes:

| Programs                                           | At `7cf6820` | At `0ffc3f0` |
| -------------------------------------------------- | -----------: | -----------: |
| Run without a fault, and the Machine agrees        |       75,740 |       83,065 |
| Accepted by the checker, each with the exact count |       74,552 |       74,552 |
| Run without a fault and refused                    |        1,188 |        8,513 |
| The run has a fault                                |       31,932 |       24,607 |

The 8,513 are the 1,188 of REVIEW-24 and 7,325 new ones. All of the
7,325 have the shape above: some return leaves an argument unbound, and
every final answer is fully bound (`clean_and_refused`).

The note says "The interpreter accepts 75,740 programs. Of those, 1,188
cannot meet universal mode obligations." That is true of the
interpreter of REVIEW-23, which stops at such a return. It is no longer
the count for the evaluator of this commit. The price of the two rules
together is 8,513 of 83,065, about one program in ten, and most of it
comes from "bind every output".

Nothing here is unsound, and the rule is a recorded decision. The note
should give the new numbers.

### 2. After a hidden call that may fail, every problem reads "unproved"

The new rule of section 4: at a hidden call, a problem later on the
path keeps its own word only if the call must succeed at least once and
every possible answer leads to that same problem. Otherwise the report
is unproved. With `pick` hidden and `y` unknown:

| Query                                          | Report                     | What happens in the run                    |
| ---------------------------------------------- | -------------------------- | ------------------------------------------ |
| `pick[x]; x = 1; read y`                       | Unproved                   | The read is reached, and faults.           |
| `pick[x]; ((x = 1; read y) \| a comparison)`   | Unproved                   | Every answer of `pick` reaches a problem.  |
| `pick[x]; q[y]`, where `q` has no mode for `y` | Unsupported (missing mode) | `pick[x]` is promised to give two answers. |
| `pick[1]; q[y]`                                | Unproved                   | `pick[1]` is promised to give at most one. |

With transparent `pick` the first two are rejected and the last two are
a missing mode (`real_fault_unproved`, `every_completion_is_bad`,
`the_word_for_a_missing_mode`).

The promised minimum of the earlier call picks the word. After a
generator declared to give 0 to 2 answers, a comparison, an unknown
relation, a link between fresh variables and an unbound read are all
unproved. After one declared to give 1 to 2, they are unsupported,
unsupported, unsupported and reject. After one declared to give none,
all four are accepted (`the_lower_bound_picks_the_word`).

This is what makes "reject" mean one thing, which finding 2 of
REVIEW-24 asked for, and the note states the rule. Two consequences are
worth knowing before more is built on it:

- A testing mode promises 0 to 1 answers. So after almost any hidden
  test, the report is "unproved" whatever the problem is. The word no
  longer tells the programmer what to change: add a mode, leave the
  fragment, or fix a bug.
- `docs/departures.md` says "a failed lookup of a required mode remains
  unsupported". After a call that may fail it is unproved.

A report that kept the cause, "unproved: this path may reach a missing
mode", would cost nothing in soundness. That is for the owner.

### 3. Tuples: one relation, two spellings, two verdicts

```text
flip(0 :: t, 1 :: t)
flip(1 :: t, 0 :: t)
```

Written as two clauses, each with its own numeric relation, the promise
"at most one answer" is unproved. Written as one clause whose numeric
relation is `(x = 0; y = 1) | (x = 1; y = 0)`, it is accepted. The two
give the same run on every tuple in both directions
(`two_spellings_two_verdicts`, `two_spellings_one_relation`).

The cause: the checker adds the counts of all clauses that fit the
length of the input. It does not see that two clauses test the first
element against different numbers. Inside one numeric relation the
alternatives are examined case by case, so there the count is exact.

Merging the clauses is not always possible:

```text
g(1 :: t, t)
g(2 :: a :: t, t)
```

The fronts have different widths, so these stay two clauses. At most one
can succeed, and "at most one answer" is unproved
(`exclusive_clauses_of_two_widths`, `strip_gives_at_most_one`).

In the generated test, 8 of the 506 definitions have a true promise
that is unproved, all for this reason. The owner asked that identical
programs do not get different verdicts. This is a small instance of
that, and it will be the common case once clauses match on values, as
in a definition by cases on the head of a list.

### 4. Where the tuple layer stops

The note's last section lists the limits honestly. In plain terms:

- **A clause never looks past a fixed number of elements.** The rest is
  copied. So the layer can say "put 1 or 2 in front", "swap the first
  two", "drop the head". It cannot say "the last element", "reverse",
  "append", or anything about every element.
- **A tuple relation cannot be used anywhere.** It has two whole-tuple
  arguments, one known and one unknown. It cannot call another tuple
  relation, and it cannot appear in a query. Two relations cannot be
  run one after the other.
- **The method of the checker will not survive recursion.** Checking
  lengths 0 to k+1 works because longer tuples change nothing. With a
  recursive clause the count can depend on the length. An interval
  cannot say "one more answer than the tuple has elements".

What should carry over: agreement stated as equal multiplicities for
one pair, and counts of a clause taken from the contract of its numeric
relation.

Three smaller points:

- **A transparent body is not opened.** A numeric query looks into a
  transparent relation and ignores the counts written on it. A tuple
  pattern reads only the written counts (`written_counts_only`). The
  note says so. It is a second meaning of "transparent".
- **Dropping the head has one direction.** Backward it would have to
  invent the head, and the report is a missing mode.
- **Words for a front end.** An empty table of modes is reported as
  "outside". A numeric relation of the wrong width and one that does
  not exist are both a missing mode, and the run then returns a tuple
  with an unbound element or a fault (`report_words_for_tuples`).

### 5. Cost, and the replay of REVIEW-24

**Cost.** Finding 7 of REVIEW-24 stands: the time to check a relation
follows the largest literal. Tuple patterns make relations wider. A
relation on two fronts of three elements has six slots. Checking one
with the literal 2, 6 and 10 takes 0.14 s, 2.4 s and 16 s.

<a id="the-replay-of-review-24"></a>**The replay.** The appendix of
REVIEW-24 no longer passes as written. Its harness compares the Coq
evaluator with an interpreter that refuses a return with an unbound
output, and the evaluator of this commit does not. `sweeps/Review24.sh`
edits the harness to compare with `monitored` instead, and drops the
single examples whose values changed. That is a fair replay: the
accepted side still runs the public evaluator, and
`Review24Checks.v` restates each dropped example with its new value.
The appendix below does the other half: it changes the interpreter
instead of the harness, and compares with the public evaluator.

`sweeps/ModeVisibility.v` shows that the 63 programs lost by hiding all
come back when one generator is declared to give no answer. All 63 have
the same shape, so this says little about hiding in general.

## For the owner

1. Finding 1: the note should give 8,513 and 83,065. Whether "bind
   every output" is worth 7,325 of these programs is yours to decide.
   It is a recorded decision, and I am not asking to reopen it.
2. Finding 2: correct the sentence in `docs/departures.md`. Decide
   whether "unproved" should carry the cause.
3. Finding 3: record it as a limit, or ask for clauses that exclude one
   another to be recognised.
4. Finding 4: the next step named by the note is recursion on the
   tail. The length cutoff does not extend to it, so that step is a new
   checker, not an extension of this one.
5. Still open from earlier reviews: contract shapes, the demand policy
   under `One`, and how widely to state the sharing guarantee.

## Not checked

- `4bd8780` beyond the fact that its modules compile.
- The two replay blocks of the agent under Coq 8.16.1.
- Tuple definitions of three or more clauses, and fronts wider than two
  elements, against the Machine.
- Whether the witness of `rejected_definition` is also a fault of the
  public evaluator when the problem is not an unbound return.
- Whether `tuple_agreement` needs the mode with everything known, or
  only its proof does.
- The rewriter of Essential Verse. Its behaviour is taken from funl's
  documents.
- The README beyond its new paragraphs, its links and its build recipe.

## Appendix: tests

Run from the root of the repository:

````sh
proofdir=$(mktemp -d)
cp experiments/checked-core/Mode*.v experiments/checked-core/Review24Checks.v \
  experiments/checked-core/TuplePattern*.v "$proofdir/"
# The corpus of REVIEW-24, with one refusal removed from its interpreter.
sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-24.md | sed '1d;$d' |
  sed -e '/throw new Refused("reject", "an arm returns/d' \
    -e 's/accepted !== 75740/accepted !== 83065/' |
  proofdir="$proofdir" node --input-type=module-typescript
# The script of this review.
sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-25.md |
  sed '1d;$d' | proofdir="$proofdir" node --input-type=module-typescript
(
  set -e
  cd "$proofdir"
  for m in Core Counts Frames Cases Checker Sound Overlay Agreement Erasure Evidence Checks
  do
    coqc "Mode$m.v"
  done
  coqc Review24Checks.v
  coqc TuplePatterns.v
  coqc TuplePatternAgreement.v
  coqc TuplePatternChecks.v
  coqc CmpBase.v
  coqc CmpBodies.v
  for k in 0 1 2 3 4 5 6 7
  do
    coqc "Cmp$k.v"
  done
  coqc Corpus25.v
  coqc TupBase.v
  for k in 0 1 2 3 4 5 6 7
  do
    coqc "Tup$k.v"
  done
  coqc TupTotal.v
  coqc Probes25.v
  coqchk -bytecode-compiler yes -silent Corpus25 TupTotal \
    Tup0 Tup1 Tup2 Tup3 Tup4 Tup5 Tup6 Tup7 Probes25
)
````

The two scripts print `107672 programs, the interpreter accepts 83065`
and `506 tuple definitions, 40480 Machine runs`. The Coq part takes
about ten minutes. It prints `Closed under the global context` for the
modules of the commit and nothing else when it succeeds. All of it was
compiled and checked with `coqchk` under Coq 8.16.1 and 8.18.0.

The second row of the table uses the script of REVIEW-23, with the same
line removed. It takes about two minutes:

````sh
sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-23.md | sed '1d;$d' |
  sed '/throw new Refused("reject", "an arm returns/d' |
  node --input-type=module-typescript | grep "the Machine gives"
````

It prints `accepted, and the Machine gives the same ordered answers:
83065`. Without the `grep` it also reports mismatches. They are its own
expectations for the unchanged interpreter.

How to read the files:

- `Corpus25.v` states the totals of the corpus. `public_evaluator_is_the_interpreter`
  is the first row of the table: the answers are equal where the
  interpreter accepts, and the run has the fault where it refuses.
  `classes` and `visibility` use the definitions of REVIEW-24.
  `clean_and_refused` splits the programs by the run, by the monitor and
  by the checker.
- `TupBase.v` holds eight numeric relations. `Tup0.v` to `Tup7.v` hold
  one example per tuple definition: the ordered answers of the Machine
  in both directions, on the 40 tuples over 1, 2 and 3 of up to three
  elements. The definitions are every list of one or two clauses out of 22. The Machine program encodes a tuple as nested pairs and a clause
  as an alternative of the relation.
- `TupTotal.v` takes the smallest and largest number of answers the
  Machine gave for each definition and direction, and asks the checker
  about 36 intervals for each. Tuples longer than three elements and
  numbers other than 1, 2 and 3 cannot give other counts for these
  clauses, so the two numbers are the true range. The example `totals`
  reads: 506 definitions, 506 with every claim judged correctly, 498
  whose exact range is accepted in both directions, 8 where it is
  unproved, none rejected, 506 that satisfy the hypothesis of
  `tuple_agreement`.
- `Probes25.v` holds the single programs of the findings and the last
  three rows of the table.

```ts
// REVIEW-25. Run from the root of the repository with proofdir set to the
// directory that holds the compiled modules and the corpus of REVIEW-24.
//
// Part 1 generates tuple definitions, runs each on the Machine and writes the
// answers as Coq assertions about runTuples (TupBase.v, Tup0.v to Tup7.v) and
// about certifyTuples (TupTotal.v).
// Part 2 writes Corpus25.v, the totals of the REVIEW-24 corpus under the
// evaluator that runs bodies alone.
// Part 3 writes Probes25.v, the single programs of the findings.
import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import { Machine, parse } from "./src/index.ts";

const proofdir = process.env["proofdir"];
assert.ok(proofdir, "set proofdir to the directory that holds the compiled modules");

// ---------------------------------------------------------------- Part 1

// A numeric relation: its Coq definition and its Funl text over named slots.
type Relation = { coq: string; funl: (slots: string[]) => string };
const pickText = (a: string) => `((${a} = 1) | (${a} = 2))`;
const relations: Relation[] = [
  { coq: "Def Declared [Spec [] 1 (Some 1)] Skip", funl: () => "" },
  { coq: "pick Declared", funl: ([a]) => pickText(a!) },
  {
    coq: "Def Transparent [io 1 1; oi 1 1; ii 0 1] (Eq x y)",
    funl: ([a, b]) => `${a} = ${b}`,
  },
  {
    coq: "Def Transparent [io 0 1; oi 0 1; ii 0 1] (Or (to 1 2) (to 2 1))",
    funl: ([a, b]) => `((${a} = 1; ${b} = 2) | (${a} = 2; ${b} = 1))`,
  },
  {
    coq: "Def Transparent [io 0 1; oi 0 1; ii 0 1] (to 1 2)",
    funl: ([a, b]) => `(${a} = 1; ${b} = 2)`,
  },
  {
    coq:
      "Def Transparent [Spec [true;true;false;false] 1 (Some 1); " +
      "Spec [false;false;true;true] 1 (Some 1); Spec [true;true;true;true] 0 (Some 1)] " +
      "(Then (Eq (Slot 0) (Slot 3)) (Eq (Slot 1) (Slot 2)))",
    funl: ([a, b, c, d]) => `(${a} = ${d}; ${b} = ${c})`,
  },
  {
    coq:
      "Def Transparent [Spec [false;false] 4 (Some 4); Spec [true;true] 0 (Some 1); io 0 2; oi 0 2] " +
      "(Then (offer 1 2) (Or (bindTo y 1) (bindTo y 2)))",
    funl: ([a, b]) => `(${pickText(a!)}; ${pickText(b!)})`,
  },
  {
    coq: "Def Transparent [io 0 1; oi 0 1; ii 0 1] (to 2 1)",
    funl: ([a, b]) => `(${a} = 2; ${b} = 1)`,
  },
];
type Clause = { left: number; right: number; rest: boolean; relation: number };
const shapes: [number, number, number][] = [
  [0, 0, 0],
  [0, 1, 1],
  [1, 0, 1],
  [1, 1, 2],
  [1, 1, 3],
  [1, 1, 4],
  [2, 2, 5],
  [0, 2, 6],
  [2, 0, 6],
  [1, 1, 6],
  [1, 1, 7],
];
const clauses: Clause[] = shapes.flatMap(([left, right, relation]) =>
  [false, true].map((rest) => ({ left, right, rest, relation })),
);
const definitions: Clause[][] = [
  ...clauses.map((c) => [c]),
  ...clauses.flatMap((c) => clauses.map((d) => [c, d])),
];

const nested = (xs: (number | string)[], tail = "()") =>
  xs.reduceRight<string>((t, h) => `(${h}, ${t})`, tail);
function clauseText(c: Clause): string {
  const left = Array.from({ length: c.left }, (_, i) => `a${i}`);
  const right = Array.from({ length: c.right }, (_, i) => `b${i}`);
  const names = [...left, ...right, ...(c.rest ? ["t"] : [])];
  const tail = c.rest ? "t" : "()";
  const body = [`xs = ${nested(left, tail)}`, `ys = ${nested(right, tail)}`];
  const guard = relations[c.relation]!.funl([...left, ...right]);
  if (guard !== "") body.push(guard);
  const text = body.join("; ");
  return names.length === 0 ? `(${text})` : `(exists ${names.join(",")} { ${text} })`;
}
const inputs: number[][] = [[]];
for (let n = 1; n <= 3; n++)
  for (const xs of inputs.filter((xs) => xs.length === n - 1))
    for (const a of [1, 2, 3]) inputs.push([a, ...xs]);

const list = (xs: (number | string)[]) => "[" + xs.join(";") + "]";
const coqClause = (c: Clause) =>
  `Pattern ${c.left} ${c.right} ${c.rest ? "Rest" : "End"} ${c.relation}`;
function answers(source: string, way: string, xs: number[]): number[][] {
  const args = way === "Forward" ? `${nested(xs)},r` : `r,${nested(xs)}`;
  const result = new Machine(parse(`${source} exists r { rel[${args}]; r }`)).run();
  assert.equal(result.status, "complete", source);
  return result.answers.map((a) => {
    const ys = [...a.text.matchAll(/[0-9]+/g)].map((m) => Number(m[0]));
    assert.equal(nested(ys), a.text, source);
    return ys;
  });
}

const chunks = 8;
const files = Array.from({ length: chunks }, () => [
  "Require Import TupBase. Import ListNotations.",
]);
const ranges: string[] = [];
let runs = 0;
definitions.forEach((rules, index) => {
  const source = `rel(xs: any, ys: any) := ${rules.map(clauseText).join(" | ")};`;
  const expected: string[] = [];
  const bounds: number[] = [];
  for (const way of ["Forward", "Backward"]) {
    let low = Infinity;
    let high = 0;
    for (const xs of inputs) {
      const got = answers(source, way, xs);
      runs++;
      low = Math.min(low, got.length);
      high = Math.max(high, got.length);
      expected.push(list(got.map((ys) => "tupleRow " + list(ys))));
    }
    bounds.push(low, high);
  }
  const coqRules = list(rules.map(coqClause));
  files[index % chunks]!.push(
    `Example d${index} : traces ${coqRules} = ${list(expected)}. Proof. vm_compute. reflexivity. Qed.`,
  );
  ranges.push(`(${coqRules},${list(bounds)})`);
});

const base = `Require Export TuplePatternAgreement ModeChecks.
Import ListNotations.
Definition io l u := Spec [true;false] l (Some u).
Definition oi l u := Spec [false;true] l (Some u).
Definition ii l u := Spec [true;true] l (Some u).
Definition to a b := Then (bindTo x a) (bindTo y b).
Definition lib := ${list(relations.map((r) => r.coq))}.
Definition tupleRow (xs:list nat) := Give (map (@Some nat) xs).
Definition inputs : list (list nat) := ${list(inputs.map(list))}.
Definition traces ps :=
  map (runTuples lib (TuplesOf [] ps) Forward) inputs ++
  map (runTuples lib (TuplesOf [] ps) Backward) inputs.
Example library_certified : certify lib = exact 0. Proof. vm_compute. reflexivity. Qed.
`;
const totals = `Require Import TupBase. Import ListNotations.
(* Each row: the clauses, then the smallest and largest number of answers the
   Machine gave forward and backward. *)
Definition observed : list (list clause * list nat) := ${list(ranges)}.
Definition contract dirs l u := Spec dirs l (Some u).
Definition claim ps w l u :=
  certifyTuples lib (TuplesOf [contract (direction w) l u] ps).
Definition spans := flat_map (fun l => map (fun n => (l, l + n)) (seq 0 6)) (seq 0 6).
(* 0 accepted, 1 rejected, 2 unproved, 3 anything else *)
Definition code b :=
  match b with
  | Bounds _ _ => 0
  | Problem CountViolation => 1
  | Problem Inconclusive => 2
  | Problem _ => 3
  end.
(* Every accepted claim contains what the Machine did. Every rejected claim misses it. *)
Definition honest ps w lo hi :=
  forallb (fun '(l,u) =>
    match code (claim ps w l u) with
    | 0 => (l <=? lo) && (hi <=? u)
    | 1 => negb ((l <=? lo) && (hi <=? u))
    | 2 => true
    | _ => false end) spans.
Definition row r :=
  match r with
  | (ps,[fl;fh;bl;bh]) =>
      (honest ps Forward fl fh && honest ps Backward bl bh,
       code (claim ps Forward fl fh), code (claim ps Backward bl bh))
  | _ => (false,3,3) end.
Definition rows := Eval vm_compute in map row observed.
Definition count (p:bool*nat*nat->bool) := length (filter p rows).
Definition linkedAll := Eval vm_compute in
  length (filter (fun r => forallb (linked lib) (fst r)) observed).
Example totals :
  (length rows, count (fun '(h,_,_) => h),
   count (fun '(_,f,b) => (f =? 0) && (b =? 0)),
   count (fun '(_,f,b) => negb ((f =? 0) && (b =? 0)) && (f <? 3) && (b <? 3)),
   count (fun '(_,f,b) => (f =? 1) || (b =? 1)), linkedAll)
  = (506, 506, 498, 8, 0, 506).
Proof. vm_compute. reflexivity. Qed.
`;
// ---------------------------------------------------------------- Part 2
const corpus = `(* The corpus of REVIEW-24, generated with the interpreter that does not
   refuse a return with an unbound output. *)
Require Import CmpBase NArith.
Require Cmp0 Cmp1 Cmp2 Cmp3 Cmp4 Cmp5 Cmp6 Cmp7.
Import ListNotations.
Definition chunks := [Cmp0.cases; Cmp1.cases; Cmp2.cases; Cmp3.cases;
                      Cmp4.cases; Cmp5.cases; Cmp6.cases; Cmp7.cases].
Definition add (a b:list N) := map (fun p => (fst p + snd p)%N) (combine a b).
Definition total n (ls:list (list nat)) :=
  fold_right add (repeat 0%N n) (map (map N.of_nat) ls).

(* The evaluator that runs bodies alone gives the answers of that interpreter,
   and has a fault where the interpreter refuses. *)
Example public_evaluator_is_the_interpreter :
  total 1 (map (fun d => [d]) [Cmp0.disagreements; Cmp1.disagreements; Cmp2.disagreements;
    Cmp3.disagreements; Cmp4.disagreements; Cmp5.disagreements; Cmp6.disagreements;
    Cmp7.disagreements]) = [0]%N.
Proof. vm_compute. reflexivity. Qed.

(* The classes of REVIEW-24: 0 accepted with the exact count, 5 a missing
   mode, 12 the run has a fault, 13 no mode table certifies. *)
Example classes :
  total 14 [Cmp0.classes; Cmp1.classes; Cmp2.classes; Cmp3.classes;
            Cmp4.classes; Cmp5.classes; Cmp6.classes; Cmp7.classes]
  = [74552;0;0;0;0;4640;0;0;0;0;0;0;24607;3873]%N.
Proof. vm_compute. reflexivity. Qed.
Example visibility :
  total 5 [Cmp0.visibility; Cmp1.visibility; Cmp2.visibility; Cmp3.visibility;
           Cmp4.visibility; Cmp5.visibility; Cmp6.visibility; Cmp7.visibility]
  = [74489;0;63;33120;0]%N.
Proof. vm_compute. reflexivity. Qed.

(* Why a clean run is refused. kind 0: the monitor is clean too. kind 1: the
   monitor reports only returns with an unbound output, and every answer of
   the run is fully bound. kind 2: clean, anything else. kind 3: the run has a
   fault. The cell is 2 * kind, plus 1 when the checker refuses. *)
Definition bound (t:trace) :=
  forallb (fun a => match a with Give r => forallb present r | Fault _ => false end) t.
Definition onlyOpenReturns (t:trace) :=
  forallb (fun a => match a with
    | Fault e => if issueEq e OpenReturn then true else false
    | Give _ => true end) t.
Definition cell (c:case) :=
  let '(bs,g,n,_) := c in
  let s := repeat None n in
  let t := run (program (open bs)) g s in
  let m := run (monitored (open bs)) g s in
  let kind :=
    if forallb isGive t then
      if forallb isGive m then 0 else if onlyOpenReturns m && bound t then 1 else 2
    else 3 in
  2 * kind + (if ok (infer (tighten Transparent bs) g s) then 0 else 1).
Example clean_and_refused :
  total 8 (map (fun cs => tally 8 (map cell cs)) chunks)
  = [74552;1188;0;7325;0;0;0;24607]%N.
Proof. vm_compute. reflexivity. Qed.
`;

// ---------------------------------------------------------------- Part 3
const probes = `(* The single programs of REVIEW-25. *)
Require Import TuplePatternChecks TuplePatternAgreement ModeChecks ModeEvidence.
Require Import Review24Checks NArith.
Import ListNotations.
Definition io l u := Spec [true;false] l (Some u).
Definition oi l u := Spec [false;true] l (Some u).
Definition ii l u := Spec [true;true] l (Some u).
Definition back l u := oi l u.

(* Finding 1.  d(x) := skip.   d[x]; x = 1 *)
Definition known := Spec [true] 1 (Some 1).
Definition made := Spec [false] 1 (Some 1).
Definition later modes := Def Transparent modes Skip.
Definition lateBind := Then px (bindTo x 1).
Example bound_by_the_caller :
  run (program [later [known]]) lateBind fresh = [oneSlot 1] /\\
  certify [later [known]] = exact 0 /\\
  infer [later [known]] lateBind fresh = Problem MissingMode /\\
  certify [later [known; made]] = Problem OpenReturn.
Proof. vm_compute. repeat split. Qed.

(* Finding 2. The words after a hidden call. *)
Definition hitsOne := Then px (Then (bindTo x 1) (Read y)).
Example real_fault_unproved :
  verdict (infer [pick Transparent] hitsOne pair) = Reject /\\
  verdict (infer [pick Declared] hitsOne pair) = Unproved /\\
  run (program [pick Declared]) hitsOne pair = [Fault BadRead].
Proof. vm_compute. repeat split. Qed.
Definition allBad := Then px (Or (Then (bindTo x 1) (Read y)) (Invalid Comparison)).
Example every_completion_is_bad :
  verdict (infer [pick Transparent] allBad pair) = Reject /\\
  verdict (infer [pick Declared] allBad pair) = Unproved /\\
  hd_error (run (program [pick Declared]) allBad pair) = Some (Fault BadRead).
Proof. vm_compute. repeat split. Qed.
(* q lists only its testing mode, and q[y] needs the generating one. *)
Definition q := Def Declared [Spec [true] 0 (Some 1)] (bindTo x 1).
Definition qy := Call 0 [y].
Example the_word_for_a_missing_mode :
  verdict (infer [q; pick Declared] (Then (Call 1 [x]) qy) pair) = Unsupported /\\
  verdict (infer [q; pick Declared] (Then (Call 1 [Lit 1]) qy) pair) = Unproved /\\
  verdict (infer [q; pick Transparent] (Then (Call 1 [x]) qy) pair) = Unsupported /\\
  verdict (infer [q; pick Transparent] (Then (Call 1 [Lit 1]) qy) pair) = Unsupported /\\
  infer [q; pick Transparent] (Then (Call 1 [Lit 3]) qy) pair = exact 0.
Proof. vm_compute. repeat split. Qed.
(* The same four problems after a generator promised to give 0 to 2, 1 to 2
   and 0 to 0 answers. *)
Definition maybe l u := Def Declared [Spec [false] l (Some u)] (offer 1 2).
Definition problems := [Invalid Comparison; Call 5 [y]; Eq y y; Read y].
Definition words d := map (fun g => verdict (infer [d] (Then px g) pair)) problems.
Example the_lower_bound_picks_the_word :
  words (maybe 0 2) = [Unproved; Unproved; Unproved; Unproved] /\\
  words (maybe 1 2) = [Unsupported; Unsupported; Unsupported; Reject] /\\
  words (Def Declared [Spec [false] 0 (Some 0)] Fail)
    = [Accepted; Accepted; Accepted; Accepted].
Proof. vm_compute. repeat split. Qed.

(* Finding 3.  flip(0::t, 1::t).  flip(1::t, 0::t).  Two spellings. *)
Definition to a b := Then (bindTo x a) (bindTo y b).
Definition atMostOne g := Def Transparent [io 0 1; oi 0 1; ii 0 1] g.
Definition twoClauses := [Pattern 1 1 Rest 0; Pattern 1 1 Rest 1].
Definition twoRelations := [atMostOne (to 0 1); atMostOne (to 1 0)].
Definition oneClause := [Pattern 1 1 Rest 0].
Definition oneRelation := [atMostOne (Or (to 0 1) (to 1 0))].
Definition promise := [fwd 0 1; back 0 1].
Example two_spellings_two_verdicts :
  certify twoRelations = exact 0 /\\ certify oneRelation = exact 0 /\\
  certifyTuples twoRelations (TuplesOf promise twoClauses) = Problem Inconclusive /\\
  certifyTuples oneRelation (TuplesOf promise oneClause) = exact 0 /\\
  certifyTuples twoRelations (TuplesOf [fwd 0 2; back 0 2] twoClauses) = exact 0.
Proof. vm_compute. repeat split. Qed.
Theorem two_spellings_one_relation w xs :
  runTuples twoRelations (TuplesOf promise twoClauses) w xs =
  runTuples oneRelation (TuplesOf promise oneClause) w xs.
Proof. destruct w, xs as [|[|[|n]] t]; reflexivity. Qed.

(* g(1::t, t).  g(2::a::t, t).  The widths differ, so the two clauses cannot
   be merged into one. *)
Definition startsWith n := Def Transparent [Spec [true] 0 (Some 1)] (bindTo x n).
Definition startsWith2 n := Def Transparent [Spec [true;true] 0 (Some 1)] (bindTo x n).
Definition strip := [Pattern 1 0 Rest 0; Pattern 2 0 Rest 1].
Definition stripLib := [startsWith 1; startsWith2 2].
Example exclusive_clauses_of_two_widths :
  certify stripLib = exact 0 /\\
  certifyTuples stripLib (TuplesOf [fwd 0 1] strip) = Problem Inconclusive /\\
  certifyTuples stripLib (TuplesOf [fwd 0 2] strip) = exact 0 /\\
  runTuples stripLib (TuplesOf [] strip) Forward [1;5;6] = [tupleRow [5;6]] /\\
  runTuples stripLib (TuplesOf [] strip) Forward [2;5;6] = [tupleRow [6]].
Proof. vm_compute. repeat split. Qed.
Theorem strip_gives_at_most_one xs :
  length (runTuples stripLib (TuplesOf [] strip) Forward xs) <= 1.
Proof. destruct xs as [|[|[|[|n]]] [|b t]]; cbn; auto. Qed.

(* Finding 4. The edges of the tuple layer. *)
(* A numeric query looks into a transparent body. A tuple pattern reads the
   written counts. *)
Definition loosePick := Def Transparent [Spec [false] 0 None; Spec [true] 0 None] (offer 1 2).
Example written_counts_only :
  infer [loosePick] px fresh = exact 2 /\\
  certifyTuples [loosePick] tag = Problem Inconclusive /\\
  certifyTuples [pick Transparent] tag = exact 0.
Proof. vm_compute. repeat split. Qed.
(* Dropping the head has one direction. An empty table of modes, a relation
   of the wrong width and a relation that does not exist. *)
Definition anyOne := Def Declared [Spec [true] 1 (Some 1)] Skip.
Definition dropHead := [Pattern 1 0 Rest 0].
Example report_words_for_tuples :
  certifyTuples [anyOne] (TuplesOf [fwd 0 1] dropHead) = exact 0 /\\
  certifyTuples [anyOne] (TuplesOf [back 0 1] dropHead) = Problem MissingMode /\\
  certifyTuples [anyOne] (TuplesOf [] dropHead) = Problem Outside /\\
  certifyTuples [pick Transparent] (TuplesOf [fwd 0 2] [Pattern 2 1 Rest 0]) = Problem MissingMode /\\
  runTuples [pick Transparent] (TuplesOf [] [Pattern 2 1 Rest 0]) Forward [1;8;9]
    = [Give [None; Some 9]] /\\
  runTuples [pick Transparent] (TuplesOf [] [Pattern 0 1 Rest 4]) Forward [8]
    = [Fault MissingMode].
Proof. vm_compute. repeat split. Qed.

(* A search for a counterexample to tuple_sound. Three numeric libraries in
   both visibilities, one or two clauses out of eleven, seven tables of modes,
   both directions, every tuple over 0, 1, 2 and 5 up to length four. *)
Definition same v := Def v [Spec [true;false] 1 (Some 1); Spec [false;true] 1 (Some 1);
                            Spec [true;true] 0 (Some 1)] (Eq x y).
Definition oneTwo v := Def v [io 0 1; oi 0 1; ii 0 1] (Or (to 1 1) (to 2 2)).
Definition fork v := Def v [io 2 2; oi 0 2; ii 0 2] (Or (Eq x y) (Then (Read x) (bindTo y 1))).
Definition libraries : list (list definition) :=
  flat_map (fun v => [[pick v; same v; unchanged; cross]; [pick v; oneTwo v; unchanged; fork v];
                      [onlyOut v; same v; unchanged; cross]]) [Transparent; Declared].
Definition clausePool :=
  [Pattern 0 1 Rest 0; Pattern 0 1 End 0; Pattern 1 0 Rest 0; Pattern 1 1 Rest 1;
   Pattern 1 1 End 1; Pattern 0 0 End 2; Pattern 0 0 Rest 2; Pattern 2 2 Rest 3;
   Pattern 2 2 End 3; Pattern 1 1 Rest 3; Pattern 1 1 Rest 7].
Definition ruleSets := map (fun p => [p]) clausePool ++
  flat_map (fun p => map (fun r => [p;r]) clausePool) clausePool.
Definition tables : list (list contract) :=
  [[fwd 1 1; back 1 1]; [fwd 0 1; back 0 1]; [fwd 2 2; back 0 1]; [fwd 0 2; back 0 2];
   [Spec [true;false] 0 None; Spec [false;true] 0 None]; [fwd 4 4; back 0 2]; [fwd 1 2]].
Fixpoint lists (n:nat) : list (list nat) :=
  match n with
  | 0 => [[]]
  | S k => lists k ++ flat_map (fun l => map (fun a => a::l) [0;1;2;5])
                        (filter (fun l => length l =? k) (lists k))
  end.
Definition inRange l (u:option nat) n :=
  (l <=? n) && match u with Some m => n <=? m | None => true end.
Definition isFull (a:answer) :=
  match a with Give r => forallb present r | Fault _ => false end.
Definition badTuple ds d w :=
  match inferTuples ds d w with
  | Problem _ => false
  | Bounds l u => existsb (fun xs => let t := runTuples ds d w xs in
       negb (forallb isFull t && inRange l u (length t))) (lists 4)
  end.
Definition tupleCases :=
  flat_map (fun ds => flat_map (fun ps => flat_map (fun ms =>
     [(ds,TuplesOf ms ps,Forward); (ds,TuplesOf ms ps,Backward)]) tables) ruleSets) libraries.
Definition howMany (f:list definition -> tupleDefinition -> way -> bool) :=
  N.of_nat (length (filter (fun c => let '(ds,d,w) := c in f ds d w) tupleCases)).
Example no_accepted_tuple_relation_breaks_its_promise :
  (N.of_nat (length tupleCases), howMany (fun ds d w => ok (inferTuples ds d w)), howMany badTuple)
  = (11088, 1156, 0)%N.
Proof. vm_compute. reflexivity. Qed.

(* tuple_agreement on every pair of tuples up to length three. *)
Definition pairsOf := flat_map (fun ds => map (fun ps => (ds,ps)) ruleSets) libraries.
Definition eligible (c:list definition * list clause) :=
  let '(ds,ps) := c in ok (certify ds) && forallb (linked ds) ps.
Definition disagree (c:list definition * list clause) :=
  let '(ds,ps) := c in
  existsb (fun xs => existsb (fun ys =>
    negb (hits ys (runTuples ds (TuplesOf [] ps) Forward xs) =?
          hits xs (runTuples ds (TuplesOf [] ps) Backward ys))) (lists 3)) (lists 3).
Example both_directions_count_the_same :
  (N.of_nat (length (filter eligible pairsOf)),
   N.of_nat (length (filter disagree (filter eligible pairsOf)))) = (264, 0)%N.
Proof. vm_compute. reflexivity. Qed.

(* The eight laws of the note with operands that have a problem. Both the
   run and the whole report must be equal. *)
Definition operands := [Skip; Fail; bindTo x 1; px; Call 1 [x]; Read x; Invalid Comparison;
  Then (Call 1 [x]) (Then (bindTo x 2) (Read y))].
Definition lawLibrary := [pick Transparent; pick Declared].
Definition observe (s:frame) g := (run (program lawLibrary) g s, infer lawLibrary g s).
Definition sameBoth s a b :=
  let '(t,u) := observe s a in let '(r,v) := observe s b in
  if list_eq_dec answerEq t r then if resultEq u v then true else false else false.
Definition starts : list frame := [pair; [Some 1;None]; [Some 3;None]].
Definition failures (cs:list bool) := N.of_nat (length (filter negb cs)).
Definition unary (law:goal -> goal*goal) :=
  failures (flat_map (fun s => map (fun a => let '(l,r) := law a in sameBoth s l r) operands) starts).
Definition ternary (law:goal -> goal -> goal -> goal*goal) :=
  failures (flat_map (fun s => flat_map (fun a => flat_map (fun b => map (fun c =>
    let '(l,r) := law a b c in sameBoth s l r) operands) operands) operands) starts).
Example laws_with_problems :
  ([unary (fun a => (Or a Fail, a)); unary (fun a => (Or Fail a, a));
    unary (fun a => (Then a Skip, a)); unary (fun a => (Then Skip a, a));
    unary (fun a => (Then Fail a, Fail))],
   [ternary (fun a b c => (Or (Or a b) c, Or a (Or b c)));
    ternary (fun a b c => (Then (Then a b) c, Then a (Then b c)));
    ternary (fun a b c => (Then (Or a b) c, Or (Then a c) (Then b c)))])
  = ([0;0;0;0;0], [0;0;0])%N.
Proof. vm_compute. reflexivity. Qed.
`;

writeFileSync(`${proofdir}/TupBase.v`, base);
files.forEach((lines, k) => writeFileSync(`${proofdir}/Tup${k}.v`, lines.join("\n") + "\n"));
writeFileSync(`${proofdir}/TupTotal.v`, totals);
writeFileSync(`${proofdir}/Corpus25.v`, corpus);
writeFileSync(`${proofdir}/Probes25.v`, probes);
console.log(
  `${definitions.length} tuple definitions, ${runs} Machine runs, written to ${proofdir}`,
);
```
