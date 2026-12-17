# Twenty-fourth review, of the relational checker at 7cf6820

A check of the nine Coq modules `Mode*.v` that `7cf6820` adds, of the
rewritten [RELATIONAL-TARGETS.md](RELATIONAL-TARGETS.md), of the new
block of [sweeps/RELATIONAL.md](sweeps/RELATIONAL.md) and of the
"Decisions after Review 23" in
[docs/departures.md](../../docs/departures.md#relational-experiment).
[REVIEW-23.md](REVIEW-23.md) covers the design note that this commit
implements.

The decisions recorded in `docs/departures.md` are the owner's. This
review takes them as given and checks that the Coq model does what they
say. `4bd8780` is still not reviewed, by the owner's choice. Its modules
are part of the build below and compile.

The commit compares Coq with the Machine on 1,296 calls. To widen that,
I translated the 107,672 programs of REVIEW-23 into Coq terms and ran
the Coq evaluator and the checker on all of them. The translation, the
harness and the single programs quoted below are in the
[appendix](#appendix-comparison-harness). Coq checks every total.

The short version:

- The commit builds under Coq 8.16.1 and 8.18.0 with no axiom.
- I found no soundness problem. The three main theorems say what the
  note says, without a hidden hypothesis.
- The Coq evaluator gives the answers of the REVIEW-23 interpreter on
  all 107,672 programs. So on the programs the interpreter accepts, it
  also gives the answers of the Machine.
- Every finding of REVIEW-23 is answered.
- What remains is a list of limits of precision and of wording
  (findings 1 to 4), one design choice of the Coq model that the
  decisions do not record (finding 5), three gaps between the theorems
  and the prose (finding 6) and the cost (finding 7).

The note's own stopping rule is one adversarial review: fix soundness
failures, record other precision limits and move on. There is no
soundness failure. I recommend recording findings 1 to 4 as limits,
deciding finding 5, and closing this round. I adopted nothing.

## Verified

- **Build.** The recipe of the README passes under Coq 8.16.1 and under
  8.18.0: 138 modules, 774 statements reported as closed under the
  global context, no axiom, and the kernel check `coqchk` passes.
- **The agent's comparison with the Machine.** The third block of the
  replay file generates `ModeProbes.v` from 1,296 Machine runs. It
  compiles and passes `coqchk` (Coq 8.18.0).
- **"Try the checker".** The six evaluations print what the note says.
- **Links.** The 183 relative links and anchors of the note, the replay
  file, the README and `docs/departures.md` resolve.
- **The record of the decisions.** The block "Decisions after Review 23"
  is implemented as written. Finding 5 is about one thing it does not
  mention.
- **The note against the Coq source.** Each claim that names a theorem
  or an example matches it: `mode_agreement`, `no_double`,
  `hidden_clients`, `certified_modes`, `infer_sound`, the tables of
  sections 3 and 4, and the counts 24 and 864 of the law sweep.

The tests of the appendix, at `7cf6820`:

| Test                                                        |             Size | Result                                                                                                                      |
| ----------------------------------------------------------- | ---------------: | --------------------------------------------------------------------------------------------------------------------------- |
| Coq evaluator against the interpreter of REVIEW-23          | 107,672 programs | No disagreement. Same ordered answers on the 75,740 accepted, a fault on the 31,932 refused.                                |
| Checker, with the best mode table each relation can certify | 107,672 programs | 74,552 accepted, each with the exact count. 31,932 refused by both. 1,188 lost (finding 1).                                 |
| Declared against transparent                                | 107,672 programs | Declared never accepts what transparent refuses. 63 the other way. The declared bounds always contain the transparent ones. |
| Search for a counterexample to `infer_sound`                |  129,024 queries | 44,680 accepted. None faults, loses a binding or leaves its bounds.                                                         |

The first three are new evidence. The last one only confirms that the
theorem says what I read in it, since the theorem already excludes a
counterexample.

## What the theorems say

In plain words, with nothing left out:

- **`infer_sound`.** For any library, query and starting bindings: if
  `infer` returns bounds, the run has no fault, every answer keeps the
  starting bindings, and the number of answers is within the bounds. A
  report other than bounds claims nothing.
- **`certified_modes`.** If a library certifies, its newest relation
  keeps every listed mode for every input of that mode: no fault, the
  inputs kept, every argument bound, the count within the interval. The
  older relations follow, because the rest of a certified library is
  certified.
- **`mode_agreement`.** In a certified library, take a call and the same
  call with more arguments known. If both modes are listed, the answers
  of the second are the answers of the first that match, in the same
  order and with every duplicate. This holds across calls and for both
  visibilities.
- **`hidden_clients`.** Replacing the body of a declared relation by
  another body that certifies under the same declaration does not change
  any report of `infer`.

## What happened to the findings of REVIEW-23

| Finding of REVIEW-23                          | At `7cf6820`                                                                                                                                                                                             |
| --------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 1. Swapping two equations changes the verdict | Answered. Stated as a rule, with the example `order_and_scope`.                                                                                                                                          |
| 2. The three report words                     | Answered with another rule than the one I suggested: look only at what a path reaches, then rank reject over unsupported over unproved. It is applied consistently inside one definition. See finding 4. |
| 3. A call whose mode depends on the path      | Answered. `path_modes` gives exactly 3 with transparent `pick` and 2 to 3 with declared `pick`. A missing mode is unsupported.                                                                           |
| 4. Agreement, and "certified together"        | Answered. Proved as `mode_agreement`, and "certified together" is defined.                                                                                                                               |
| 5. What a transparent summary is              | Answered. There is no summary. A transparent call runs the body again, and the note says so.                                                                                                             |
| 6. Laws                                       | Answered. `fail ; A = fail` is added and the two non-laws are named. The sweep compares the whole report, not only the answers.                                                                          |
| 7. What the restrictions cost                 | Answered. The restrictions are recorded as the owner's decisions.                                                                                                                                        |

## Findings

### 1. A mode has to hold for every input, not only the caller's

```text
e(x: any, y: any) := (x = 1; y = 1) | (x = 1);
exists y { e[2, y]; y }
```

This gives no answers on the Machine, in the interpreter and in the Coq
evaluator. The checker refuses it. With input 1 the second arm returns
with `y` unbound, so the mode `in, out` cannot be listed, and the call
then has no mode (`mode_for_every_input` in the appendix).

This is the recorded decision, and it is what makes a mode a promise
that a caller can rely on without looking at the body. The corpus
measures its price. Of the 75,740 programs that the interpreter accepts
and the Machine agrees on, 1,188 cannot be accepted under any mode
table: 1,025 call a relation in a mode that fails for some other input,
and 163 contain a relation with no mode that certifies at all. The other
74,552 are accepted with the exact count.

### 2. At a declared call, "reject" can mean "some other body would fail"

```text
pick[x]; x = 3; read y        with y fresh
```

With transparent `pick` the checker accepts this with count 0. With
declared `pick` it reports a rejected read, because the declaration
allows a `pick` that generates 3 (`hiding_rejects`). The run gives no
answers either way.

The note says this: a diagnostic at a declared boundary "need not be a
witness against that particular implementation". The limit is in the
word. Everywhere else "reject" names a definite violation with an input
that shows it. Here it names a path that the declaration allows and
this body never takes. A different word, or a qualifier on the report,
would keep "reject" meaning one thing.

In the corpus, hiding the bodies never turns a refusal into an
acceptance, and turns an acceptance into a refusal 63 times.

### 3. A true count can stay unproved

`pick[x]; pick[x]` gives 1, 2. A relation with that body and a promise
of exactly 2 certifies with transparent `pick`. With declared `pick` it
is unproved (`true_but_unproved`), although `no_double` and
`mode_agreement` together imply the count. The note says that automating
this deduction can wait. I agree. It is the first place where a
programmer will meet "unproved" on a true promise, so it belongs in the
list of limits.

### 4. Where the report words do not follow the stated rule

Section 4 of the note ranks reject over unsupported over unproved "when
several paths give different reports". Four cases fall outside that
sentence. Each is an example of `Probes24.v`.

- **Across definitions the earliest one wins.** A library with a
  rejected definition and an unsupported one reports whichever was
  defined first (`earliest_definition_wins`). The note says "check the
  earlier definitions first". Say also that the ranking applies inside
  one definition or query.
- **One refused definition blocks every query**, including a query that
  does not call it (`one_definition_blocks_every_query`). Documented.
- **An excluded construct that no path reaches is accepted.**
  `fail; (a comparison)` is accepted. So is `x = 3; pick[x]; (a
  comparison)`, because `pick[3]` fails, while the same query with
  `x = 2` is unsupported (`unreached_constructs_are_accepted`). After a
  call declared with maximum 0 the rest is skipped too
  (`zero_maximum_skips_the_rest`). This follows from the rule and from
  `fail ; A = fail`. It means that whether a query is in the fragment
  can depend on its values. For a definition it cannot, since every
  input is tried.
- **Three words that do not name their cause** (`words_and_causes`). A
  slot that is out of scope is reported as a repeated output in a call
  and as a rejected read in an equation. A call with the wrong number of
  arguments and a call to a relation that does not exist are both a
  missing mode. None of these can come from a parsed program. They would
  matter for a front end.

### 5. The Coq evaluator reads the mode table

```coq
program [onlyOut Transparent] 0 [Some 1] = [Fault MissingMode]
program [pick Transparent] 0 [Some 1] = [oneSlot 1]
```

The two relations have the same body. The first lists only the
generating mode, and calling it with a known input is a fault of the
run itself (`evaluator_reads_the_table`). The other refusals are built
in the same way: a link between two fresh variables, a repeated fresh
output and a return with an unbound output are faults of the evaluator.
A fault is an entry of the trace, and later answers still follow it.

So the language of `ModeCore.v` is the fragment with its refusals built
into the run. In Verse and in funl a declaration does not change a run.
The decisions say that a missing direction "is unsupported", which
reads as a report of the checker.

This does not weaken the result, for two reasons. An accepted program
has no fault, by `infer_sound`. And the corpus test runs each of the
74,552 accepted programs twice, with every mode listed and with the
best certifiable table. The two runs are equal, and they give the
Machine's answers.

What is missing is the statement that ties the two: a run without a
fault does not depend on the mode tables or on the visibilities. It is
tested and not proved. For the owner: record this design in
`docs/departures.md`, or ask for that theorem, or both.

### 6. Three gaps between the theorems and the prose

- **Only "accepted" is proved.** Nothing is proved about reject,
  unsupported and unproved. In a library where everything is
  transparent, each case the checker tries is a concrete input, so a
  rejected count should always have a witness, and `countConflicts`
  shows it. That is not a theorem.
- **Exact counts for transparent callers are tested, not proved.** The
  note says "the checker gives exact counts". The corpus confirms it
  74,552 times.
- **`branch_isolation` and `resume_each` hold by definition.** Their
  proofs are `reflexivity`: they restate two lines of the evaluator.
  That is a fair way to fix the semantics. The note's "proves" claims
  more than it carries.

Agreement needs its two hypotheses. An uncertified relation can fault in
its general mode and succeed in a specific one
(`agreement_needs_certification`), and by finding 5 a mode that is not
listed has no run to compare.

### 7. Cost

The checker reserves every number from zero up to the largest literal,
so its cost follows the size of the largest literal, not the number of
literals. Measured on a relation that tests its inputs against one
literal:

| Inputs | Literal | Time to certify |
| -----: | ------: | --------------: |
|      2 |      60 |         0.008 s |
|      2 |     240 |           0.2 s |
|      3 |      60 |           0.4 s |

Three inputs and a literal of 1000 would be about a billion cases. The
note says this is a prototype. Reserving one number per distinct literal
would remove the dependence on size.

Two things will not carry over to the next step. Numbers are told apart
by equality alone, which is what makes a finite set of cases cover all
inputs. Tuples have structure, and need another abstraction. And the
evaluator is defined by recursion on the list of definitions, so a
recursive relation needs a new evaluator and contracts used as
induction hypotheses.

## For the owner

1. Finding 5: record that the Coq evaluator consults the mode table, or
   ask for the theorem that a fault-free run does not depend on it.
2. Finding 2: keep "reject" for a path that only the declaration allows,
   or give it another word.
3. Findings 1, 3 and 4 are limits to record. None needs a decision
   unless you want one of them changed.
4. Still open from earlier reviews: contract shapes, the demand policy
   under `One`, and how widely to state the sharing guarantee.

## Not checked

- `4bd8780` beyond the fact that its modules compile.
- The agent's `ModeProbes.v` block under Coq 8.16.1.
- Relations of more than two arguments and libraries of more than three
  definitions in the corpus.
- That every reject in a transparent library has a witness (finding 6).
- The rewriter of Essential Verse. Its behaviour is taken from funl's
  documents.
- The README beyond its new paragraph, its links and its build recipe.

## Appendix: comparison harness

The script below writes Coq files into a directory. Run from the root
of the repository:

````sh
proofdir=$(mktemp -d)
cp experiments/checked-core/Mode*.v "$proofdir/"
sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-24.md |
  sed '1d;$d' | proofdir="$proofdir" node --input-type=module-typescript
(
  set -e
  cd "$proofdir"
  for m in Core Counts Frames Cases Checker Sound Overlay Agreement Checks
  do
    coqc "Mode$m.v"
  done
  coqc CmpBase.v
  coqc CmpBodies.v
  for k in 0 1 2 3 4 5 6 7
  do
    coqc "Cmp$k.v"
  done
  coqc CmpTotal.v
  coqc Probes24.v
  coqchk -bytecode-compiler yes -silent CmpTotal Probes24
)
````

The script prints `107672 programs, the interpreter accepts 75740`. The
Coq part takes about five minutes. It prints `Closed under the global
context` six times, from the Mode modules, and nothing else when it
succeeds.
`CmpTotal.v` states the totals of the table above as three examples.
`Probes24.v` holds the single programs of the findings and the search
of the last row. Both were compiled and checked with `coqchk` under Coq
8.16.1 and 8.18.0.

How to read the harness:

- Parts A and B of the script are the interpreter and the corpus of
  [REVIEW-23](REVIEW-23.md#appendix-interpreter-and-tests), repeated so
  that the script stands alone. It does not use the Machine. REVIEW-23
  compared that interpreter with the Machine.
- `open` lists every mode of every relation and certifies nothing.
  `agreesRun` compares the run under `open` with the interpreter.
- `tighten` gives each relation the modes that certify on their own,
  each with the widest count. `classify` and `visClass` compare `infer`
  under that table with the run.

```ts
// Appendix to REVIEW-24. It writes Coq files into the directory named by the
// environment variable `proofdir`; the review says how to run and compile them.
//
// Part A is the reference interpreter of REVIEW-23, repeated so that this
// script stands alone. Part B is the corpus of REVIEW-23, 107,672 programs.
// Part C translates each program to the Coq syntax of ModeCore.v, with the
// interpreter's result as the expected value. Part D is the Coq harness.
import { writeFileSync } from "node:fs";

// ---------------------------------------------------------------- Part A
// A solution is a binding environment. Goals run left to right, each solution
// passes its bindings on, and both alternatives start from the same bindings.

type Variable = { v: string };
type Term = Variable | { n: number };
type Goal =
  | { k: "skip" }
  | { k: "fail" }
  | { k: "eq"; l: Term; r: Term }
  | { k: "call"; f: string; args: Term[] }
  | { k: "seq"; a: Goal; b: Goal }
  | { k: "or"; a: Goal; b: Goal }
  | { k: "ex"; vars: string[]; body: Goal };
type Rel = { name: string; params: string[]; body: Goal };
/** A variable mapped to undefined is fresh. */
type Env = ReadonlyMap<string, number | undefined>;

/** The interpreter refuses a program instead of running it. */
class Refused extends Error {
  kind: "reject" | "unsupported";
  why: string;
  constructor(kind: "reject" | "unsupported", why: string) {
    super(why);
    this.kind = kind;
    this.why = why;
  }
}

const isVar = (t: Term): t is Variable => "v" in t;
const valueOf = (t: Term, env: Env): number | undefined => (isVar(t) ? env.get(t.v) : t.n);

function solve(g: Goal, env: Env, rels: Map<string, Rel>): Env[] {
  switch (g.k) {
    case "skip":
      return [env];
    case "fail":
      return [];
    case "eq": {
      // "An equation has a variable on one side and a number literal or an
      // already bound variable on the other. Either orientation works."
      if (!isVar(g.l) && !isVar(g.r)) {
        throw new Refused("unsupported", "equation between two literals");
      }
      const a = valueOf(g.l, env);
      const b = valueOf(g.r, env);
      if (a !== undefined && b !== undefined) return a === b ? [env] : [];
      // "Two fresh variables cannot yet be linked."
      if (a === undefined && b === undefined) {
        throw new Refused("unsupported", "link between two fresh variables");
      }
      const next = new Map(env);
      if (a === undefined && isVar(g.l)) next.set(g.l.v, b);
      if (b === undefined && isVar(g.r)) next.set(g.r.v, a);
      return [next];
    }
    case "call": {
      const rel = rels.get(g.f);
      if (!rel) throw new Error("no relation " + g.f);
      // "Require pairwise distinct fresh variables for output positions."
      const freshArgs = g.args.filter(isVar).filter((t) => env.get(t.v) === undefined);
      if (new Set(freshArgs.map((t) => t.v)).size !== freshArgs.length) {
        throw new Refused("unsupported", "same fresh variable in two output positions");
      }
      const inner = new Map<string, number | undefined>();
      rel.params.forEach((p, i) => {
        const arg = g.args[i];
        if (arg === undefined) throw new Error("arity of " + g.f);
        inner.set(p, valueOf(arg, env));
      });
      const out: Env[] = [];
      for (const solution of solve(rel.body, inner, rels)) {
        const next = new Map(env);
        rel.params.forEach((p, i) => {
          const arg = g.args[i];
          const got = solution.get(p);
          // "Each successful return must bind every promised output."
          if (got === undefined) {
            throw new Refused("reject", "an arm returns without binding a promised output");
          }
          if (arg !== undefined && isVar(arg)) next.set(arg.v, got);
        });
        out.push(next);
      }
      return out;
    }
    case "seq":
      return solve(g.a, env, rels).flatMap((s) => solve(g.b, s, rels));
    case "or": {
      // Both arms are explored from the same environment. A refusal in
      // either arm refuses the goal.
      const left = solve(g.a, env, rels);
      const right = solve(g.b, env, rels);
      return [...left, ...right];
    }
    case "ex": {
      const inner = new Map(env);
      for (const v of g.vars) inner.set(v, undefined);
      return solve(g.body, inner, rels).map((s) => {
        const outer = new Map(s);
        for (const v of g.vars) {
          if (env.has(v)) outer.set(v, env.get(v));
          else outer.delete(v);
        }
        return outer;
      });
    }
  }
}

const V = (v: string): Term => ({ v });
const N = (n: number): Term => ({ n });
const eq = (l: Term, r: Term): Goal => ({ k: "eq", l, r });
const seq = (first: Goal, ...rest: Goal[]): Goal =>
  rest.reduce((a, b) => ({ k: "seq", a, b }), first);
const or = (first: Goal, ...rest: Goal[]): Goal =>
  rest.reduce((a, b) => ({ k: "or", a, b }), first);
const call = (f: string, ...args: Term[]): Goal => ({ k: "call", f, args });
const ex = (vars: string[], body: Goal): Goal => ({ k: "ex", vars, body });
const skip: Goal = { k: "skip" };
const fail: Goal = { k: "fail" };
const x = V("x");
const y = V("y");

// ---------------------------------------------------------------- Part B
// The four families of REVIEW-23, collected instead of run on the Machine.

/** Every list of one, two or three elements of `xs`, in order of the first element. */
function upTo3<T>(xs: T[]): T[][] {
  const out: T[][] = [];
  for (const a of xs) {
    out.push([a]);
    for (const b of xs) {
      out.push([a, b]);
      for (const c of xs) out.push([a, b, c]);
    }
  }
  return out;
}
const alternatives = (arms: Goal[]): Goal => {
  const [first, ...rest] = arms;
  if (first === undefined) throw new Error("no arms");
  return or(first, ...rest);
};

type Program = { rels: Rel[]; vars: string[]; goal: Goal };
const programs: Program[] = [];
function compare(rels: Rel[], vars: string[], goal: Goal): void {
  programs.push({ rels, vars, goal });
}

// Unary relations: one to three arms out of twelve, twelve callers each.
const unaryArms: Goal[] = [
  eq(x, N(1)),
  eq(x, N(2)),
  eq(x, N(3)),
  eq(N(1), x),
  skip,
  fail,
  seq(eq(x, N(1)), eq(x, N(2))),
  seq(eq(x, N(1)), eq(x, N(1))),
  ex(["y"], seq(eq(y, N(1)), eq(x, y))),
  ex(["y"], seq(eq(x, y), eq(y, N(2)))),
  ex(["y"], seq(eq(y, x), eq(y, N(1)))),
  ex(["y"], seq(eq(y, N(2)), eq(y, x))),
];
const unaryCallers = (f: string): [string[], Goal][] => [
  [["x"], call(f, x)],
  [[], call(f, N(1))],
  [[], call(f, N(2))],
  [[], call(f, N(3))],
  [[], call(f, N(4))],
  [["x"], seq(call(f, x), call(f, x))],
  [["x", "y"], seq(call(f, x), call(f, y))],
  [["x", "y"], seq(call(f, x), call(f, y), eq(x, y))],
  [["x"], seq(eq(x, N(2)), call(f, x))],
  [["x"], seq(call(f, x), eq(x, N(2)))],
  [["x"], seq(or(eq(x, N(1)), skip), call(f, x))],
  [["x"], or(call(f, x), call(f, x))],
];
for (const arms of upTo3(unaryArms)) {
  const p: Rel = { name: "p", params: ["x"], body: alternatives(arms) };
  for (const [vars, g] of unaryCallers("p")) compare([p], vars, g);
}

// A relation q calling two unary relations p and k.
const smallArms: Goal[] = [eq(x, N(1)), eq(x, N(2)), eq(x, N(3)), skip, fail];
const twoArmBodies: Goal[] = smallArms.flatMap((a) => smallArms.map((b) => or(a, b)));
for (const pBody of twoArmBodies) {
  for (const kBody of twoArmBodies) {
    const p: Rel = { name: "p", params: ["x"], body: pBody };
    const k: Rel = { name: "k", params: ["x"], body: kBody };
    const bodies: Goal[] = [
      seq(call("p", x), call("k", x)),
      or(call("p", x), call("k", x)),
      ex(["y"], seq(call("p", y), eq(x, y))),
      ex(["y"], seq(call("p", y), call("k", x))),
      seq(call("p", x), or(call("k", x), eq(x, N(1)))),
    ];
    for (const body of bodies) {
      const q: Rel = { name: "q", params: ["x"], body };
      for (const [vars, g] of unaryCallers("q")) compare([p, k, q], vars, g);
    }
  }
}

// Binary relations: one to three arms out of eleven, twenty-six callers each.
const binaryArms: Goal[] = [
  seq(eq(x, N(1)), eq(y, N(1))),
  seq(eq(x, N(1)), eq(y, N(2))),
  seq(eq(x, N(2)), eq(y, N(1))),
  seq(eq(x, N(2)), eq(y, N(2))),
  seq(eq(x, N(1)), eq(y, x)),
  seq(eq(y, N(2)), eq(x, y)),
  eq(x, y),
  eq(x, N(1)),
  skip,
  fail,
  seq(eq(y, N(1)), eq(x, N(2))),
];
const literals = [1, 2, 4];
const binaryCallers = (f: string): [string[], Goal][] => {
  const out: [string[], Goal][] = [
    [["x", "y"], call(f, x, y)],
    [["x", "y"], call(f, y, x)],
    [["x"], call(f, x, x)],
    [["x", "y"], seq(call(f, x, y), eq(x, y))],
    [["x"], seq(eq(x, N(1)), call(f, x, x))],
    [["x", "y"], seq(call(f, x, y), call(f, y, x))],
    [["x", "y"], seq(call(f, x, y), call(f, x, y))],
    [["x", "y"], seq(eq(x, N(2)), call(f, x, y))],
  ];
  for (const n of literals) {
    out.push([["y"], call(f, N(n), y)]);
    out.push([["x"], call(f, x, N(n))]);
    for (const m of literals) out.push([[], call(f, N(n), N(m))]);
  }
  return out;
};
for (const arms of upTo3(binaryArms)) {
  const e: Rel = { name: "e", params: ["x", "y"], body: alternatives(arms) };
  for (const [vars, g] of binaryCallers("e")) compare([e], vars, g);
}

// Wrappers that hide sharing one call down.
for (const a of binaryArms) {
  for (const b of binaryArms) {
    const e: Rel = { name: "e", params: ["x", "y"], body: or(a, b) };
    const wrapperBodies: Goal[] = [
      call("e", x, y),
      call("e", y, x),
      seq(call("e", x, y), call("e", y, x)),
      ex(["z"], seq(call("e", x, V("z")), call("e", V("z"), y))),
      seq(call("e", x, x), eq(y, x)),
    ];
    for (const body of wrapperBodies) {
      const w: Rel = { name: "w", params: ["x", "y"], body };
      for (const [vars, g] of binaryCallers("w")) compare([e, w], vars, g);
    }
  }
}

// ---------------------------------------------------------------- Part C
// Translation. A frame slot is a position: the parameters of a relation, or
// the variables of a query, in order. `exists` pushes a slot in front. In a
// Coq library the newest definition comes first, and #0 inside a body names
// the definition that follows it.

const coqTerm = (t: Term, env: string[]): string =>
  isVar(t) ? `(Slot ${env.indexOf(t.v)})` : `(Lit ${t.n})`;
function coqGoal(g: Goal, env: string[], idOf: (name: string) => number): string {
  switch (g.k) {
    case "skip":
      return "Skip";
    case "fail":
      return "Fail";
    case "eq":
      return `(Eq ${coqTerm(g.l, env)} ${coqTerm(g.r, env)})`;
    case "call":
      return `(Call ${idOf(g.f)} [${g.args.map((a) => coqTerm(a, env)).join(";")}])`;
    case "seq":
      return `(Then ${coqGoal(g.a, env, idOf)} ${coqGoal(g.b, env, idOf)})`;
    case "or":
      return `(Or ${coqGoal(g.a, env, idOf)} ${coqGoal(g.b, env, idOf)})`;
    case "ex": {
      let inner = env;
      for (const v of g.vars) inner = [v, ...inner];
      let text = coqGoal(g.body, inner, idOf);
      for (let i = 0; i < g.vars.length; i++) text = `(Local ${text})`;
      return text;
    }
  }
}
const issueOf = new Map([
  ["link between two fresh variables", "FreshLink"],
  ["same fresh variable in two output positions", "Aliased"],
  ["an arm returns without binding a promised output", "OpenReturn"],
  ["read of an unbound variable", "BadRead"],
]);
// Bodies are shared between programs, so each gets a name.
const bodyNames = new Map<string, string>();
const bodyDefinitions: string[] = [];
function bodyName(text: string): string {
  const known = bodyNames.get(text);
  if (known) return known;
  const name = "b" + bodyNames.size;
  bodyNames.set(text, name);
  bodyDefinitions.push(`Definition ${name} := ${text}.`);
  return name;
}
const cases: string[] = [];
let accepted = 0;
for (const { rels, vars, goal } of programs) {
  const position = (name: string) => rels.findIndex((r) => r.name === name);
  const library = rels
    .map((r, j) => {
      const body = coqGoal(r.body, r.params, (name) => j - 1 - position(name));
      return `(${r.params.length},${bodyName(body)})`;
    })
    .reverse();
  // The goal, then a read of every variable, as a query reads its result.
  let query = coqGoal(goal, vars, (name) => rels.length - 1 - position(name));
  vars.forEach((_, i) => {
    query = `(Then ${query} (Read (Slot ${i})))`;
  });
  let expected: string;
  try {
    const table = new Map(rels.map((r) => [r.name, r]));
    const solutions = solve(goal, new Map(vars.map((v) => [v, undefined])), table);
    const frames = solutions.map((s) =>
      vars.map((v) => {
        const value = s.get(v);
        if (value === undefined) throw new Refused("reject", "read of an unbound variable");
        return `Some ${value}`;
      }),
    );
    expected = `(inl [${frames.map((f) => `[${f.join(";")}]`).join(";")}])`;
    accepted++;
  } catch (e) {
    if (!(e instanceof Refused)) throw e;
    const issue = issueOf.get(e.why);
    if (!issue) throw new Error("no issue for " + e.why);
    expected = `(inr ${issue})`;
  }
  cases.push(`([${library.join(";")}],${query},${vars.length},${expected})`);
}
if (programs.length !== 107672 || accepted !== 75740) {
  throw new Error(`unexpected corpus: ${programs.length} programs, ${accepted} accepted`);
}

// ---------------------------------------------------------------- Part D
// The Coq harness.

const base = String.raw`(* Harness of REVIEW-24: the corpus of REVIEW-23 against run and infer. *)
Require Export ModeChecks.
Import ListNotations.
Fixpoint dirs n : list (list bool) :=
  match n with 0 => [[]] | S k => flat_map (fun d => [true::d; false::d]) (dirs k) end.
Definition allModes n := map (fun d => Spec d 0 None) (dirs n).
(* Every direction listed and nothing certified: the evaluator alone. *)
Definition open (bs:list (nat*goal)) :=
  map (fun b => Def Transparent (allModes (fst b)) (snd b)) bs.
(* The best mode table: every direction that certifies on its own. *)
Fixpoint tighten v (bs:list (nat*goal)) : list definition :=
  match bs with
  | [] => []
  | (a,g)::rest => let earlier := tighten v rest in
      Def v (filter (fun c => ok (certify (Def v [c] g :: earlier))) (allModes a)) g :: earlier
  end.
Definition expectation := (list frame + issue)%type.
Definition case := (list (nat*goal) * goal * nat * expectation)%type.
Definition isGive a := match a with Give _ => true | Fault _ => false end.
Definition hasFault e t :=
  existsb (fun a => match a with
    | Fault f => if issueEq e f then true else false | Give _ => false end) t.
(* The interpreter's answers are exactly the trace. Its refusal is a fault of the trace. *)
Definition agreesRun (c:case) :=
  let '(bs,g,n,ex) := c in
  let t := run (program (open bs)) g (repeat None n) in
  match ex with
  | inl fs => if list_eq_dec answerEq t (map Give fs) then true else false
  | inr e => hasFault e t
  end.
(* 0 accepted with the exact count. 1 accepted, bounds not exact.
   2 accepted, and the run under the best table is not the run with every
   mode listed. 3 + priority e: the evaluator is clean and infer reports e
   (5 is MissingMode). 12 both refuse. 13 the evaluator is clean and the
   best table does not certify. *)
Definition classify (c:case) : nat :=
  let '(bs,g,n,_) := c in
  let s := repeat None n in
  let t := run (program (open bs)) g s in
  let lib := tighten Transparent bs in
  match infer lib g s with
  | Bounds l u =>
      if list_eq_dec answerEq (run (program lib) g s) t
      then if (l =? length t) && (match u with Some h => h =? length t | None => false end)
           then 0 else 1
      else 2
  | Problem e =>
      if forallb isGive t then (if ok (certify lib) then 3 + priority e else 13) else 12
  end.
Definition inside l u m (v:option nat) :=
  (m <=? l) && match v,u with
    | None,_ => true | Some b,Some a => a <=? b | Some _,None => false end.
(* 0 both visibilities accept and the declared bounds contain the transparent ones.
   1 declared accepts, transparent refuses. 2 transparent accepts, declared refuses.
   3 both refuse. 4 the declared bounds do not contain the transparent ones. *)
Definition visClass (c:case) : nat :=
  let '(bs,g,n,_) := c in let s := repeat None n in
  match infer (tighten Transparent bs) g s, infer (tighten Declared bs) g s with
  | Bounds l u, Bounds m v => if inside l u m v then 0 else 4
  | Problem _, Bounds _ _ => 1
  | Bounds _ _, Problem _ => 2
  | Problem _, Problem _ => 3
  end.
Definition tally n l := map (fun k => length (filter (Nat.eqb k) l)) (seq 0 n).
`;

const chunks = 8;
const names = Array.from({ length: chunks }, (_, k) => `Cmp${k}`);
const all = (field: string) => names.map((n) => `${n}.${field}`);
const totals = String.raw`(* The totals reported in REVIEW-24, in binary numbers. *)
Require Import CmpBase NArith.
Import ListNotations.
Require ${names.join(" ")}.
Fixpoint addN (a b:list N) : list N :=
  match a,b with x::a',y::b' => (x+y)%N::addN a' b' | _,_ => [] end.
Definition sumN (ls:list (list nat)) : list N :=
  match map (map N.of_nat) ls with [] => [] | l::rest => fold_left addN rest l end.
Example evaluator_agrees_with_interpreter :
  sumN [[${all("disagreements").join("]; [")}]] = [0%N].
Proof. vm_compute. reflexivity. Qed.
Example checker_classes :
  sumN [${all("classes").join("; ")}] =
  [74552;0;0;0;0;1025;0;0;0;0;0;0;31932;163]%N.
Proof. vm_compute. reflexivity. Qed.
Example visibility_classes :
  sumN [${all("visibility").join("; ")}] = [74489;0;63;33120;0]%N.
Proof. vm_compute. reflexivity. Qed.
`;

const probes = String.raw`(* Single programs quoted in REVIEW-24. *)
Require Import ModeChecks NArith.
Import ListNotations.

(* Finding 1. A mode that holds for the caller's value and not for every value. *)
Definition some := Or (Then (bindTo x 1) (bindTo y 1)) (bindTo x 1).
Definition inOut := Spec [true;false] 0 None.
Definition inIn := Spec [true;true] 0 None.
Example mode_for_every_input :
  run (program [Def Transparent [inOut;inIn] some]) (Call 0 [Lit 2; x]) fresh = [] /\
  certify [Def Transparent [inOut] some] = Problem OpenReturn /\
  program [Def Transparent [inOut] some] 0 [Some 1;None] = [row 1 1; Fault OpenReturn] /\
  infer [Def Transparent [inIn] some] (Call 0 [Lit 2; x]) fresh = Problem MissingMode.
Proof. vm_compute. repeat split. Qed.

(* Finding 2. Hiding a body turns Accepted into Reject. The read is reached
   only for 3, which this pick never gives. *)
Definition guarded := Then px (Then (bindTo x 3) (Read y)).
Example hiding_rejects :
  infer [pick Transparent] guarded pair = exact 0 /\
  verdict (infer [pick Declared] guarded pair) = Reject /\
  run (program [pick Declared]) guarded pair = [].
Proof. vm_compute. repeat split. Qed.

(* Finding 3. A true count that stays unproved. *)
Definition twice := Def Transparent [Spec [false] 2 (Some 2); test] (Then px px).
Example true_but_unproved :
  certify [twice; pick Transparent] = exact 0 /\
  verdict (certify [twice; pick Declared]) = Unproved /\
  program [twice; pick Declared] 0 fresh = [oneSlot 1; oneSlot 2].
Proof. vm_compute. repeat split. Qed.

(* Finding 4. The report words. *)
Definition unsupportedDef := Def Transparent [Spec [false] 0 None] (Invalid Comparison).
Example earliest_definition_wins :
  verdict (certify [dup; unsupportedDef]) = Unsupported /\
  verdict (certify [unsupportedDef; dup]) = Reject.
Proof. vm_compute. repeat split. Qed.
Example one_definition_blocks_every_query :
  infer [pick Transparent; dup] Skip [] = Problem CountViolation /\
  infer [dup; pick Transparent] (Call 1 [x]) fresh = Problem CountViolation.
Proof. vm_compute. repeat split. Qed.
Example unreached_constructs_are_accepted :
  infer [] (Then Fail (Invalid Comparison)) [] = exact 0 /\
  infer [pick Transparent] (Then (Then (bindTo x 3) px) (Invalid Comparison)) fresh = exact 0 /\
  verdict (infer [pick Transparent] (Then (Then (bindTo x 2) px) (Invalid Comparison)) fresh)
    = Unsupported.
Proof. vm_compute. repeat split. Qed.
Definition never v := Def v [Spec [false] 0 (Some 0)] Fail.
Example zero_maximum_skips_the_rest :
  infer [never Declared] (Then px (Read y)) pair = exact 0 /\
  infer [Def Declared [Spec [false] 0 (Some 1)] Fail] (Then px (Read y)) pair = Problem BadRead.
Proof. vm_compute. repeat split. Qed.
Example words_and_causes :
  infer [pick Transparent] (Call 0 [Slot 5]) fresh = Problem Aliased /\
  infer [] (Eq (Slot 5) (Lit 1)) fresh = Problem BadRead /\
  infer [pick Transparent] (Call 0 [x;y]) pair = Problem MissingMode /\
  infer [pick Transparent] (Call 3 [x]) fresh = Problem MissingMode /\
  infer [] (Eq (Lit 1) (Lit 1)) [] = Problem Outside.
Proof. vm_compute. repeat split. Qed.

(* Finding 5. The evaluator reads the mode table, and a fault is an entry
   of the trace: later answers still follow it. *)
Example evaluator_reads_the_table :
  program [onlyOut Transparent] 0 [Some 1] = [Fault MissingMode] /\
  program [pick Transparent] 0 [Some 1] = [oneSlot 1] /\
  run (program []) (Or (Read x) (bindTo x 1)) fresh = [Fault BadRead; oneSlot 1].
Proof. vm_compute. repeat split. Qed.

(* Finding 6. Agreement needs certification: an uncertified definition
   that faults in its general mode. *)
Definition linkDef :=
  Def Transparent [Spec [false;false] 0 None; Spec [true;true] 0 None] (Eq x y).
Example agreement_needs_certification :
  ok (certify [linkDef]) = false /\
  program [linkDef] 0 pair = [Fault FreshLink] /\
  program [linkDef] 0 [Some 1;Some 1] = [row 1 1].
Proof. vm_compute. repeat split. Qed.
(* A query may answer with unbound slots. A definition may not. *)
Example open_query :
  infer [] Skip pair = exact 1 /\ run (program []) Skip pair = [Give pair] /\
  certify [Def Transparent [Spec [false] 1 (Some 1)] Skip] = Problem OpenReturn.
Proof. vm_compute. repeat split. Qed.

(* The conclusion of infer_sound, searched for a counterexample: an accepted
   query whose run faults, loses a binding or has a count outside its bounds.
   The theorem says there is none. This checks that it says what we read. *)
Definition keepsB (a b:cell) :=
  match a,b with None,_ => true | Some n,Some m => n =? m | Some _,None => false end.
Fixpoint extendsB (s r:frame) :=
  match s,r with [],[] => true | a::s,b::r => keepsB a b && extendsB s r | _,_ => false end.
Definition inRange l (u:option nat) n :=
  (l <=? n) && match u with Some m => n <=? m | None => true end.
Definition bad ds g s :=
  match infer ds g s with
  | Problem _ => false
  | Bounds l u => let t := run (program ds) g s in
      negb (forallb (fun a => match a with Give r => extendsB s r | Fault _ => false end) t
            && inRange l u (length t))
  end.
Definition bodies : list goal :=
  [offer 1 2; offer 1 1; bindTo x 1; bindTo x 7; Skip; Fail; Or (bindTo x 1) Skip;
   Or (bindTo x 7) (bindTo x 1); Local (Then (bindTo x 2) (Eq y x)); px; Then px px;
   Or px (bindTo x 7); Then px (bindTo x 7); Local (Then (Call 0 [x]) (Eq y x))].
Definition tables : list (list contract) :=
  [[generate;test]; [Spec [false] 0 None; Spec [true] 0 None]; [test]; [generate];
   [Spec [false] 1 (Some 2); Spec [true] 0 (Some 2)];
   [Spec [false] 0 (Some 4); Spec [true] 0 (Some 4)]].
Definition heads :=
  flat_map (fun v => flat_map (fun ms => map (Def v ms) bodies) tables) [Transparent;Declared].
Definition earlier := [pick Transparent; pick Declared; two Declared 7 7; two Transparent 1 7;
   Def Declared [Spec [false] 0 None; Spec [true] 0 None] (offer 7 9)].
Definition libraries :=
  map (fun d => [d]) heads ++ flat_map (fun d => map (fun b => [d;b]) earlier) heads.
Definition goals : list goal :=
  [px; Then px px; Then px (bindTo x 7); Then px (bindTo x 1); Then px (Call 1 [x]); mixed;
   Or px px; Then px py; Then (Then px py) (Eq x y); Then (Call 1 [x]) px;
   Local (Then (Call 0 [x]) (Eq y x)); Then (Or (bindTo x 7) Skip) px;
   Then px (Then (Call 1 [y]) (Eq x y)); Call 0 [Lit 7]; Call 0 [Lit 50];
   Then px (Then (bindTo y 50) (Eq x y))].
Definition frames : list frame :=
  [[None]; [Some 1]; [Some 7]; [Some 50]; [None;None]; [Some 50;None]; [None;Some 9];
   [Some 7;Some 7]].
Definition searched :=
  flat_map (fun ds => flat_map (fun g => map (fun s => (ds,g,s)) frames) goals) libraries.
Definition count (f:list definition -> goal -> frame -> bool) :=
  N.of_nat (length (filter (fun c => let '(ds,g,s) := c in f ds g s) searched)).
Example no_accepted_run_breaks_its_bounds :
  (N.of_nat (length searched), count (fun ds g s => ok (infer ds g s)), count bad)
  = (129024, 44680, 0)%N.
Proof. vm_compute. reflexivity. Qed.
`;

const dir = process.env["proofdir"];
if (!dir) throw new Error("set proofdir to the directory that holds the Mode modules");
writeFileSync(`${dir}/CmpBase.v`, base);
writeFileSync(
  `${dir}/CmpBodies.v`,
  `Require Export CmpBase.\nImport ListNotations.\n${bodyDefinitions.join("\n")}\n`,
);
const perChunk = Math.ceil(cases.length / chunks);
names.forEach((name, k) => {
  const part = cases.slice(k * perChunk, (k + 1) * perChunk);
  writeFileSync(
    `${dir}/${name}.v`,
    `Require Import CmpBodies.\nImport ListNotations.\n` +
      `Definition cases : list case := [\n${part.join(";\n")}].\n` +
      `Definition disagreements :=\n` +
      `  Eval vm_compute in length (filter (fun c => negb (agreesRun c)) cases).\n` +
      `Definition classes := Eval vm_compute in tally 14 (map classify cases).\n` +
      `Definition visibility := Eval vm_compute in tally 5 (map visClass cases).\n`,
  );
});
writeFileSync(`${dir}/CmpTotal.v`, totals);
writeFileSync(`${dir}/Probes24.v`, probes);
console.log(`${programs.length} programs, the interpreter accepts ${accepted}`);
console.log(`${bodyDefinitions.length} bodies, ${chunks} chunks, written to ${dir}`);
```
