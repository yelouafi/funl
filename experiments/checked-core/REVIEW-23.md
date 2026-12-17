# Twenty-third review, of the revised design note at eb66691

A check of the revision of [RELATIONAL-TARGETS.md](RELATIONAL-TARGETS.md),
of the replay file [sweeps/RELATIONAL.md](sweeps/RELATIONAL.md) and of
the section
[Relational experiment](../../docs/departures.md#relational-experiment)
that `eb66691` adds to `docs/departures.md`. No Coq and no TypeScript
changed. [REVIEW-22.md](REVIEW-22.md) covers the first version of the
note.

The nine decisions recorded in `docs/departures.md` are the owner's.
This review takes them as given and only checks that the documents
record them faithfully. `4bd8780` is still not reviewed, by the owner's
choice.

To review a design that has no checker yet, I wrote the fragment of
section 2 as a small interpreter, from the note alone, and compared it
with the Machine on 107,672 programs. The interpreter and every test
are in the [appendix](#appendix-interpreter-and-tests), as one script
that checks its own totals.

The short version:

- The revision answers REVIEW-22. Every example runs as stated and both
  replay blocks reproduce.
- The interpreter never accepts a program on which the Machine gives
  other answers, another order, or gets stuck. I found no soundness
  problem in the design.
- Mode agreement holds on 29,832 specialised runs. The seven laws hold.
- What remains is coherence: one predictable limit that the note should
  state as a rule, three report words that the note's own table applies
  unevenly, one case that the note decides only through a law, and one
  open question about transparent definitions.
- The fragment refuses 14,237 programs on which the Machine finishes
  with complete answers. Finding 7 says which rules cost what.
- Six restrictions are in the note and not among the nine decisions.
  They are listed for the owner.

I recommend no further round on paper. Findings 1 to 5 each need a
paragraph in the note, and they can be settled while the first checker
is written. The appendix can serve as its test oracle. I adopted
nothing.

## Verified

- **The replay file.** Block 1 prints `57 rows, 0 mismatches`. Block 2
  prints `Original examples: 126`, the counts `[ 36, 36, 9 ]` and
  `Total Machine runs: 379`. The file asks for Node 24. I ran it on
  Node 22.23, which was enough.
- **Links.** Every relative link and anchor of the note, of the replay
  file and of the new section resolves.
- **The record of the decisions.** The nine entries say what the owner
  accepted. Decision 1's sentence about Essential Verse, "verifies
  effects on ground arguments", matches `docs/language.md` and
  `docs/verify.md`.
- **The note's own examples.** The Machine outcomes of the seven rows
  of section 4, the four modes of `edge`, the zero answers of
  `edge[x,x]`, the rows of section 3 and the `fan` example of section 1
  are as stated. The bounds of the "Declared" columns follow from the
  two declared rows of `pick` by multiplying and adding intervals. I
  composed those by hand, since no checker exists.
- **The count of cases.** Two inputs and two distinct literals do give
  ten equality patterns.

The tests of the appendix, all run at `eb66691`:

| Test                                                  |                         Size | Result                                                                                    |
| ----------------------------------------------------- | ---------------------------: | ----------------------------------------------------------------------------------------- |
| Interpreter against the Machine                       |             107,672 programs | 75,740 accepted, all with the same answers in the same order. 31,932 refused (finding 7). |
| Mode agreement, on the Machine and on the interpreter | 1,224 relations, 29,832 runs | No disagreement. No specialisation of an accepted mode is refused.                        |
| The seven laws of section 5                           |  20 or 500 instances per law | No difference, on either.                                                                 |
| Single programs quoted below                          |                  27 programs | As stated in the findings.                                                                |

These are runs. They prove nothing beyond the programs enumerated:
relations of one or two arguments, at most three alternatives, calls
two deep, literals 1 to 4.

## What happened to the findings of REVIEW-22

| Finding of REVIEW-22                         | In the revision                                                                                                                                  |
| -------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------ |
| 1. Earlier work not cited                    | Answered. "What we reuse" names the verifier, Design A and Lemma W.                                                                              |
| 2. Distinctness rests on an unstated premise | Answered. Mode agreement is now a proof obligation with a definition. Finding 4 below says what is left.                                         |
| 3. The first fragment admits stuck programs  | Answered. Equations are restricted, and arithmetic, comparisons and collectors are out. The interpreter never accepts a program that gets stuck. |
| 4. Hiding a body weakens the verdict         | Answered by wording and by the two columns of section 3. See finding 5 below.                                                                    |
| 5. The path to append                        | Answered. Section 6 lists what is missing.                                                                                                       |
| 6. Five departures                           | Answered. They are among the nine decisions.                                                                                                     |
| 7. The plan                                  | Answered. Five stopping criteria, finite and checkable.                                                                                          |

## Findings

### 1. Swapping two equations changes the verdict

```text
p(x: any) := exists y { x = y; y = 2 };      p(x: any) := exists y { y = 2; x = y };
exists x { p[x]; x }                         exists x { p[x]; x }
```

Both give 2 on the Machine. With `x` fresh, the left one is
"unsupported", because `x = y` is reached while both sides are fresh.
The right one is accepted. This is what section 2 says, and it follows
from decision 3, checking left to right. It is not a defect.

It is the limit a programmer will meet first, so the note should state
it as a rule they can apply without running the checker: **an equation
needs one known side when it is reached**. The message should say which
equation to move. In the sweep this rule refuses 4,695 programs that
the Machine completes with known answers.

The same cause already appears in section 4 under another word. In
`y := x + 1; x = 2; y` an operation is reached before a binding that
the Machine would wait for, and the row says "reject". Here the row
says "unsupported". Finding 2 is about that.

### 2. The three report words are applied unevenly

Section 4 defines reject, unsupported and unproved. Its own table does
not follow one rule.

| Row                    | The note says           | Compare with                                                                                                                    |
| ---------------------- | ----------------------- | ------------------------------------------------------------------------------------------------------------------------------- |
| `x + 1 = 3`, `x` fresh | Unsupported equation    | `y := x + 1; x = 2; y` is a rejected read. `x + 1` reads the same fresh `x`, and decision 2 rejects reads of unbound variables. |
| `pick[()]`             | Unsupported input shape | `(() + 1; fail)` is rejected. Both put a tuple where a number is required.                                                      |
| `p(x) := (x < 3; x)`   | "No generating mode"    | This is none of the three words.                                                                                                |
| `x = y`, both fresh    | Unsupported link        | A read before its binding is rejected (finding 1).                                                                              |

The note needs a rule that gives every program exactly one word, and
an order of precedence when two apply. One possible rule, as a
suggestion:

1. **Unsupported** is decided on the text alone: a construct outside
   the fragment, such as a collector, a comparison, a tuple passed as
   a value or arithmetic that feeds another goal.
2. Then the bindings, left to right. A read of an unbound variable is
   a **reject**, by decision 2. A link between two fresh variables and
   a fresh variable in two output positions are **unsupported**,
   because a later fragment may accept them.
3. Then the counts. **Reject** when an input refutes the declared
   count, **unproved** when the checker can neither establish nor
   refute it.

Whatever the rule, `x + 1 = 3` and `pick[()]` should get the same word
as their neighbours. Note also that "unproved" can only arise through a
declared callee. With transparent definitions every count in this
fragment is finite and exact.

### 3. A call whose mode depends on the path

```text
pick(x: any) := (x = 1) | (x = 2);
exists x { ((x = 1) | 99); pick[x]; x }
```

The Machine gives 1, 1, 2. After the first goal `x` is bound on one
path and fresh on the other, so the call uses `pick(in)` once and
`pick(out)` once. Section 2 does not say what a static checker reports
here. It could follow each path, or refuse because the mode is not
known at the call.

The note already decides this, in section 5. The seventh law, with
`A` as `x = 1`, `B` as `skip` and `C` as `pick[x]`, requires this
program to get the verdict of `(x = 1; pick[x]) | (99; pick[x])`. So
the checker must follow each path separately and must not merge the
binding states of two alternatives. With transparent `pick` the count
is exactly 3. With declared `pick` it is 2 to 3. Say this in section 2,
because it rules out the cheapest implementation.

A second case has no stated report: a relation declared in one mode
and called in another, such as `pick` declared only as `out Number` and
called with a known input.

### 4. Mode agreement holds, and "certified together" needs a definition

Agreement, as section 1 defines it, held in every run. It also held on
the Machine for the 19 relations that the fragment refuses and the
Machine completes with known answers. In the enumeration, fixing an
argument of an accepted mode never led to a refusal. This is expected:
a known input can only make an equation fail earlier.

Two points of wording remain.

- The definition relates a mode to the modes that fix some of its
  outputs. Two modes where neither fixes the other, such as `in, out`
  and `out, in`, are related only through `in, in`. That is enough to
  give every pair of values the same number of occurrences in both. The
  order of one says nothing about the order of the other. This is the
  right guarantee. State it, because `e(x, y) := (x = y)` has those two
  modes and no `out, out` mode to connect them.
- "A client can use it across a hidden definition only when both modes
  are certified together." No declaration says this yet. In this
  fragment every relation has a body, and all its declared modes are
  checked against that one body. Once the theorem of section 1 is
  proved, agreement holds for every declared relation and every client
  may use it. The caveat only concerns a relation assumed without a
  body, which the fragment does not have. Either say so, or give the syntax that marks modes as
  certified together.

### 5. What a transparent summary is

Section 3 gives `[x=1, x=2]` as a candidate summary for `pick`. For the
examples of the note, a summary is the body rewritten as an ordered list
of alternatives, each a set of equalities. Two questions follow.

- **Is this different from inlining?** For this fragment the summary
  holds everything the body does. Decision 8 is then, for now, a choice
  of representation. That is fine. The note should say it, so that
  nobody expects a saving that is not there yet.
- **Where is a transparent definition checked?** The verdict of
  finding 1 depends on the order of the equations inside one
  alternative. A set of equalities forgets that order. So either the
  summary keeps the order, or the definition is checked once, per mode,
  where it is written, and the summary is used only for counting. The
  second reading means a transparent relation still has modes. The note
  does not say which.

### 6. Laws

The seven laws hold, on the interpreter and on the Machine. Two
additions:

- `fail ; A = fail` is missing. It holds for answers. It holds for
  verdicts only if the checker does not examine a goal that no solution
  reaches: `fail; (x = y)` with both fresh must be accepted. Section 2
  says a read must have its value "when reached", so I take that as
  intended. Add the law, because it pins that choice.
- `A ; fail = fail` holds for answers and cannot hold for verdicts.
  `(x = y); fail` with both fresh is unsupported, and `fail` is
  accepted. Section 2 wants this: "Reject an invalid read even if later
  work would fail." List it as a law that deliberately does not hold,
  so that nobody adds it later.

The note is right to leave out `A ; (B | C) = (A ; B) | (A ; C)`. It
changes the order: `pick[x]; (99 | 99)` gives 1, 1, 2, 2 and the other
side gives 1, 2, 1, 2. It differs on 9 of 500 instances.

### 7. What the restrictions cost

Of 107,672 programs the interpreter refuses 31,932. On 17,695 of those
the Machine returns an answer that contains an unbound variable, and
refusing is plainly right. The other 14,237 finish on the Machine with
complete answers.

| Rule                                     | Refused, Machine complete | Smallest example                            | Machine |
| ---------------------------------------- | ------------------------: | ------------------------------------------- | ------- |
| A successful arm must bind every output  |                     7,550 | `p(x: any) := 99;` then `p[x]; x = 2; x`    | 2       |
| No link between two fresh variables      |                     4,695 | the left program of finding 1               | 2       |
| A fresh variable in two output positions |                     1,992 | `e(x: any, y: any) := fail;` then `e[x, x]` | none    |

The programs were built to press on these rules, so the proportions say
nothing about ordinary code. The table says where the first complaints
will come from. The first row is the price of the meaning of `out`. The
second is finding 1. The third could be accepted later by rewriting
`e[x, x]` as `e[x, y]; x = y`, which the note itself offers to the
programmer.

No accepted program disagrees with the Machine. Under decision 6 that
is the comparison the owner asked for.

## Beyond the nine decisions

The note adds these restrictions. None of them changes what a program
means. Each is reported as unsupported or rejected. The nine decisions
do not name them, so they are the owner's to accept and to record.

| Restriction                                                    | The Machine today                         |
| -------------------------------------------------------------- | ----------------------------------------- |
| Two fresh variables cannot be linked                           | Link them and continue                    |
| Fresh variables in output positions must be pairwise distinct  | Run `edge[x,x]` and give zero answers     |
| A successful arm must bind every promised output               | Return with the variable still unbound    |
| Comparisons are out, even on known inputs                      | `p[1]` for `(x < 3; x)` gives 1           |
| Arithmetic that feeds another goal is unsupported              | `pick[x]; y = x + 1; pick[y]` gives (1,2) |
| A fault is rejected even when a later failure would discard it | `(() + 1; fail)` gives no answers         |

The last one is already the position of the ground model. The third
follows from what `out` means under decision 1. The note also keeps the
public shapes and the count intervals. The question of contract shapes
has been open since REVIEW-19 and this note does not close it.

## For the owner

1. Accept or refuse the six restrictions above, and say whether they
   belong in `docs/departures.md`.
2. Choose the rule for the three report words (finding 2).
3. Confirm that the checker follows each path separately (finding 3).
   The seventh law already requires it.
4. Decide whether a transparent definition has modes (finding 5).
5. Still open from earlier reviews: contract shapes, the demand policy
   under `One`, and how widely to state the sharing guarantee.

## Not checked

- A static checker. None exists. The interpreter runs programs. It does
  not compute counts from declarations.
- The laws on verdicts. Part 3 compares answers. With its operands the
  interpreter refuses nothing, so both sides are always accepted.
- Relations of three arguments, calls more than two deep, literals
  beyond 4.
- Mode agreement for unary relations as a separate enumeration.
- The rewriter of Essential Verse. Its behaviour is taken from funl's
  documents.
- Node 24, which the replay file asks for.
- `4bd8780`.

## Appendix: interpreter and tests

Save the script as `probe23.ts` in the root of the repository and run
`node probe23.ts`. Or run it without creating a file:

````sh
sed -n '/^```ts$/,/^```$/p' experiments/checked-core/REVIEW-23.md |
  sed '1d;$d' | node --input-type=module-typescript
````

It takes about two minutes and ends with `63 checks, 0 mismatches` at
`eb66691`. Part 0 is the interpreter, about 180 lines. It was written
from section 2 of the note and shares no code with the Machine. Parts 1
to 4 are the tests in the table above. One checked row and a few
printed examples show the Machine's names for unbound variables, such
as `?x#1`. Those names may change.

```ts
// Appendix to REVIEW-23. Save as probe23.ts in the repository root and run
//   node probe23.ts
// It takes about two minutes and ends with a line "N checks, 0 mismatches".
//
// Part 0 is a reference interpreter for section 2 of RELATIONAL-TARGETS.md at
// eb66691, written from the note alone. It shares no code with the Machine.
// Parts 1 to 4 compare it with the Machine (src/index.ts).
import { Machine, parse } from "./src/index.ts";

// ---------------------------------------------------------------- Part 0
// Reference interpreter. A solution is a binding environment. Goals run left
// to right, each solution passes its bindings on, and both alternatives start
// from the same incoming bindings.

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

type Verdict = { ok: true; answers: string[] } | { ok: false; kind: string; why: string };

/** Run a query: `vars` start fresh, the goal runs, then every variable is read. */
function query(rels: Rel[], vars: string[], g: Goal): Verdict {
  const table = new Map(rels.map((r) => [r.name, r]));
  try {
    const solutions = solve(g, new Map(vars.map((v) => [v, undefined])), table);
    const answers = solutions.map((s) => {
      const read = vars.map((v) => {
        const value = s.get(v);
        if (value === undefined) throw new Refused("reject", "read of an unbound variable");
        return String(value);
      });
      const [only] = read;
      if (only === undefined) return "0";
      return read.length === 1 ? only : "(" + read.join(", ") + ")";
    });
    return { ok: true, answers };
  } catch (e) {
    if (e instanceof Refused) return { ok: false, kind: e.kind, why: e.why };
    throw e;
  }
}

// Rendering to Funl source. `skip` is the discarded literal 99, as in the note.
const termText = (t: Term): string => (isVar(t) ? t.v : String(t.n));
function show(g: Goal): string {
  switch (g.k) {
    case "skip":
      return "99";
    case "fail":
      return "fail";
    case "eq":
      return `(${termText(g.l)} = ${termText(g.r)})`;
    case "call":
      return `${g.f}[${g.args.map(termText).join(", ")}]`;
    case "seq":
      return `(${show(g.a)}; ${show(g.b)})`;
    case "or":
      return `(${show(g.a)} | ${show(g.b)})`;
    case "ex":
      return `exists ${g.vars.join(", ")} { ${show(g.body)} }`;
  }
}
function source(rels: Rel[], vars: string[], g: Goal): string {
  const defs = rels
    .map((r) => `${r.name}(${r.params.map((p) => p + ": any").join(", ")}) := ${show(r.body)};\n`)
    .join("");
  const [only] = vars;
  if (only === undefined) return defs + `(${show(g)}; 0)`;
  const read = vars.length === 1 ? only : "(" + vars.join(", ") + ")";
  return defs + `exists ${vars.join(", ")} { ${show(g)}; ${read} }`;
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

// ---------------------------------------------------------------- Shared

type Run = { status: string; answers: string[] };
const machineCache = new Map<string, Run>();
function machine(src: string): Run {
  const cached = machineCache.get(src);
  if (cached) return cached;
  let run: Run;
  try {
    const m = new Machine(parse(src)).run();
    run = { status: m.status, answers: m.answers.map((a) => a.text) };
  } catch (e) {
    run = { status: "ERROR " + String(e).slice(0, 80), answers: [] };
  }
  machineCache.set(src, run);
  return run;
}
const runText = (r: Run): string => `${r.status} [${r.answers.join(" | ")}]`;
const verdictText = (q: Verdict): string =>
  q.ok ? `[${q.answers.join(" | ")}]` : `${q.kind}: ${q.why}`;
const same = (a: unknown, b: unknown): boolean => JSON.stringify(a) === JSON.stringify(b);

let checks = 0;
let mismatches = 0;
function expect(label: string, got: unknown, want: unknown): void {
  checks++;
  if (same(got, want)) return;
  mismatches++;
  console.log(`MISMATCH ${label}: got ${JSON.stringify(got)}, expected ${JSON.stringify(want)}`);
}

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

// ---------------------------------------------------------------- Part 1
// Differential test. Every program is run by the interpreter and by the
// Machine. An accepted program must give the same answers in the same order.
// A refused program is counted by reason and by what the Machine does.

type Smallest = { src: string; model: string; machine: string };
const classes = new Map<string, { n: number; smallest: Smallest }>();
let total = 0;
let agree = 0;
function record(cls: string, entry: Smallest): void {
  const seen = classes.get(cls);
  if (!seen) classes.set(cls, { n: 1, smallest: entry });
  else {
    seen.n++;
    if (entry.src.length < seen.smallest.src.length) seen.smallest = entry;
  }
}
function compare(rels: Rel[], vars: string[], g: Goal): void {
  total++;
  const src = source(rels, vars, g);
  const m = machine(src);
  const q = query(rels, vars, g);
  if (q.ok) {
    if (m.status === "complete" && same(m.answers, q.answers)) {
      agree++;
      return;
    }
    const sameBag = same([...m.answers].sort(), [...q.answers].sort());
    const cls =
      m.status !== "complete"
        ? "ACCEPTED, machine " + m.status
        : sameBag
          ? "ACCEPTED, order differs"
          : "ACCEPTED, answers differ";
    record(cls, { src, model: verdictText(q), machine: runText(m) });
    return;
  }
  const open = m.answers.some((a) => a.includes("?"));
  const machineClass =
    m.status !== "complete" ? "machine " + m.status : open ? "machine open" : "machine ground";
  record(`${q.kind}: ${q.why} / ${machineClass}`, { src, model: q.kind, machine: runText(m) });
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
const afterUnary = total;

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
const afterCalling = total;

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
const afterBinary = total;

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

console.log("Part 1. Differential test");
console.log(
  `programs: ${total} (unary ${afterUnary}, calling ${afterCalling - afterUnary}, ` +
    `binary ${afterBinary - afterCalling}, wrappers ${total - afterBinary})`,
);
console.log(`accepted, and the Machine gives the same ordered answers: ${agree}`);
const sortedClasses = [...classes].sort((a, b) => a[0].localeCompare(b[0]));
for (const [cls, c] of sortedClasses) {
  console.log(`${c.n}  ${cls}`);
  console.log(`    smallest: ${JSON.stringify(c.smallest.src)} -> ${c.smallest.machine}`);
}
expect(
  "programs",
  [total, afterUnary, afterCalling - afterUnary, afterBinary - afterCalling],
  [107672, 22608, 37500, 33649],
);
expect("accepted and equal", agree, 75740);
expect(
  "refused classes",
  sortedClasses.map(([cls, c]) => [cls, c.n]),
  [
    ["reject: an arm returns without binding a promised output / machine ground", 7550],
    ["reject: an arm returns without binding a promised output / machine open", 13680],
    ["unsupported: link between two fresh variables / machine ground", 4695],
    ["unsupported: link between two fresh variables / machine open", 2971],
    ["unsupported: same fresh variable in two output positions / machine ground", 1992],
    ["unsupported: same fresh variable in two output positions / machine open", 1044],
  ],
);

// ---------------------------------------------------------------- Part 2
// Mode agreement by enumeration. For a binary relation e accepted with two
// fresh arguments, fixing one or both arguments to 1..4 must give exactly the
// matching original answers, in order and with duplicates. Checked on the
// Machine and on the interpreter.

const agreementArms: Goal[] = [
  seq(eq(x, N(1)), eq(y, N(1))),
  seq(eq(x, N(1)), eq(y, N(2))),
  seq(eq(x, N(2)), eq(y, N(1))),
  seq(eq(x, N(2)), eq(y, N(2))),
  seq(eq(x, N(3)), eq(y, N(1))),
  seq(eq(x, N(1)), eq(y, x)),
  seq(eq(y, N(2)), eq(x, y)),
  eq(x, y),
  eq(x, N(1)),
  skip,
  fail,
  seq(eq(y, N(1)), eq(x, N(2))),
];
const families: Rel[][] = [];
for (const arms of upTo3(agreementArms)) {
  families.push([{ name: "e", params: ["x", "y"], body: alternatives(arms) }]);
}
for (const a of agreementArms) {
  for (const b of agreementArms) {
    const w: Rel = { name: "w", params: ["x", "y"], body: or(a, b) };
    const bodies: Goal[] = [
      call("w", y, x),
      seq(call("w", x, y), call("w", y, x)),
      ex(["z"], seq(call("w", x, V("z")), call("w", V("z"), y))),
      or(call("w", x, y), call("w", y, x)),
      seq(call("w", x, y), call("w", x, y)),
    ];
    for (const body of bodies) families.push([w, { name: "e", params: ["x", "y"], body }]);
  }
}

type Row = [string, string];
type Specialisation = {
  vars: string[];
  goal: Goal;
  keep: (r: Row) => boolean;
  project: (r: Row) => string;
};
const values = [1, 2, 3, 4];
const specialisations: Specialisation[] = [];
for (const n of values) {
  specialisations.push({
    vars: ["y"],
    goal: call("e", N(n), y),
    keep: (r) => r[0] === String(n),
    project: (r) => r[1],
  });
  specialisations.push({
    vars: ["x"],
    goal: call("e", x, N(n)),
    keep: (r) => r[1] === String(n),
    project: (r) => r[0],
  });
  for (const m of values) {
    specialisations.push({
      vars: [],
      goal: call("e", N(n), N(m)),
      keep: (r) => r[0] === String(n) && r[1] === String(m),
      project: () => "0",
    });
  }
}
function parseRow(text: string): Row {
  const [first, second] = text.slice(1, -1).split(", ");
  if (first === undefined || second === undefined) throw new Error("not a pair: " + text);
  return [first, second];
}

const tally = {
  relations: 0,
  generalAccepted: 0,
  specialisedRuns: 0,
  machineDisagrees: 0,
  interpreterDisagrees: 0,
  specialisationRefused: 0,
  refusedButMachineGround: 0,
  machineDisagreesOutsideFragment: 0,
};
for (const family of families) {
  tally.relations++;
  const generalVerdict = query(family, ["x", "y"], call("e", x, y));
  const generalRun = machine(source(family, ["x", "y"], call("e", x, y)));
  const machineGround =
    generalRun.status === "complete" && !generalRun.answers.some((a) => a.includes("?"));
  if (!generalVerdict.ok && machineGround) tally.refusedButMachineGround++;
  if (!generalVerdict.ok && !machineGround) continue;
  if (generalVerdict.ok) tally.generalAccepted++;
  const general = generalRun.answers.map(parseRow);
  for (const special of specialisations) {
    tally.specialisedRuns++;
    const want = general.filter(special.keep).map(special.project);
    const run = machine(source(family, special.vars, special.goal));
    if (!(run.status === "complete" && same(run.answers, want))) {
      if (generalVerdict.ok) tally.machineDisagrees++;
      else tally.machineDisagreesOutsideFragment++;
    }
    if (generalVerdict.ok) {
      const verdict = query(family, special.vars, special.goal);
      if (!verdict.ok) tally.specialisationRefused++;
      else if (!same(verdict.answers, want)) tally.interpreterDisagrees++;
    }
  }
}
console.log("\nPart 2. Mode agreement");
console.log(tally);
expect("mode agreement", tally, {
  relations: 2604,
  generalAccepted: 1224,
  specialisedRuns: 29832,
  machineDisagrees: 0,
  interpreterDisagrees: 0,
  specialisationRefused: 0,
  refusedButMachineGround: 19,
  machineDisagreesOutsideFragment: 0,
});

// ---------------------------------------------------------------- Part 3
// The seven laws of section 5, one law the note leaves out, and two more.
// Operands are skip, fail, x = 1, x = 2 and pick[x]; x starts fresh or at
// 1, 2 or 3. Both sides are compared on their ordered values of x.

const pick: Rel = { name: "pick", params: ["x"], body: or(eq(x, N(1)), eq(x, N(2))) };
const pickTable = new Map([["pick", pick]]);
const operands: Goal[] = [skip, fail, eq(x, N(1)), eq(x, N(2)), call("pick", x)];
const starts: (number | undefined)[] = [undefined, 1, 2, 3];
function interpreterSide(g: Goal, start: number | undefined): string {
  try {
    return JSON.stringify(
      solve(g, new Map([["x", start]]), pickTable).map((s) => s.get("x") ?? "fresh"),
    );
  } catch (e) {
    if (e instanceof Refused) return e.kind;
    throw e;
  }
}
function machineSide(g: Goal, start: number | undefined): string {
  const bind = start === undefined ? "" : `x = ${start}; `;
  const run = machine(`pick(x: any) := (x = 1) | (x = 2);\nexists x { ${bind}${show(g)}; x }`);
  return run.status + JSON.stringify(run.answers.map((a) => a.replace(/\?.*/, "fresh")));
}
type Law = {
  name: string;
  arity: 1 | 3;
  sides: (a: Goal, b: Goal, c: Goal) => [Goal, Goal];
  differs: number;
};
const laws: Law[] = [
  { name: "A | fail = A", arity: 1, sides: (a) => [or(a, fail), a], differs: 0 },
  { name: "fail | A = A", arity: 1, sides: (a) => [or(fail, a), a], differs: 0 },
  { name: "A ; skip = A", arity: 1, sides: (a) => [seq(a, skip), a], differs: 0 },
  { name: "skip ; A = A", arity: 1, sides: (a) => [seq(skip, a), a], differs: 0 },
  {
    name: "(A | B) | C = A | (B | C)",
    arity: 3,
    sides: (a, b, c) => [or(or(a, b), c), or(a, or(b, c))],
    differs: 0,
  },
  {
    name: "(A ; B) ; C = A ; (B ; C)",
    arity: 3,
    sides: (a, b, c) => [seq(seq(a, b), c), seq(a, seq(b, c))],
    differs: 0,
  },
  {
    name: "(A | B) ; C = (A ; C) | (B ; C)",
    arity: 3,
    sides: (a, b, c) => [seq(or(a, b), c), or(seq(a, c), seq(b, c))],
    differs: 0,
  },
  {
    name: "left out: A ; (B | C) = (A ; B) | (A ; C)",
    arity: 3,
    sides: (a, b, c) => [seq(a, or(b, c)), or(seq(a, b), seq(a, c))],
    differs: 9,
  },
  { name: "extra: A ; fail = fail", arity: 1, sides: (a) => [seq(a, fail), fail], differs: 0 },
  { name: "extra: fail ; A = fail", arity: 1, sides: (a) => [seq(fail, a), fail], differs: 0 },
];
console.log("\nPart 3. Laws");
for (const law of laws) {
  let instances = 0;
  let interpreterDiffers = 0;
  let machineDiffers = 0;
  let example = "";
  const others = law.arity === 3 ? operands : [skip];
  for (const a of operands) {
    for (const b of others) {
      for (const c of others) {
        for (const start of starts) {
          instances++;
          const [left, right] = law.sides(a, b, c);
          if (interpreterSide(left, start) !== interpreterSide(right, start)) interpreterDiffers++;
          const machineLeft = machineSide(left, start);
          const machineRight = machineSide(right, start);
          if (machineLeft !== machineRight) {
            machineDiffers++;
            if (!example)
              example = `x ${start ?? "fresh"}: ${show(left)} -> ${machineLeft}, ${show(right)} -> ${machineRight}`;
          }
        }
      }
    }
  }
  console.log(
    `${law.name}: ${instances} instances, interpreter differs ${interpreterDiffers}, Machine differs ${machineDiffers}`,
  );
  if (example) console.log(`    e.g. ${example}`);
  expect(
    law.name,
    [instances, interpreterDiffers, machineDiffers],
    [law.arity === 3 ? 500 : 20, law.differs, law.differs],
  );
}
// A ; fail = fail holds for answers but not for verdicts: the left side can be refused.
// fail ; A = fail holds for both, because a goal that is never reached is never examined.
const linkThenFail = seq(eq(x, y), fail);
const failThenLink = seq(fail, eq(x, y));
expect(
  "(x = y); fail is refused",
  verdictText(query([], ["x", "y"], linkThenFail)),
  "unsupported: link between two fresh variables",
);
expect(
  "(x = y); fail on the Machine",
  runText(machine(source([], ["x", "y"], linkThenFail))),
  "complete []",
);
expect("fail; (x = y) is accepted", verdictText(query([], ["x", "y"], failThenLink)), "[]");
expect(
  "fail; (x = y) on the Machine",
  runText(machine(source([], ["x", "y"], failThenLink))),
  "complete []",
);

// ---------------------------------------------------------------- Part 4
// Single programs quoted in the review. First programs of the fragment, with
// the interpreter's verdict and the Machine's run. Then programs outside the
// fragment, on the Machine only.

const edge: Rel = {
  name: "edge",
  params: ["x", "y"],
  body: or(seq(eq(x, N(1)), eq(y, N(2))), seq(eq(x, N(2)), eq(y, N(1)))),
};
const keep: Rel = { name: "keep", params: ["x"], body: or(eq(x, N(2)), eq(x, N(3))) };
const meet: Rel = { name: "meet", params: ["x"], body: seq(call("pick", x), call("keep", x)) };
const linkFirst: Rel = { name: "p", params: ["x"], body: ex(["y"], seq(eq(x, y), eq(y, N(2)))) };
const linkLast: Rel = { name: "p", params: ["x"], body: ex(["y"], seq(eq(y, N(2)), eq(x, y))) };
const maybe: Rel = { name: "p", params: ["x"], body: or(eq(x, N(1)), skip) };
const wrap: Rel = { name: "w", params: ["x", "y"], body: call("edge", x, y) };
const diagonal: Rel = { name: "s", params: ["x"], body: call("edge", x, x) };

type InFragment = {
  label: string;
  rels: Rel[];
  vars: string[];
  goal: Goal;
  interpreter: string;
  machine: string;
};
const inFragment: InFragment[] = [
  {
    label: "link first",
    rels: [linkFirst],
    vars: ["x"],
    goal: call("p", x),
    interpreter: "unsupported: link between two fresh variables",
    machine: "complete [2]",
  },
  {
    label: "link last",
    rels: [linkLast],
    vars: ["x"],
    goal: call("p", x),
    interpreter: "[2]",
    machine: "complete [2]",
  },
  {
    label: "mode depends on the path",
    rels: [pick],
    vars: ["x"],
    goal: seq(or(eq(x, N(1)), skip), call("pick", x)),
    interpreter: "[1 | 1 | 2]",
    machine: "complete [1 | 1 | 2]",
  },
  {
    label: "mode depends on the path, generator first",
    rels: [pick],
    vars: ["x"],
    goal: seq(or(call("pick", x), skip), call("pick", x)),
    interpreter: "[1 | 2 | 1 | 2]",
    machine: "complete [1 | 2 | 1 | 2]",
  },
  {
    label: "sharing on one path only",
    rels: [edge],
    vars: ["x"],
    goal: seq(or(eq(x, N(1)), skip), call("edge", x, x)),
    interpreter: "unsupported: same fresh variable in two output positions",
    machine: "complete []",
  },
  {
    label: "missing output, bound later by the caller",
    rels: [maybe],
    vars: ["x"],
    goal: seq(call("p", x), eq(x, N(2))),
    interpreter: "reject: an arm returns without binding a promised output",
    machine: "complete [2]",
  },
  {
    label: "sharing through a wrapper",
    rels: [edge, wrap],
    vars: ["x"],
    goal: call("w", x, x),
    interpreter: "unsupported: same fresh variable in two output positions",
    machine: "complete []",
  },
  {
    label: "sharing inside a definition, fresh",
    rels: [edge, diagonal],
    vars: ["x"],
    goal: call("s", x),
    interpreter: "unsupported: same fresh variable in two output positions",
    machine: "complete []",
  },
  {
    label: "sharing inside a definition, input 1",
    rels: [edge, diagonal],
    vars: [],
    goal: call("s", N(1)),
    interpreter: "[]",
    machine: "complete []",
  },
  {
    label: "generate then fail",
    rels: [pick],
    vars: ["x"],
    goal: seq(call("pick", x), fail),
    interpreter: "[]",
    machine: "complete []",
  },
  {
    label: "input outside the table",
    rels: [pick],
    vars: ["x"],
    goal: seq(eq(x, N(3)), call("pick", x)),
    interpreter: "[]",
    machine: "complete []",
  },
  {
    label: "the opening program",
    rels: [pick],
    vars: ["x"],
    goal: seq(call("pick", x), call("pick", x)),
    interpreter: "[1 | 2]",
    machine: "complete [1 | 2]",
  },
  {
    label: "meet",
    rels: [pick, keep, meet],
    vars: ["x"],
    goal: call("meet", x),
    interpreter: "[2]",
    machine: "complete [2]",
  },
  {
    label: "edge, two outputs",
    rels: [edge],
    vars: ["x", "y"],
    goal: call("edge", x, y),
    interpreter: "[(1, 2) | (2, 1)]",
    machine: "complete [(1, 2) | (2, 1)]",
  },
  {
    label: "edge, then test equality",
    rels: [edge],
    vars: ["x", "y"],
    goal: seq(call("edge", x, y), eq(x, y)),
    interpreter: "[]",
    machine: "complete []",
  },
  {
    label: "edge, same fresh variable twice",
    rels: [edge],
    vars: ["x"],
    goal: call("edge", x, x),
    interpreter: "unsupported: same fresh variable in two output positions",
    machine: "complete []",
  },
  {
    label: "isolation",
    rels: [],
    vars: ["x"],
    goal: or(seq(eq(x, N(1)), eq(x, N(2))), eq(x, N(2))),
    interpreter: "[2]",
    machine: "complete [2]",
  },
  {
    label: "missing binding, read directly",
    rels: [],
    vars: ["x"],
    goal: or(eq(x, N(1)), skip),
    interpreter: "reject: read of an unbound variable",
    machine: "complete [1 | ?x#1]",
  },
];
console.log("\nPart 4. Single programs");
for (const row of inFragment) {
  const src = source(row.rels, row.vars, row.goal);
  const verdict = verdictText(query(row.rels, row.vars, row.goal));
  const run = runText(machine(src));
  console.log(
    `${row.label}\n    ${JSON.stringify(src)}\n    interpreter ${verdict}, Machine ${run}`,
  );
  expect(row.label + " (interpreter)", verdict, row.interpreter);
  expect(row.label + " (Machine)", run, row.machine);
}

const pickSource = "pick(x: any) := (x = 1) | (x = 2);\n";
const outside: [string, string][] = [
  ["exists x { x + 1 = 3; x }", "stuck []"],
  ["exists x { (x + 1; fail) }", "complete []"],
  ["(() + 1; fail)", "complete []"],
  [pickSource + "pick[()]", "complete []"],
  ["p(x: any) := (x < 3; x);\np[1]", "complete [1]"],
  ["p(x: any) := (x < 3; x);\nexists x { p[x] }", "stuck []"],
  ["exists x { y := x + 1; x = 2; y }", "complete [3]"],
  [pickSource + "exists x, y { y = x; pick[x]; pick[y]; (x, y) }", "complete [(1, 1) | (2, 2)]"],
  [pickSource + "exists x, y { pick[x]; y = x + 1; pick[y]; (x, y) }", "complete [(1, 2)]"],
];
for (const [src, want] of outside) {
  const run = runText(machine(src));
  console.log(`${JSON.stringify(src)} -> ${run}`);
  expect(src, run, want);
}

console.log(`\n${checks} checks, ${mismatches} mismatches`);
```
