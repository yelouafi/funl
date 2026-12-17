# Twenty-second review, of the design note at 98d7ee1

A check of [RELATIONAL-TARGETS.md](RELATIONAL-TARGETS.md), "What should
the verifier promise about a relation?", and of the paragraph that
`98d7ee1` adds to the README. This is a review of a design note. No Coq
and no TypeScript changed. [REVIEW.md](REVIEW.md) to
[REVIEW-21.md](REVIEW-21.md) cover the ground core.

Two things changed around the review. The owner has decided to stop
deepening the ground core and asked for a paper exercise before any new
Coq: a few target programs, each with the sentence the verifier should
say about it. And `4bd8780`, the answer to REVIEW-21, was not reviewed,
by the owner's choice.

The short version:

- Every runnable example in the note behaves as stated.
- The note is the right kind of document and about the right size. Its
  stopping criteria are the right shape.
- It does not cite two pieces of earlier work in this repository that
  cover much of what it proposes.
- The deduction that the two numbers are distinct is valid, and rests on
  a property that no declaration states.
- The first fragment is worded so that it admits programs that get stuck.
- It proposes five departures from Verse or from recorded funl positions
  and lists none of them. They need the owner's approval.

I recommend one revision of the note before any Coq.

## Verified

- The opening program, the three variants, the two tests of section 2,
  the four rows of section 3 and the three versions of `keep` give the
  stated answers on the Machine, in the stated order.
- `pick[2]` succeeds once, and `pick[3]` and `pick[()]` fail normally.
  The "missing" example gives 2 and then is stuck.
- The six debugger links decode to the programs shown. Both README
  anchors exist.
- In the reference core, `1 | 2` and `1 | 1` both check at exactly two
  numbers and not at one.
- The appendix is a script of 57 rows. Each row is a program with the
  answers of the Machine, or the verdict of the existing verifier. It
  reports no mismatch at `98d7ee1`. These are runs and prove nothing.

The note says 126 executions were checked. The commit holds no script,
so that figure cannot be reproduced.

## What the note gets right

- **The first test.** One definition, two directions and three outcomes
  that a caller has to be able to predict. It is small and it is not
  trivial.
- **The two tests of section 2.** A failed branch gives up its bindings,
  and a successful branch must supply the bindings its caller reads.
  These are the two obligations a store adds.
- **The table of `keep`.** It shows a limit of hidden bodies with three
  programs that all meet the declarations.
- **What does not carry over.** The note says that the old soundness and
  rewrite proofs do not extend to environments.
- **The stopping criteria.** Acceptance tests, a fixed list of proofs,
  the ground laws as regressions, and one review.

## Findings

### 1. Two pieces of earlier work are not cited

**The existing verifier already gives the verdicts of the known-input
mode.** With Verse's `<decides>`, which promises at most one result:

| Program                                                         | `verify` at `98d7ee1`                         |
| --------------------------------------------------------------- | --------------------------------------------- |
| `pick(x: int)<decides> := (x = 1) \| (x = 2)`                   | proved                                        |
| the same with `(x = 1) \| (x = 1)`                              | violated, "may give several results", `x = 1` |
| a caller that tests `pick[u]` and `keep[u]` on its own argument | proved                                        |
| a caller that reads `x + 1` after `(x = 1) \| 99`               | stuck, "+ needs two known operands"           |
| a caller that runs `pick[x]; pick[x]` on a fresh `x`            | inconclusive                                  |

The table of section 1 of the note, "`x` is 1, `x` is 2, any other
number", is what [docs/verify.md](../../docs/verify.md) calls worlds. The
diagnostic the note proposes for the duplicate exists in substance. What
is new is the last row: a call on a fresh variable.

**The proposal is close to Design A of the survey.**
[docs/verify-survey.md](../../docs/verify-survey.md) describes "a moded
determinism judgement (Mercury style, static)", with each variable ground,
free or unknown, a count interval and a flag for "may wait". The survey
lists its departures, among them "against the approved principle
'verdicts come from running only'". Its header records that Design B was
adopted on 2026-11-24. Design A rests on a sequential semantics and on a
conjecture, Lemma W, that relates it to the Machine's scheduler. The
note's "Execution passes a binding environment to the next goal" is that
sequential semantics.

The owner has said that this Coq experiment need not converge with the
TypeScript verifier, so neither document binds the note. The analysis in
them still applies. The note should say what it adds to Design A, which
of that design's listed costs it accepts, and whether its model is
related to the Machine or stands alone.

### 2. The distinctness deduction is valid, and its premise is unstated

The argument of section 3 is correct. If generating gives exactly two
numbers, testing gives at most one, and testing `n` succeeds as often as
`n` is generated, then the two numbers differ, and rows 3 and 4 give
exactly two.

The third premise is the one that carries the argument, and no
declaration states it. It is a property of the fragment in which the
definition is written. So a caller may use the deduction for a hidden
definition only if it knows which fragment that definition is in.

On the Machine the two directions agree for every body tried in which
each arm binds the variable to a literal, directly, through an alias or
through a call. Outside those, generating is stuck while testing
succeeds:

| Body of `p(x)`                       | `exists x { p[x]; x }` | `p[n]`                 |
| ------------------------------------ | ---------------------- | ---------------------- |
| `one{(x = 1) \| (x = 2)}`            | stuck, no answer       | succeeds for 1 and 2   |
| `all{(x = 1) \| (x = 2)}`            | stuck, no answer       | succeeds for every `n` |
| `if (x = 1) then { 10 } else { 20 }` | stuck, no answer       | succeeds for every `n` |
| `(x < 3; x)`                         | stuck, no answer       | succeeds for 1         |
| `(x = 1) \| (x > 5)`                 | 1, then stuck          | succeeds for 1 and 7   |
| `x + 1 = 3`                          | stuck, no answer       | succeeds for 2         |

I found no body where both directions finish with known answers and
disagree. That is a test.

The first two rows matter most. `one` and `all` are the centre of the
ground core, and they have no generating direction over an outer
variable: `exists x { one{ pick[x] }; x }` is stuck. Over a local
variable they work: `one{ exists x { pick[x]; x } }` gives 1. The note
leaves "the policy under `One`" open. It should say that the first
fragment has no collector, and that this is where the ground core and the
relations first meet.

### 3. The first fragment admits programs it does not intend

"Equations with at least one ground side" is too loose in three ways:

| Program                   | Meets the wording | On the Machine with a fresh `x`    |
| ------------------------- | ----------------- | ---------------------------------- |
| `x + 1 = 3`               | yes               | stuck                              |
| `(x = 1) \| 99`           | yes               | 1, then an answer with `x` unbound |
| `y = x; pick[x]; pick[y]` | no                | `(1,1)`, then `(2,2)`              |

The second row is the "missing" example of section 2 seen from the
definition: an arm that succeeds and binds nothing. The third is
harmless and is excluded. A wording that matches the intent is: one side
is a variable, and the other is a literal or a variable already bound.
The note should then say what the checker reports for the first two
rows.

### 4. The patterns of literals are a different domain from the reference core

The note proposes to "distinguish the equality patterns among inputs and
the finitely many literals in the program". Worked by hand, this gives
the tables of the note. For `pick` with a known `x` the cases are "`x` is
1", "`x` is 2" and "other", with counts 1, 1 and 0. For the duplicate
they are "`x` is 1" and "other", with counts 2 and 0.

Five consequences that the note should state:

- **It is not the four classes.** The reference core cannot tell 1 from
  2, as the note says. So this experiment reuses the method of the
  ground core, composition by consumers and the shape of the soundness
  statement, and none of its tables, its interface theorems or its laws.
- **It needs the whole program.** `keep[x]; pick[x]` gives 2. To count
  it, the caller needs the literals of both definitions. "With the body
  visible" therefore means inlining, and a summary per definition is not
  enough.
- **Arithmetic ends exactness.** `pick[x]; y = x + 1; pick[y]; (x, y)`
  gives exactly `(1, 2)`. With "no general arithmetic reasoning", `y` is
  unknown and the count is 0 to 2. So "exact counts with the body
  visible" holds for the four rows of section 3 and is not a property of
  the fragment.
- **It grows fast.** Two inputs and two literals already give ten
  patterns.
- **It counts and does not order.** The agreement of section 1 is stated
  "in order".

**Hiding a body weakens a verdict.** The same caller gets exactly 2 with
the body visible and 0 to 2 or 0 to 4 with declarations alone. That is
the same expression with two verdicts, which the owner has asked to
avoid unless a rule explains it. docs/verify.md already separates calls
taken by declaration from calls whose body runs. The rule a programmer
can be told is: a declared definition is known only by its declaration.
The note should adopt that rule or give another.

### 5. The path to append

Section 4 is accurate in its tables, with three corrections:

- The documented example is a function of two arguments over nested
  pairs. The relation of three places in the note is new. It runs both
  ways on the Machine and gives the three splits in the stated order.
- "Unfolding before inspecting the known tuple can search forever" is
  true of the leftmost order of Essential Verse.
  [docs/language.md](../../docs/language.md#running-backwards) says so.
  The Machine terminates even with the recursive call placed first,
  because of the approved check ahead of a fork.
- "Doesn't require adding nested pairs as values" is true of the flat
  tuples of the Coq core. On the Machine, nested pairs are how it is
  done: `exists a, b { a + b = (1, 2); (a, b) }` is stuck.

Four obstacles between the first fragment and append are not mentioned:

- `xs = (h, t)` with `h` and `t` fresh binds `xs` to a value that is
  partly known. "Bound or fresh" cannot describe it.
- The patterns of literals say nothing about append, which has no
  literal and values of any length.
- A count of `n+1` needs lengths. The reference judgment has none. The
  older size-indexed experiment of the README does.
- Recursion needs a contract for each mode, and a different argument
  that decreases in each.

None of these is a reason to change the first step. They belong in the
note, so that the first fragment is not read as most of the way.

### 6. Five departures need the owner's approval

The note says "No language change is assumed". None of the following
changes how a program runs. Each changes what the verifier accepts or
what it is checked against.

| Proposal of the note                              | Verse, or funl as recorded                                                                        |
| ------------------------------------------------- | ------------------------------------------------------------------------------------------------- |
| Mode declarations for each argument               | Verse has none. Effects are verified for ground arguments.                                        |
| Reject a read of an unbound variable              | The read waits and may resume. funl's approved position is "Findings are reported, not rejected". |
| A left-to-right mode check                        | Rules apply in any order. `exists x { y := x + 1; x = 2; y }` gives 3 and would be unsupported.   |
| Every accepted goal finishes                      | docs/verify.md promises a count "if the call's branch's run ends".                                |
| Execution modelled as an environment passed along | The Machine has a scheduler. Relating the two is Lemma W, a conjecture.                           |

Two smaller items. A discarded fault, `(() + 1; fail)`, finishes on the
Machine with no answer and fails the proposed safety check. That matches
the recorded position of the research model. And an answer with an
unbound variable, such as the second answer of
`exists x { ((x = 1) | 99); x }`, is outside both modes.

[docs/departures.md](../../docs/departures.md) is unchanged by this
commit. I adopted nothing.

### 7. The plan

The size of the first fragment is right once finding 3 is fixed. The
acceptance tests should include, with the expected report for each:

- the answer with an unbound variable, `exists x { ((x = 1) | 99); x }`;
- the read before its binding, `exists x { y := x + 1; x = 2; y }`;
- a definition with no generating direction, `(x < 3; x)`;
- a relation of two arguments called in each mix of modes;
- a relation that calls another, visible and hidden;
- arithmetic that reaches a test, as in finding 4.

Three of the stopping criteria need a sharper statement:

- "Terminate" is immediate without recursion.
- "Isolate alternatives" names no property to prove.
- "Check applicable laws again" and "record which ones have no
  counterpart" have no end condition. A fixed list would give one.

## For the owner

1. Approve or refuse each departure of finding 6.
2. Decide the rule for a declared definition: known only by its
   declaration, or inlined when its body is visible (finding 4).
3. Decide whether the experiment has to be related to the Machine, or
   stands alone as the ground core does (finding 1).
4. Contract shapes and the demand policy under `One` are where REVIEW-19
   left them. Finding 2 is the first place the second one matters here.

## Not checked

- The rewriter of Essential Verse. Its behaviour is taken from funl's
  documents.
- Agreement of the two directions beyond the bodies of the appendix.
- `4bd8780`.
- The examples of [docs/verify-forks.md](../../docs/verify-forks.md)
  against the proposed model.
- The debugger pages. Only the programs in the links were decoded and
  run.

## Appendix: runs

Save the script as `probe22.ts` in the root of the repository and run
`node probe22.ts`. It prints `57 rows, 0 mismatches` at `98d7ee1`. The
names of unbound variables in three rows, such as `?x#3`, are the
Machine's and may change.

```ts
// Appendix of REVIEW-22. Save as probe22.ts in the repository root and
// run `node probe22.ts`. Each row is a program and what the Machine, or
// the existing verifier, gave at 98d7ee1. The script prints the rows
// that no longer match and a count. These are runs, and prove nothing.
import { Machine, parse } from "./src/index.ts";
import { verify } from "./src/verify.ts";

const pick = "pick(x: any) := (x = 1) | (x = 2);\n";
const dup = "pick(x: any) := (x = 1) | (x = 1);\n";
const keep23 = "keep(x: any) := (x = 2) | (x = 3);\n";
const fresh = "\nexists x { p[x]; x }";
const docAppend =
  "append(xs: any, ys: any) :=\n" +
  "  (xs = (); ys) | (exists h, t { xs = (h, t); r := append[t, ys]; (h, r) });\n";
const relAppend =
  "app(xs: any, ys: any, zs: any) :=\n" +
  "  (xs = (); zs = ys) | (exists h, t, r { xs = (h, t); zs = (h, r); app[t, ys, r] });\n";
const relAppendCallFirst =
  "app(xs: any, ys: any, zs: any) :=\n" +
  "  (xs = (); zs = ys) | (exists h, t, r { xs = (h, t); app[t, ys, r]; zs = (h, r) });\n";
const splits = "complete [((), (1, (2, ()))) | ((1, ()), (2, ())) | ((1, (2, ())), ())]";

// [name, program, status and ordered answers]
const runs: [string, string, string][] = [
  // The examples of the note.
  ["twice", pick + "exists x { pick[x]; pick[x]; x }", "complete [1 | 2]"],
  [
    "independent",
    pick + "exists x, y { pick[x]; pick[y]; (x,y) }",
    "complete [(1, 1) | (1, 2) | (2, 1) | (2, 2)]",
  ],
  ["duplicate", dup + "exists x { pick[x]; pick[x]; x }", "complete [1 | 1 | 1 | 1]"],
  ["pick[2]", pick + "pick[2]", "complete [2]"],
  ["pick[3]", pick + "pick[3]", "complete []"],
  ["pick[()]", pick + "pick[()]", "complete []"],
  ["isolation", "exists x { ((x = 1; x = 2) | (x = 2)); x }", "complete [2]"],
  ["missing", "exists x { ((x = 1) | 99); x + 1 }", "stuck [2]"],
  ["row 1", pick + "exists x, y { pick[x]; y = x; x = y; (x,y) }", "complete [(1, 1) | (2, 2)]"],
  ["row 3", pick + "exists x, y { pick[x]; pick[y]; x = y; (x,y) }", "complete [(1, 1) | (2, 2)]"],
  [
    "keep 1 and 2",
    pick + "keep(x: any) := (x = 1) | (x = 2);\nexists x { pick[x]; keep[x]; x }",
    "complete [1 | 2]",
  ],
  ["keep 2 and 3", pick + keep23 + "exists x { pick[x]; keep[x]; x }", "complete [2]"],
  [
    "keep 3 and 4",
    pick + "keep(x: any) := (x = 3) | (x = 4);\nexists x { pick[x]; keep[x]; x }",
    "complete []",
  ],

  // Finding 2: generating against testing. Bodies where the two agree.
  [
    "alias first, fresh",
    "p(x: any) := exists y { y = x; (y = 1) | (y = 2) };" + fresh,
    "complete [1 | 2]",
  ],
  [
    "alias last, fresh",
    "p(x: any) := exists y { (y = 1) | (y = 2); x = y };" + fresh,
    "complete [1 | 2]",
  ],
  ["two calls, fresh", pick + keep23 + "p(x: any) := (pick[x]; keep[x]);" + fresh, "complete [2]"],
  ["two calls, test 2", pick + keep23 + "p(x: any) := (pick[x]; keep[x]);\np[2]", "complete [2]"],
  [
    "call twice in a choice, fresh",
    pick + "p(x: any) := pick[x] | pick[x];" + fresh,
    "complete [1 | 2 | 1 | 2]",
  ],
  [
    "call twice in a choice, test 1",
    pick + "p(x: any) := pick[x] | pick[x];\np[1]",
    "complete [1 | 1]",
  ],
  // Bodies where generating is stuck and testing succeeds.
  ["one, fresh", "p(x: any) := one{(x = 1) | (x = 2)};" + fresh, "stuck []"],
  ["one, test 2", "p(x: any) := one{(x = 1) | (x = 2)};\np[2]", "complete [2]"],
  ["all, fresh", "p(x: any) := all{(x = 1) | (x = 2)};" + fresh, "stuck []"],
  ["all, test 3", "p(x: any) := all{(x = 1) | (x = 2)};\n(p[3]; 3)", "complete [3]"],
  ["if, fresh", "p(x: any) := if (x = 1) then { 10 } else { 20 };" + fresh, "stuck []"],
  ["if, test 2", "p(x: any) := if (x = 1) then { 10 } else { 20 };\np[2]", "complete [20]"],
  ["comparison, fresh", "p(x: any) := (x < 3; x);" + fresh, "stuck []"],
  ["comparison, test 1", "p(x: any) := (x < 3; x);\np[1]", "complete [1]"],
  ["choice with a comparison, fresh", "p(x: any) := (x = 1) | (x > 5);" + fresh, "stuck [1]"],
  ["choice with a comparison, test 7", "p(x: any) := (x = 1) | (x > 5);\np[7]", "complete [7]"],
  ["one over an outer variable", pick + "exists x { one{ pick[x] }; x }", "stuck []"],
  ["all over an outer variable", pick + "exists x { all{ pick[x] }; x }", "stuck []"],
  ["one over a local variable", pick + "one{ exists x { pick[x]; x } }", "complete [1]"],
  ["all over a local variable", pick + "all{ exists x { pick[x]; x } }", "complete [(1, 2)]"],

  // Finding 3: the wording of the first fragment.
  ["ground side, stuck", "p(x: any) := (x + 1 = 3);" + fresh, "stuck []"],
  ["ground side, test 2", "p(x: any) := (x + 1 = 3);\np[2]", "complete [3]"],
  ["arm that binds nothing, fresh", "p(x: any) := (x = 1) | 99;" + fresh, "complete [1 | ?x#3]"],
  ["arm that binds nothing, test 1", "p(x: any) := (x = 1) | 99;\np[1]", "complete [1 | 99]"],
  ["open answer", "exists x { ((x = 1) | 99); x }", "complete [1 | ?x#1]"],
  [
    "two unbound sides, harmless",
    pick + "exists x, y { y = x; pick[x]; pick[y]; (x, y) }",
    "complete [(1, 1) | (2, 2)]",
  ],
  [
    "two arguments, both fresh",
    "r(x: any, y: any) := (x = 1; y = 2) | (x = y);\nexists x, y { r[x, y]; (x, y) }",
    "complete [(1, 2) | (?y'#10, ?y'#10)]",
  ],
  [
    "two arguments, first known",
    "r(x: any, y: any) := (x = 1; y = 2) | (x = y);\nexists y { r[1, y]; y }",
    "complete [2 | 1]",
  ],

  // Finding 4: where the patterns of literals stop.
  [
    "arithmetic reaches a test",
    pick + "exists x, y { pick[x]; y = x + 1; pick[y]; (x, y) }",
    "complete [(1, 2)]",
  ],
  [
    "literal of another definition",
    pick + keep23 + "exists x { keep[x]; pick[x]; x }",
    "complete [2]",
  ],

  // Finding 6: departures. Programs that finish and would be refused.
  ["read before the binding", "exists x { y := x + 1; x = 2; y }", "complete [3]"],
  ["fault discarded by a failure", "(() + 1; fail)", "complete []"],

  // Finding 5: append.
  [
    "documented append, forwards",
    docAppend + "append[(1, (2, ())), (3, ())]",
    "complete [(1, (2, (3, ())))]",
  ],
  [
    "documented append, backwards",
    docAppend + "exists a, b { (1, (2, ())) = append[a, b]; (a, b) }",
    splits,
  ],
  [
    "relation, forwards",
    relAppend + "exists z { app[(1, (2, ())), (3, ()), z]; z }",
    "complete [(1, (2, (3, ())))]",
  ],
  ["relation, backwards", relAppend + "exists a, b { app[a, b, (1, (2, ()))]; (a, b) }", splits],
  [
    "relation, backwards, call first",
    relAppendCallFirst + "exists a, b { app[a, b, (1, (2, ()))]; (a, b) }",
    splits,
  ],
  ["flat tuples, backwards", "exists a, b { a + b = (1, 2); (a, b) }", "stuck []"],
];

// [name, program, verdict of each declared function, in order]
const verdicts: [string, string, string][] = [
  ["known input, at most one", "pick(x: int)<decides> := (x = 1) | (x = 2); 0", "proved"],
  ["known input, duplicate", "pick(x: int)<decides> := (x = 1) | (x = 1); 0", "violated"],
  [
    "two tests of a known input",
    "pick(x: int)<decides> := (x = 1) | (x = 2); g(u: int)<decides> := (pick[u]; pick[u]; u); 0",
    "proved, proved",
  ],
  [
    "two relations on a known input",
    "pick(x: int)<decides> := (x = 1) | (x = 2); keep(x: int)<decides> := (x = 2) | (x = 3);" +
      " g(u: int)<decides> := (pick[u]; keep[u]; u); 0",
    "proved, proved, proved",
  ],
  [
    "call on a fresh variable",
    "pick(x: int)<decides> := (x = 1) | (x = 2); g(u: int)<iterates> := exists x { pick[x]; pick[x]; x }; 0",
    "proved, inconclusive",
  ],
  [
    "read of an unbound variable",
    "g(u: int)<succeeds> := exists x { ((x = 1) | 99); x + 1 }; 0",
    "stuck",
  ],
];

let mismatches = 0;
function compare(name: string, expected: string, actual: string): void {
  if (expected !== actual) {
    mismatches += 1;
    console.log(`${name}\n  expected ${expected}\n  actual   ${actual}`);
  }
}
for (const [name, source, expected] of runs) {
  const result = new Machine(parse(source)).run();
  compare(
    name,
    expected,
    `${result.status} [${result.answers.map((answer) => answer.text).join(" | ")}]`,
  );
}
for (const [name, source, expected] of verdicts) {
  const report = verify(parse(source));
  compare(name, expected, report.functions.map((entry) => entry.verdict).join(", "));
}
console.log(`${runs.length + verdicts.length} rows, ${mismatches} mismatches`);
```
