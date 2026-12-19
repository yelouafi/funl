# What should the verifier promise about a relation?

[Run this in the Funl debugger][twice]. How many answers should the
two calls give together?

```text
pick(x: any) := (x = 1) | (x = 2);
exists x { pick[x]; pick[x]; x }
```

**1, then 2.** The first call chooses a value for `x`. The second tests
the value it received. [Give the second call its own variable][independent]
and there are four answers. [Replace the 2 with another 1][duplicate]
and even the original program gives four answers, all 1.

The [Coq checker](ModeChecker.v) now certifies **one definition as
both a generator and a test**. The owner accepted the [decisions after
Reviews 22–27](../../docs/departures.md#relational-experiment).
The examples above run on the Machine. The Coq language has its own
semantics. [SetTyped](ANSWER-SETS.md) remains the reference for the
separate ground model. [Tuple patterns](TUPLE-PATTERNS.md) are the
next layer on top of the numeric relations. For bodies with arbitrary
placements of recursive calls and a selectable decreasing argument,
see [first-order recursion](FIRST-ORDER.md).

## Try the checker

Build just the relational model with Coq 8.16.1 or 8.18.0. Run from
this directory.

```sh
proofdir=$(mktemp -d)
cp Mode*.v Review24Checks.v Review25Checks.v Review26Checks.v Review27Checks.v Review28Checks.v Tuple*.v FirstOrder*.v "$proofdir/"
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
  coqc TupleTraversal.v
  coqc TupleLines.v
  coqc TupleInduction.v
  coqc TupleRecursion.v
  coqc TupleWitness.v
  coqc TupleCertificates.v
  coqc TupleRecursiveAgreement.v
  coqc TupleRecursiveChecks.v
  coqc Review26Checks.v
  coqc Review27Checks.v
  coqc TupleLengths.v
  coqc TupleComposition.v
  coqc TupleCompositionSound.v
  coqc TupleRotate.v
  coqc TupleCompositionChecks.v
  coqc TupleStarts.v
  coqc TupleQueryShape.v
  coqc TupleStartQueries.v
  coqc Review28Checks.v
  coqc FirstOrderCore.v
  coqc FirstOrderChecker.v
  coqc FirstOrderFrames.v
  coqc FirstOrderSound.v
  coqc FirstOrderDepth.v
  coqc FirstOrderBindings.v
  coqc FirstOrderExamples.v
  coqc FirstOrderResults.v
  coqc FirstOrderChecks.v
  coqc FirstOrderBridge.v
  coqchk -bytecode-compiler yes -silent Review24Checks TuplePatternChecks Review25Checks TuplePrecision TupleRecursiveChecks Review26Checks Review27Checks TupleCompositionChecks Review28Checks FirstOrderBridge
  coqtop -quiet <<'COQ'
Require Import ModeChecks Review24Checks.
Import ListNotations.
Print pick.
Print generate.
Print test.
Eval vm_compute in infer [pick Transparent] mixed fresh.
Eval vm_compute in infer [pick Declared] mixed fresh.
Eval vm_compute in infer [onlyOut Transparent] mixed fresh.
Eval vm_compute in certify [dup].
Eval vm_compute in countConflicts dup [] test.
Eval vm_compute in program [dup] 0 [Some 1].
Eval vm_compute in program [onlyOut Transparent] 0 [Some 1].
Eval vm_compute in explainQuery [pick Declared] guarded3 fresh.
COQ
)
```

Expect `Bounds 3 (Some 3)`, `Bounds 2 (Some 3)`, `Problem MissingMode`,
then `Problem CountViolation`. The diagnostic identifies input 1 with
a count of 2. Running that definition shows both successes. The last
two evaluations give one success despite an unlisted direction, then
`(Problem UncertainPath, Some BadRead)` for the three-test example below.
See [ModeChecks.v](ModeChecks.v) and [Review24Checks.v](Review24Checks.v)
for the programs. This interface uses Coq terms. There is no Funl parser
or translation theorem here.

## 1. What a mode promises

A **mode** says how each argument enters a call and what each solution
gives back. A fresh variable has no value. A ground input already has
a complete value, even when the verifier doesn't know which one.

| Mode               | Promise for every permitted call                                                        |
| ------------------ | --------------------------------------------------------------------------------------- |
| `pick(out Number)` | With a fresh variable, give exactly two solutions. Each binds the variable to a number. |
| `pick(in Number)`  | With a ground number, give zero or one solution. Preserve the input.                    |

Every named relation lists its modes, even if transparent. For example,
the two promises above are written as follows in Coq.

```coq
Def Transparent [Spec [false] 2 (Some 2); Spec [true] 0 (Some 1)]
    (Or (Eq (Slot 0) (Lit 1)) (Eq (Slot 0) (Lit 2)))
```

`false` means out and `true` means in. The last two fields are the
minimum and optional maximum count. `None` as maximum means unbounded.
Give at least one mode, one arity, no repeated directions and consistent
bounds. The only shape here is Number, represented by naturals. The
`any` in the runnable examples is Funl syntax. A broader contract
language for tuples and mixed shapes remains open.

Every mode must hold for **every** ground input in its direction.
The checker refuses the definition if any listed mode fails, even if
the only caller supplies a value that works. Try `pick[2]` and `pick[3]`.
The first succeeds once, the second fails normally.

To check the input promise, count both arms under the **same assumption**
about the input. Then take the lowest and highest totals across rows.

| Input            | `x = 1` | `x = 2` | Total | Total if both arms test 1 |
| ---------------- | ------: | ------: | ----: | ------------------------: |
| 1                |       1 |       0 |     1 |                         2 |
| 2                |       0 |       1 |     1 |                         0 |
| Any other number |       0 |       0 |     0 |                         0 |

Both bodies pass the output promise. The duplicate fails the input
promise. `certify [dup]` reports a count violation. The
[duplicate_witness example](ModeChecks.v) uses `countConflicts` to
find the offending input 1. Both alternatives succeed. Its four answers in the
opening program come from two choices followed by two successful tests
per choice.

### The guarantee that connects the modes

Consider a generator giving `[1,1]` and a test succeeding once on 1
and never otherwise. Each meets its count promise. They disagree about
how often 1 occurs.

**Mode agreement** is an additional proof obligation. Start from a
checked mode and fix some of its fresh outputs to known inputs. If the
more specific mode is also checked, its answers must be exactly the
original answers matching those inputs, in the same order and with every
duplicate. Compare the complete argument values on each success, hiding
locals. For example, fixing the first argument to 1 must give

```text
(1,2), (2,9), (1,2), (1,1)    →    (1,2), (1,2), (1,1)
```

[ModeErasure.v](ModeErasure.v) proves this as `mode_agreement`,
including calls to other relations. **Certified together** means both
lookups succeed in the same certified definition. One mode table, one
body and the same earlier definitions supply the evidence. There are
no bodyless declarations. Visibility changes what the checker exploits
at a call. Both visibilities have the agreement theorem.

[ModeSpecialise.v](ModeSpecialise.v) proves a stronger property of
the public evaluator. Once a mode certifies, supplying extra inputs
just filters its trace, even when that specialisation has no listed
mode. A program still needs a listed direction for every call. This
lets the proof compare `in,out` and `out,in` on any fully known pair
without a third declaration. It compares multiplicities for one pair,
leaving the order of different pairs across directions open.

For `pick`, two equal generated values would make the test succeed
twice on that value. **The two numbers must therefore be distinct.**
The corollary `no_double` uses agreement and both rows of the contract.

## 2. What can be checked

[ModeCore.v](ModeCore.v) defines finite numeric relations with an acyclic
call graph. Build
goals from success, failure, fresh locals, equations, calls, sequencing
and ordered choice. A solution consists of bindings. In the examples
a discarded literal like `99` succeeds once without binding anything.
Pairs display several bindings and `x + 1` tests a numeric read.

- An equation has a variable on one side and a number literal or an
  already bound variable on the other. Either orientation works. Bind a
  fresh variable once. If both sides are known, unequal numbers give no
  solution. Two fresh variables cannot yet be linked.
- Work left to right. Each solution passes its bindings to the next
  goal. Both alternatives start from the same incoming bindings.
  Enumerate all left solutions before the right ones.
- Each successful return must bind every promised output. A read must
  have its value when reached. Failure owes no output. Reject an invalid
  read even if later work would fail.

### Do declarations change a run?

No. `program` runs just the bodies. With only the generating mode
listed, testing `pick[1]` still succeeds once. The checker reports
`MissingMode`. The private proof instrument `monitored` records the
missing mode and checks for unbound outputs at each successful return.
On accepted programs `erase_accepted` proves that erasing these checks
keeps exactly the same ordered trace, including duplicates. In fact,
`same_bodies` makes public execution independent of annotations even for
refused programs. Other operations such as reading an unbound slot can
still fault in that evaluator.

### Which mode does a call use?

**An equation needs one known side when it is reached.** This applies
inside a definition too. Both of these give 2 on the Machine when
called with a fresh argument.

```text
p(x: any) := exists y { x = y; y = 2 }
p(x: any) := exists y { y = 2; x = y }
```

Only the second checks for `out`. The first would need to link two
fresh variables. Move `y = 2` before the link.

**Follow each path separately.** At a call, ground arguments select
`in` and fresh arguments select `out`. The programmer declares supported
directions once on the definition. No call-site annotation is needed.

```text
exists x { ((x = 1) | 99); pick[x]; x }
```

The left path tests 1. The right path generates 1, then 2. The
transparent count is exactly 3. The declared count is 2 to 3. If
only the generating direction is listed, the left path encounters a
missing mode and the query is unsupported in either visibility.

### A failed branch and a missing binding

[This program][isolation] must check at exactly one number, 2. The
failed left branch gives up its binding of `x`.

```text
exists x { ((x = 1; x = 2) | (x = 2)); x }
```

[This one][missing] gives 2 and then gets stuck on the Machine.

```text
exists x { ((x = 1) | 99); x + 1 }
```

The checker reports `BadRead`. The right alternative reaches `x + 1`
with `x` still unbound. Replacing the final read with `x` still violates a
ground output promise. The Machine returns 1 and an unbound variable.
The body `(x = 1) | 99` itself must fail certification for `out Number`
even without a caller that reads `x`.

### Two outputs must be distinct variables

```text
edge(x: any, y: any) := (x = 1; y = 2) | (x = 2; y = 1);
exists x,y { edge[x,y]; (x,y) }
```

| Mode       | Count for any permitted inputs | Example on the Machine                             |
| ---------- | ------------------------------ | -------------------------------------------------- |
| `out, out` | Exactly 2                      | [Two fresh variables][edge] give (1,2), then (2,1) |
| `in, out`  | 0 to 1                         | `edge[1,y]` binds `y` to 2                         |
| `out, in`  | 0 to 1                         | `edge[x,1]` binds `x` to 2                         |
| `in, in`   | 0 to 1                         | `edge[1,2]` succeeds once and `edge[1,1]` fails    |

[Passing the same fresh variable twice][alias] gives **zero** answers.
`edge[x,x]` asks for a row whose two values coincide. Applying the
two-output count here would be unsound. Require pairwise distinct fresh
variables for output positions. Distinct variables may still receive
the same value. Known inputs can repeat.

Report the shared fresh call as **unsupported**. The programmer can
[generate with two variables and test equality][diagonal]. Require an
exact zero for that program with transparent `edge`. In a
[Machine check](sweeps/RELATIONAL.md) over 81 two-row relations, this
explicit test agreed with sharing in every run. The shared call gave
zero answers for 36 relations, one for 36 and two for nine.

## 3. What crosses a call

**A declared relation exposes only its checked contract** even if its
source is nearby. The checker considers every numeric completion of
the outputs consistent with the known inputs. It takes the smallest
and largest continuation counts over those possibilities and multiplies
by the declared bounds. A zero upper bound skips the continuation.
The theorem `hidden_clients` proves that substituting another certified
body under the same declaration leaves the caller's result unchanged.

**A transparent relation exposes its ordered computation.** The
checker first validates its explicit modes universally, then runs the
same abstract operations at the caller's particular inputs. This
retains equation order, duplicates, local scopes and any hidden calls
inside. It has the precision and potential cost of expanding the body.
There is no compressed summary or memoisation yet. A failed proof
never changes visibility.

Each row below replaces the last line of the opening program. The
checker gives exact counts for all four transparent examples. The
last column shows its bounds for declared calls.

| Caller                                           | Ordered answers            | Transparent | Declared |
| ------------------------------------------------ | -------------------------- | ----------: | -------: |
| `exists x, y { pick[x]; y = x; x = y; (x,y) }`   | (1,1), (2,2)               |           2 |        2 |
| `exists x, y { pick[x]; pick[y]; (x,y) }`        | (1,1), (1,2), (2,1), (2,2) |           4 |        4 |
| `exists x, y { pick[x]; pick[y]; x = y; (x,y) }` | (1,1), (2,2)               |           2 |   0 to 4 |
| `exists x { pick[x]; pick[x]; x }`               | 1, 2                       |           2 |   0 to 2 |

In the first row a local equality survives both reads. The last two
bounds allow a checker that treats a test as optional per solution.
For a jointly certified `pick`, distinctness implies exactly two in
both rows. Automating that deduction can wait.

### One relation calling another

[Try the intersection][overlap]. Here is the same query inside a
[third relation][meet].

```text
pick(x: any) := (x = 1) | (x = 2);
keep(x: any) := (x = 2) | (x = 3);
meet(x: any) := (pick[x]; keep[x]);
exists x { meet[x]; x }
```

Think of the transparent computation for `pick` as the ordered list
`[x=1, x=2]`. For `keep` it is `[x=2, x=3]`. Supply the same argument
to both. Try each second constraint for each first one, discarding
contradictions. Only `x=2` survives. This example needs the facts of
both definitions. The checker passes each successful binding into
the next call, with a private frame for each invocation.

| Numbers offered by `keep` | Ordered answers with transparent callees | Guaranteed count with declared callees |
| ------------------------- | ---------------------------------------- | -------------------------------------- |
| 1 and 2                   | 1, 2                                     | 0 to 2                                 |
| 2 and 3                   | 2                                        | 0 to 2                                 |
| 3 and 4                   | None                                     | 0 to 2                                 |

All three versions of `keep` satisfy the same contracts, including
agreement. The checker gives exact counts for transparent generation. With declared callees the best uniform interval is **0 to 2**.
For `meet(in)` it proves an upper bound of one in either setting.
If `meet` itself declares 0 to 2 for generation, a caller must respect
that boundary even in the middle case.

## 4. Where the first checker stops

Check the earlier definitions first. The first refused definition
blocks every query, including queries that never call it. The priority
below applies **within one definition or query**. Only reached operations
matter. Even a comparison after `fail` is skipped.

1. **Reject** a required read without a value, a known shape mismatch,
   a successful return missing a promised output, or a count interval
   disjoint from the promise on an input case.
2. **Unsupported** covers an excluded construct, malformed declaration,
   missing mode, fresh link or repeated fresh output.
3. **Unproved** covers both overlapping bounds that do not imply a
   promise (`Inconclusive`) and uncertainty about reaching a problem
   (`UncertainPath`). Declared callees give 0 to 2 for `meet`. Exactly
   1 remains unproved. Exactly 3 is refuted.

Ordinary failure gives zero solutions. At a hidden call the checker
proceeds once for each possible completion of the outputs. A specific
problem propagates only if the call must succeed at least once and
every completion reports that same problem. If a call may return
nothing, or its possible answers disagree about the problem, the
report is unproved. An upper bound of zero skips the continuation.

Use `explainQuery` or `explainLibrary` to see a possible cause alongside
`UncertainPath`. The diagnostic fold uses the same interfaces and retains
a high-priority problem from a possible completion. It cannot open a
declared body and the official verdict is unchanged. For example, if
`q` lists only a test, `pick[1]; q[y]` with fresh `y` gives
`(Problem UncertainPath, Some MissingMode)` when `pick` is hidden.
If the first call must succeed, the same missing mode is unsupported.
The hint describes the abstract path. It can name an operation that
no concrete body will ever reach, as the three-test example shows.

| Query with declared `pick`, both variables fresh        | Report   | Reason                                                        |
| ------------------------------------------------------- | -------- | ------------------------------------------------------------- |
| `pick[x]; read y`                                       | Reject   | Both answers reach the unbound read.                          |
| `pick[x]; x = 3; read y`                                | Unproved | The declaration alone allows 3. This body never generates it. |
| `pick[1]; pick[2]; pick[3]; read y`                     | Unproved | The checker treats the three tests independently.             |
| `pick[x]; pick[x]` promised to give exactly two answers | Unproved | The caller gets bounds of 0 to 2.                             |

The third case has a stronger explanation. Every successful test
requires an occurrence in the generated list. Three different numbers
cannot all occur in two positions. [Review24Checks.v](Review24Checks.v)
proves `impossible_read` for every certified implementation with these
two modes. It also proves `unproved_for_every_body` for the hidden call.
The checker can prove safety without seeing this correlation in many
programs, but it loses precision here. In the fourth case mode agreement
and distinctness imply exactly two results. The checker still uses the
separate intervals.

[ModeEvidence.v](ModeEvidence.v) gives the diagnostic guarantees.
For a certified library, `rejected_query` proves that a rejected query
contains the reported fault in its public execution. For a rejected
definition with certified dependencies, `public_rejected_definition`
gives a listed mode and concrete input. The public body exhibits the
fault, returns an incomplete row, or gives a fault-free trace outside
the declared count. Incomplete returns violate the declaration even
though running the body can succeed. With a fully transparent
certified library, `query_exact` proves
that successful query bounds equal the actual count. Unproved makes no
claim about whether an implementation actually faults.

The input here is a Coq term. Malformed slot indices can still give
misleading causes such as `Aliased`. Unknown relations and wrong arities
share the missing-mode diagnostic. A front end would need scope and
arity checks.

Here `x` starts fresh unless stated otherwise.

| Example                                   | Machine                            | Required report                                                                         |
| ----------------------------------------- | ---------------------------------- | --------------------------------------------------------------------------------------- |
| `x + 1 = 3`                               | Stuck                              | Reject the unbound read of `x`. With `x` bound, the computed argument is unsupported.   |
| `y = x; pick[x]; pick[y]` with both fresh | (1,1), (2,2) when both are read    | Unsupported link between two fresh variables.                                           |
| `y := x + 1; x = 2; y`                    | 3                                  | Reject the read before its binding. The Machine can wait.                               |
| `pick[()]`                                | No answers                         | Reject a tuple where a number is required.                                              |
| `(() + 1; fail)`                          | No answers                         | Reject the invalid numeric read.                                                        |
| `p(x) := (x < 3; x)`                      | Fresh call stuck, input 1 succeeds | Unsupported comparison, even on known inputs.                                           |
| `pick[x]; y = x + 1; pick[y]; (x,y)`      | (1,2)                              | Unsupported arithmetic feeding another goal. Forgetting the sum would give only 0 to 2. |

The Coq syntax models the demanded numeric read with `Read`. The
`Invalid` forms mark a tuple in a numeric position, a computed argument
or a comparison at the language boundary. They exercise the report
rules. The checker does not parse these examples or evaluate sums.

Leave collectors out entirely. The [review's runs](REVIEW-22.md#appendix-runs)
show why scope matters. `exists x { one{ pick[x] }; x }` gets stuck
because the search cannot bind an outer variable. Moving `exists` inside
`one` gives 1. With `all` the corresponding outcomes are stuck and
`(1,2)`. The ground model's policy on faults beyond the first answer
remains a separate open question.

### What we reuse

The [current verifier](../../docs/verify.md#what-verify-does) already
splits an unknown input into cases called worlds. With `x: int` and
`<decides>` it proves the known-input `pick` and reports the duplicate
at 1. The [review's caller on a fresh variable](REVIEW-22.md#1-two-pieces-of-earlier-work-are-not-cited)
is inconclusive. Checking that caller is the new test.

The [survey's Design A](../../docs/verify-survey.md#design-a-a-moded-determinism-judgement-mercury-style-static)
tracks bindings, counts and possible waits. Funl adopted Design B.
For this independent experiment we accept the cost of static, sequential
rules. Some programs that run after waiting are excluded. We add
per-mode promises for fresh arguments, exact finite counts such as two,
equality cases and a proof obligation connecting modes. The Machine is a
comparison point. No proof depends on the survey's conjectured Lemma W
or on reproducing the [scheduler's decisions](../../docs/verify-forks.md).

### Why a finite check covers all numbers

The checker keeps the [ground model's idea of passing answers to a
consumer](REVIEW-20-RESPONSE.md). Now the consumer receives bindings.
Unlike the ground classes, equality can distinguish 1 from 2 and can
compare two otherwise unknown numbers.

For two inputs and two literal values there are ten equality patterns.
Classifying each input as first literal, second or other gives nine.
When both are other they can still be equal or unequal. Split that case
in two. [ModeCases.v](ModeCases.v) proves coverage by renaming numbers
injectively while keeping the literal values fixed. Each unknown can
reuse a number already reserved or take one new number. This works
because the fragment can only observe numbers through equality.

The checker reserves just the visible literals and values saved by
the caller. It tries each distinct reserved value and one new value.
The number of cases depends on how many values equality distinguishes.
[Review25Checks.v](Review25Checks.v) counts 877 rows for six unknown
inputs and one literal, whether that literal is 2, 6, 10 or 100.
The former enumeration tried 8,910,720 rows at 10. These are counts
of cases. Coq still pays for operations on natural numbers, and many
different constants or slots can still make the search expensive.

## 5. When to stop

[Replay the comparisons](sweeps/RELATIONAL.md#review-25) on the
107,672-program corpus. [Review 25](REVIEW-25.md) distinguishes the
public evaluator from the monitor used in [Review 24](REVIEW-24.md).

| Observation                                  | Programs |
| -------------------------------------------- | -------: |
| Public run finishes without a fault          |   83,065 |
| Accepted with the exact transparent count    |   74,552 |
| Fault-free public run refused by the checker |    8,513 |
| Public run contains a fault                  |   24,607 |

The monitor counted 75,740 clean runs, including 1,188 that failed
universal mode obligations. Another 7,325 now run cleanly with a return
that leaves an output fresh. For example, `d(x) := 99` can return and
let `d[x]; x = 1; x` produce 1. The output promise still fails at the
return from `d`. [Open25.v](sweeps/Open25.v) splits those 7,325 into
6,506 nonempty final traces and 819 empty ones. These figures measure
the generated sample alone. The accepted set has the same size.
Hiding bodies loses another 63 acceptances under loose bounds.
They return with a tighter zero bound on one generator per library.
The [visibility test](sweeps/ModeVisibility.v) keeps the bodies hidden.

[ModeErasure.v](ModeErasure.v) transfers the proofs in
[ModeSound.v](ModeSound.v) and [ModeAgreement.v](ModeAgreement.v) to
public execution. Certified calls preserve inputs, bind promised
outputs, stay within bounds and avoid faults. A query has no output
declaration and can leave unused slots fresh. Use `Read` to require a
value. Evaluation terminates by structural recursion on finite goals
and earlier definitions.

Branch isolation and sequencing are **definitions** of the semantics.
Each arm starts from the same frame. Each answer supplies a private
frame to the continuation. [ModeChecks.v](ModeChecks.v) checks ordered
answers and checker results for eight laws over `skip`, `fail`, `x = 1`,
`x = 2` and both visibilities of `pick[x]`. Starting fresh or at 1, 2
and 3 gives 24 instances per unary law and 864 per ternary law.

```text
A | fail          = A                 fail | A          = A
A ; skip          = A                 skip ; A          = A
fail ; A          = fail
(A | B) | C       = A | (B | C)
(A ; B) ; C       = A ; (B ; C)
(A | B) ; C       = (A ; C) | (B ; C)
```

Two tempting rewrites deliberately stay out. `A ; fail` discards
solutions, but it cannot erase an earlier fault or unsupported link.
And distributing `A ; (B | C)` over the right choice can change order.
For `pick[x]; (skip | skip)` the answers are 1, 1, 2, 2. Running
`pick[x]` once per arm gives 1, 2, 1, 2.

## 6. One recursive append

The [recursive model](RECURSIVE-TUPLES.md) checks one relation with these two clauses. `cons` adds a
head to a tuple.

```text
append([], ys, ys)
append(cons(h,xs), ys, cons(h,zs))  if  append(xs, ys, zs)
```

| Mode           | Contract                                                                        | Further property                                                           |
| -------------- | ------------------------------------------------------------------------------- | -------------------------------------------------------------------------- |
| `in, in, out`  | Exactly one solution binding the result tuple                                   | The result concatenates the inputs.                                        |
| `out, out, in` | Exactly n+1 solutions for an input of length n, each binding both output tuples | Every split once, shortest prefix first. Length `n` gives `n+1` solutions. |

For `[1,2]` expect `([], [1,2])`, `([1], [2])`, `([1,2], [])`.
The [documented Machine program](../../docs/language.md#running-backwards)
is a two-argument function on nested pairs. Review 22 also runs a
three-argument relation on that representation. The Machine's
[check ahead of a fork](../../docs/departures.md#the-check-ahead-of-a-fork)
lets even the call-first version finish where leftmost unfolding can
diverge. Flat tuple addition run backwards gets stuck.

[Tuple patterns](TUPLE-PATTERNS.md) implement the base and head
operations. The two recursive modes descend on the first and third
tuple respectively. [Review 26](REVIEW-26.md) led to
[separate safety and count guarantees](RECURSIVE-TUPLES.md#safety-and-counts).
A recursive declaration can promise fully bound answers without specifying
an upper count. Append still satisfies the exact counts in the table.
[Review 27](REVIEW-27.md) separates a
[private induction hypothesis](RECURSIVE-TUPLES.md#private-induction-hypotheses)
from the public promise and gives the search for counterexamples an
explicit list of requests.
[TupleBridge.v](TupleBridge.v) proves agreement
with the earlier [ground programs](README.md#ordered-splits). The
recursive syntax fixes the order of the two clauses and exposes the
tail call directly. This syntax remains useful for checking counts
automatically.

[Rotate](TUPLE-COMPOSITION.md) uses both modes in one query. Each
split gives the next call its own pair of fully bound tuples. A checked
equation on their combined length lets the caller prove exactly `n+1`
answers of length `n` from the public contracts alone.

## 7. First-order bodies

[First-order recursion](FIRST-ORDER.md) lets each mode choose the
argument that decreases. A single body may contain choices, local
variables, calls to earlier definitions and several self calls.
[The bridge](FirstOrderBridge.v) proves that both append modes and
rotate reproduce the earlier ordered answers for all finite inputs.
The general checker establishes safety and termination. General count
inference, agreement between arbitrary modes, open answers and
scheduling are still open.

[twice]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwpleGlzdHMgeCB7IHBpY2tbeF07IHBpY2tbeF07IHggfQ
[independent]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwpleGlzdHMgeCwgeSB7IHBpY2tbeF07IHBpY2tbeV07ICh4LHkpIH0
[duplicate]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDEpOwpleGlzdHMgeCB7IHBpY2tbeF07IHBpY2tbeF07IHggfQ
[isolation]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZXhpc3RzIHggeyAoKHggPSAxOyB4ID0gMikgfCAoeCA9IDIpKTsgeCB9
[missing]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZXhpc3RzIHggeyAoKHggPSAxKSB8IDk5KTsgeCArIDEgfQ
[overlap]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwprZWVwKHg6IGFueSkgOj0gKHggPSAyKSB8ICh4ID0gMyk7CmV4aXN0cyB4IHsgcGlja1t4XTsga2VlcFt4XTsgeCB9
[edge]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZWRnZSh4OiBhbnksIHk6IGFueSkgOj0gKHggPSAxOyB5ID0gMikgfCAoeCA9IDI7IHkgPSAxKTsKZXhpc3RzIHgseSB7IGVkZ2VbeCx5XTsgKHgseSkgfQ
[alias]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZWRnZSh4OiBhbnksIHk6IGFueSkgOj0gKHggPSAxOyB5ID0gMikgfCAoeCA9IDI7IHkgPSAxKTsKZXhpc3RzIHggeyBlZGdlW3gseF07IHggfQ
[diagonal]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZWRnZSh4OiBhbnksIHk6IGFueSkgOj0gKHggPSAxOyB5ID0gMikgfCAoeCA9IDI7IHkgPSAxKTsKZXhpc3RzIHgsIHkgeyBlZGdlW3gseV07IHggPSB5OyB4IH0
[meet]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwprZWVwKHg6IGFueSkgOj0gKHggPSAyKSB8ICh4ID0gMyk7Cm1lZXQoeDogYW55KSA6PSAocGlja1t4XTsga2VlcFt4XSk7CmV4aXN0cyB4IHsgbWVldFt4XTsgeCB9
