# Verify as a mode of the Machine

This is the specification: the design, the decisions, what "proved"
claims, the code as built, the three-way comparison and the open questions.
What each review round found, and how it was fixed, is the log:
[verify-machine-log.md](verify-machine-log.md). Where this note says "round
3, A" or "R2", the log has the finding.

Status: stages 1 (skolems and worlds) and 2 (calls) built, and reviewed in
six rounds (the log); stage 3 is done: the three-way
comparison is measured ("Three-way comparison"), the UI is built ("As built
(stage 3, UI)") and the guide's Part III teaches the mode. Stage 4 is a
plan. Every verdict the product shows is the mode's (`src/verdicts.ts`):
a function it cannot decide is inconclusive, and the analysis (`infer`) feeds
no verdict any more: see "Decision". This note builds design C of
[domains.md](domains.md) ("verify as a Machine mode"), which that plan kept
as a reference. "As built" below says where the code is and where it left
the design; to continue, read "As built (stage 2)", "The hypotheses of a
declaration", "The audit of skolem steps" and "Open questions".

## The gap

The analysis (`src/infer.ts`), which was all of verify until this mode, is
an abstract interpretation: where two paths meet it joins them, so it cannot
count across alternatives.

```
h := (x: int)<succeeds> => one{ (x > 5; 1) | (x <= 5; 2) }     # always one result; flagged by the analysis
```

Proving it takes a case split on `x > 5`. The authors' verifier splits; ours
joins. The decision (the user's) is to build the splitting verifier on the
real Machine and keep the analysis beside it. Since then the analysis has
been taken out of verify altogether ("Decision"): it stays a view of the
Core in the debugger.

## What the authors do

`reduction/Red.hs` of [augustss/verse-semantics][repo] @ `d0eabab`:

- A definition `f(at)<fx> := bt` also produces
  `verify(u){ u ⇝ at; check<fx>{ body ⇝ bt } }` (`matchFun`, 1594-1643), `u`
  a skolem. A function made inside a verify gets none.
- A primitive on a ground value with skolems forks the **whole verify**, not
  the search it sits in: the results float out to the innermost `Verify`
  (`FloatRigid`, `reduceVerify` 1793-1832). `r > s` gives a copy assuming it,
  a copy assuming its negation (which fails), and one stuck copy per violated
  precondition (`reduceVerifyOpGV`, 1862-1904). An equation on a skolem forks
  the same way (`reduceVarEq`, 1227-1238). A skolem matched against a pair
  becomes a pair of fresh skolems, or fails (`VBinOp-Arr`).
- A copy whose assumptions are unsat is discharged (`VUnsat`); a copy that
  reaches a value passes (`VVal`). A stuck copy rejects the function.
- An assertion `e |><fx> t` that a verify reaches is not run: once t is a
  value, the result is `z = t[sk]` for a fresh skolem, placed at the top of
  the verify, outside every check, so a copy where t rejects `sk` vanishes
  (`Skolemise`, 1771-1789). `<decides>` forks a failing copy as well. A
  callee's body is inlined, and the assertion its range makes of a
  declared range, or of an ascription its value comes from, is skolemised
  there: a call to a function with a declared range does not run its
  body. A recursive call is inlined too, and ends only where its body's
  value is ascribed. See "Skolemise" for the exact rule.
- A skolem applied as a function gives a fresh skolem (`VSkolApply`).

## Decisions

**Soundness statement: what "proved" claims.** For every ground argument on
which the parameter's matches succeed, once per alternative of those
matches, the checked body gives a count the effect allows and does not get
stuck (a check inside it with the wrong count is stuck, as in Essential
Verse); and on no ground argument is a run stuck in the parameter's matches
themselves, nor ended by a count the effect does not allow while they wait
("What is a call");
provided

1. each function-typed part of the argument keeps its type,
2. captures are as the program finally binds them, and the run calls the
   function only once they are so bound: a function called while something
   it captures, directly or through a captured function, is still unknown
   is inconclusive, never proved,
3. every callee in `relies` keeps its declaration,
4. the run is not cut by divergence or the nesting limit.

**A cut run proves nothing.** The claim is read from the worlds of a
verifying run of the whole program, and only from one that ended. When the
run's step budget cuts it (`VerifyReport.cut`), a branch of the program is
still running, and it may yet make another closure of any function, with
other captures and so other worlds; call a function while a capture is
inconclusive, which takes back every world of it (proviso 2); or bind what a
stuck world waits on. No function's closures are then known to be all
made, so every function is inconclusive, with the reason `run-cut`, no finding
of the mode is read either, and `Verdicts.complete` is false. The cost is
known and kept: a correct function in a program whose own run is longer
than the page's budget (`VERDICT_RUN_STEPS`) is inconclusive, marked "budget",
where the mode would have proved it. Telling which functions no running branch can still affect needs to
know what that branch can reach and call; nothing cheap does that soundly. One place says so, `report` in `src/verify.ts`, before it
reads anything (sixth review round, A: `c := (1 | 0)`, a long loop, then
`f := (x: int)<succeeds> => { c > 0; x }` read "proved" from the one
closure the cut run had made).

"Does not get stuck" is part of what is proved, not an extra: the induction
that carries the count through recursive calls carries it too ("Why taking
a recursive call by its own declaration is not circular"). It rests on one
thing the count rests on less, and which is argued, not proved: that the
step taken for a call waits wherever the call's own work could ("The audit
of skolem steps"). The grid oracle holds it to runs: a stuck run of a proved
function fails the tests, be it stuck in the checked body or in the
parameter's matches.

Proviso 3 is relative, not a condition the report has checked: a callee
that is violated or stuck leaves the caller proved relative to its
declaration, and is reported itself. So "proved" must be read with
`FunctionReport.reliedOn`, which gives each callee in `relies` with the
verdict of its own report ("assumed" for a function type, which is proviso
1). Only a callee of which nothing is reported (its verdict is inconclusive, or
its results may hold unknowns) makes the caller inconclusive. A finding is
relative in the same way, and a definite one ("this function fails",
"succeeds": every call does) is only made where every callee relied on is
proved: otherwise a world its range discharged may be a real run, and the
finding says "may" (round 3, A). "Relied on" is read through the callees:
a callee's own "proved" is relative to its callees, so the caller's rests
on them too (`restsOn` in `src/verify.ts`). With `t` stuck and `u` proved
relative to `t`, `f := (x: u)<succeeds> => 1` is proved relative to `t`,
and its row says "relative to t (through u), which may get stuck"
(`f[()]` is stuck in `t`); and a function whose callee's callee breaks its
declaration makes no definite finding (review round 2, 4). The function itself is such a callee where
it calls itself, and it is not proved once it has a finding: so no finding
of a function that relies on its own declaration is definite (round 4, A′).
A finding for which no argument was found says so, "may fail (no example
found)": see "An example for every finding".
Provisos 1, 2 and the "once per alternative" count are decided below; 4 is
partial correctness ("Why taking a recursive call by its own declaration is
not circular"). The verdicts are proved, violated, stuck, or inconclusive, and
the product shows exactly these: see "Decision".

**A skolem is a value, not a variable.** `Value` gains
`{ kind: "skolem", id, offset }`: an unknown constant, plus a literal offset
when it is an integer (the solver's `Term`). It is ground: it binds a logic
variable like any value, it crosses search boundaries without a proxy, and
nothing binds it. What is known about it is not in the value but in the world.

**A world.** A world is one copy of a verification: a path condition and the
whole machine state under it. The path condition is

- `facts`: a zone over int skolems (`src/solver.ts`; stage 2 added
  `difference` to it, the bounds on `left - right`, and changed nothing
  else);
- `kinds`: per skolem, which of int, tuple, function, reference it may still
  be;
- `structure`: a skolem assumed to be an n-tuple is `(r1, …, rn)`, fresh
  skolems;
- `oracles`: whether an opaque `<decides>` call returned.

Assumptions are about constants, so they hold everywhere in the world: they
are not per branch. Every store of a world points at one holder (as stores
share `refs`); `dereference` resolves a skolem through it (its structure, or
the integer the facts fix it to, as row Dec8a needs).

**A verify is a search.** In verify mode (`new Machine(program, { verify:
limits })`, the budgets of a verification; `verifyingMachine` in
`src/verify.ts` builds it, and a normal run is unchanged), evaluating a function term with a
count effect (every one the parser reads: with none written it is `<succeeds>`,
as in Verse) also starts a search of a new kind, `verify`, for the
closure just made, as MFUN sequences `verify{}` before the lambda. Its body
is the authors': the parameter matched against a fresh skolem, the domain
statements, then `check<fx>` over the rest of the body. A declared range
is in that rest: the body ends `q := e; check<succeeds>{ t[q] }`, the
authors' TOfTypeVR, so a world where `t` rejects the result breaks that
inner check, a violation whatever `fx` allows (their verifier rejects
`f(x:any)<closed><decides>:int := x`, measured). Captures are rigid
proxies, refreshed as the program binds them, as for any search. Each
top-level branch of this search is a world. The verify's result never reaches
the program: its task ends with no value.

**An assumption fork splits the world, not the search.** An operation whose
outcome depends on a skolem asks the world (`ask`): entailed, it proceeds;
refuted, it fails; unknown, it returns a new transition, `assume`, and changes
nothing. The request travels up through the enclosing searches to the world's
branch, which is replaced by two copies (store, work and nested searches, as a
fork copies them), one per answer; a copy the solver finds unsat is
discharged. The operation then runs again and gets a definite answer. Forking
inside the search instead would be wrong: `if (x > 0)` would see a succeeding
alternative and always take `then`. Choice, `one`, `all`, `if`, `for`, the
scheduler and the check ahead are untouched; the check ahead reads `assume`
as "no conclusion".

Where an operation asks:

| Operation                                             | Question                                                                                                                                              |
| ----------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------- |
| `a < b` and the other comparisons                     | each operand's kind is int (else blocked, as now), then the comparison                                                                                |
| `sk + k`, `sk - k`                                    | kind int; the result is the skolem with a new offset                                                                                                  |
| other arithmetic on skolems                           | kind int; the result is a fresh int skolem, with the bounds the operands' bounds give                                                                 |
| equation with an integer or a skolem                  | kind, then `=`                                                                                                                                        |
| equation with an n-tuple                              | "is an n-tuple": yes gives it a structure of fresh skolems, then items are matched as usual                                                           |
| equation of a skolem with itself                      | kind: an integer or a reference matches; a function is stuck; a tuple of unknown length is not modelled                                               |
| `int[sk]`, `tuple[sk]`                                | kind                                                                                                                                                  |
| `t[sk]`, t a known tuple                              | kind int (else a choice over the positions, as for any index that is not an integer); then `sk = 0`, `sk = 1`, …; none holds: out of bounds, it fails |
| a call to a `<decides>` function taken by declaration | "it returns": yes gives its result, no fails                                                                                                          |
| a skolem callee at a contract's call                  | none: assumed a function with the type's effect, where the contract is of the verified function's own parameter; otherwise not modelled               |
| anything else on a skolem (`sk[i]`, ref)              | not modelled: the verification is inconclusive                                                                                                        |

A comparison on an unbound variable still waits; binding it to a skolem wakes
it (row `unbound`).

**Obligations.** When no world is running, per world: it failed before the
check (not a call) or its check passed: fine. Its check saw a wrong count, or
a check inside broke: may violate, with the same messages as today. It is
stuck: may get stuck. The path condition is the counterexample. Culprits are
the sources of the failing steps of the check's branches (or of the branches
that succeeded, for "several results").

**Stuck worlds are reported, as a verdict of their own** (decided). The
authors reject on a stuck copy; the analysis is silent (rows T44, Rec2). A
stuck world mirrors real runs, so it is reported as "may get stuck", apart
from "may violate".

**What is a call, and who answers for it** (decided; until then a world
stuck in the parameter's matches was only a note, a departure of ours).
The rule, in one place: **a call whose parameter's match fails is not a
call. Any other run, one where the match never finishes included, is read
like a call and blamed on the function, unless a declared type answers for
itself.** Their `u ⇝ at` is inside the `verify` block, and they reject
each case below. One part of the rule is not read from the verification
(review round 6): a world whose match never finishes and whose check ended
with no result has no verdict from running, see below.

`x: nat` with `nat := ((n: any) => { n >= 0; n })` waits forever on a tuple. The
matches run the type where the call is, so the call is stuck, and who
answers follows the rule for calls:

- a type with no declaration, or with no range, is run inline, like such a
  callee: the world is the function's, "may get stuck", with the culprit in
  the type (row nat-loose; measured: `f(x:any where x >= 0)<closed> := 1`
  is rejected, `x:int where …` accepted);
- a type that declares its effect and range is taken by its declaration,
  like such a callee: it is verified on its own and blamed itself, and the
  function is proved relative to it (row nat-declared, whose type asks for
  an integer first and is proved; `nat(n)<decides>: (r => r) := { n >=
  0; n }` is stuck itself, and `f := (x: nat)<succeeds> => 1` is proved
  relative to it).

Where the function's check has ended meanwhile, the world is still not a
rejected argument, so it is a call; but its check is verify's, and a run
has none. The check is held while the world is stuck in the matches
(`WorldOutcome.checkHeld`), or, as a `check<decides>` or `<fails>` with no
result, it has failed the world at once (`WorldOutcome.failedIn`). Only
one ending is read from such a world (`heldEnding` in `src/verify.ts`;
decided in review round 6):

- the body counted results: each waits on the matches in a run, whatever
  else the run does, and the matches never finish. The run is stuck in the
  type: a stuck finding, with that run as its example;
- the body gave no result: **no verdict from running**.
  The world is inconclusive, reason `held-ending`. Until round 6 these were read as the run "would" end: a call
  with no result ("may fail" under `<succeeds>`, fine under `<decides>`).
  (A check broken inside the body no longer ends the check: it is stuck,
  so the function's check waits on it and the world is stuck in the body.)

Why not read them. The check changes how such a run ends, in three ways
found one review after another, and a reading that follows the check is
wrong each time:

- choice barriers. A pending match that may still make a choice holds the
  body's own choices back in a call; inside the check they run freely.
  `t := ((n: any) => if (n >= 0) then { (1 | 2) } else { 0 })`, `f := (x:
  t)<decides> => (fail | fail)`: the world's body forks, fails twice, and
  the world read as a call with no result, proved, while `f[()]` is stuck
  before the body's choice;
- the try-ahead before a fork (`failureAhead`): a call sees the body's
  later failure and skips a fork of the matches; the check's search is not
  tried ahead (round 4, 1);
- bindings: the check may read what the matches made and not bind it
  (`bindsAcrossCheck` below).

Results that wait are another matter: whatever the body's order, a result
needs the matches done, and they are not.

**A check with the wrong count is stuck** (decided in round 7, as
Essential Verse: its rewriter has no rule for such a check). Until then
funl stopped the branch with an error, and verify read a broken check as a
finding of its own, "may error", with two readings to keep it to runs: a
broken check past a choice of the matches that no call reaches
(`behind-fork`) and one in the matches that a failing body forestalls
(`error-beside-body`). Both came from the error ending its branch at once,
whatever the rest of the branch did. A stuck check ends nothing: the rest
of the branch runs, and a failure there fails the branch (measured: `check<succeeds>{
fail }; fail` fails). So a world with a broken check inside its body or its
matches is a stuck world, read as any stuck world ("may get stuck", with
the check's message as what it waits on, and its call as the example), and
both readings, the finding "may error" and the `Ending`/`Shown` kinds for
it are gone. Only the function's own check still ends a world with an
error, on a count its effect does not allow: that check is verify's
reading, not a run's (`checkInto` in `src/machine.ts`). The authors' verify
rejects such a function too (measured V1 to V6 in `src/machine.verse.test.ts`).

**A world stuck only because of verify's check is no call** (ours, the
conservative reading; review round 2, 1). The rule above reads a stuck
world as a stuck call because a run is stuck there too. One stuck world has
no such run. `t := (n: int) => exists y { y >= 0; y }` gives `x: t` a fresh
unknown `y`, and the body of `f := (x: t)<succeeds> => { x = 0; 1 }` binds
it: `all{f[0]}` is `(1,)`, as on every integer. A call runs the body beside
the matches, in one branch. The verification runs it inside the function's
`check<fx>`, a search, which may read the unknowns around it and not bind
them: the world waits, "Outer variable y can be checked but not bound
inside this search", where no call does. Such a world is recognised
(`WorldOutcome.bindsAcrossCheck`): a branch of the function's own check
has waited, with a "rigid" blocker, on a variable that belongs to the world
itself, which only the parameter's matches can have made, and which the
world never bound. It is read as inconclusive, with the reason
`binds-across-check`.

The wait is what is asked, not how the world ended (review round 5, 1):
the machine keeps, on the branch, the variables some work there waited to
bind (`Branch.rigidWaits`, copied to the branches forked from it), and a
world whose body went on without the binding says nothing of a call,
whether it then got stuck, failed, counted or broke a check. With `t :=
(n: int) => exists y { check<succeeds>{ y >= 0 }; y }`, `f := (x:
t)<decides> => { x = -1; fail }` read proved: the body, unable to bind
`y`, fails, as `<decides>` allows, while every call binds `y` to -1 and
breaks the type's check. This comes before every other reading of a
world, the held check's included ("Where the function's check has ended
meanwhile" above speaks of worlds with no such wait). A variable the
matches do bind (the parameter itself, read by the body before its match
is done) is not such a wait. A capture is not such a variable (the program binds it,
proviso 2), nor is one that a search inside the body may not bind: that
one is rigid in a call too (`{ all{ x = 0 }; 1 }` is stuck in a run, and
reported so).

Why not let the body bind it. The authors' layout is ours, `verify(u){ p =
(u ⇝ at); check<fx>{ … } }`, and their `check` is a primitive applied to an
`all` (`mkCheck` in `Red.hs`); what they say of this program was not
measured. Letting the check's branches bind what the matches made would be
a new rule of our machine with nothing to hold it to, and it is wrong as
soon as the check has two alternatives that bind the unknown differently.
Inconclusive costs a verdict on a rare shape; with the type called in the body
(`y := t[x]; y = 0; 1`) the function is proved. A capture is another
matter: `exists c { f := (x: int)<succeeds> => { c = 0; 1 }; 0 }` reads
"may get stuck" with `f[0]`, and the example's run is stuck too, since it
calls `f` inside `all{ … }`, where `c` is rigid as in the check.

**Calls.**

| Callee                                                          | Inside a verify                                                                                             |
| --------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------- |
| declared range and a count other than `<iterates>`              | taken by declaration ("opaque"), as the authors' Skolemise                                                  |
| inlined, its body reaching an ascription of its value           | from the ascription on, taken by declaration: the authors' Skolemise ("Skolemise")                          |
| contract wrapper around a skolem function                       | taken by declaration: the type's count and range                                                            |
| anything else, not already being run on this work's call chain  | inlined, as the authors'                                                                                    |
| already being run (re-entrant), with a declared count and range | taken by declaration: the declared count (induction), the result a skolem the declared range accepts        |
| re-entrant, with no declared count or no declared range         | not modelled: inconclusive, never proved                                                                    |
| a skolem called with no function type                           | not modelled: inconclusive, even when `type` holds of it (`t: type`), which says only that it is a function |

Each of the three "taken by declaration" rows holds only with the
hypotheses of the declaration established at the call ("The hypotheses of a
declaration" below). Where one is not, the first row falls to the third
(the call is inlined), the second to the last, and the fourth to the fifth.

A call taken by declaration runs the parameter's match and the domain
statements for real (so a call outside the domain is still found), and only
then, and only once no earlier work may still make a choice (its body may
fork, and a fork waits there), per effect, returns (`<succeeds>`), fails
(`<fails>`), or splits the
world on whether it returns (`<decides>`). A returning call's result is the
range applied to a fresh skolem, run in an `assume` search: a world where the
range rejects the skolem is discharged, not failed. Running the range, rather
than assuming "the result is in t", keeps the traps closed with no identity
probe (range-shift). A range with several results, one stuck on a check
inside it, or a heap effect: inconclusive.

Recursion is detected as it happens: work carries the chain of calls it runs
inside, and a call to a function term on the chain is re-entrant.

**No summaries.** A recursive call is taken by its declared count with its
declared range only, as the authors' Skolemise. Without a range nothing
stands for it, and the verdict is inconclusive ("Verify does not unfold
recursion, and this recursive function declares no range to take its call
by"), where the authors' rewriter does not end. Until the analysis was
taken out of verify, `infer.ts` supplied the kinds of such a call's result
(`Inference.summary`); that was funl's addition, and is gone.

**Why taking a recursive call by its own declaration is not circular.** The
claim proved of a function is P: "every run on a ground argument of the
domain that ends gives a count the effect allows, and is not stuck in the
checked body" (a broken check is stuck). A run ends when none of its work
can run any more: with results, or stuck. One that diverges,
or that the nesting limit cuts, does not end, and P says nothing of it
(partial correctness, proviso 4). "Stuck" is stuck anywhere in the call: in
the checked body, or in the parameter's matches, which run the type where
the call is ("What is a call"). Nor is a world a call because its
check has ended with a wrong count while a match is not done: the machine
holds that error back until the matches are
(`WorldOutcome.checkHeld`), since the program may still bind what a match
waits on (a type defined after the function, a type that reads a capture).
Once they are done the world ends with the error, and is a call; where they
never finish (`x: nat` on a tuple, with an untyped `nat`) the world stays
stuck in them, and is a call all the same. Results counted, the run is
stuck behind them, and that is read; no result, and nothing is read: the
world is inconclusive, since the check changes how such a run ends ("What
is a call"). A check stuck inside the matches or the body leaves the world
stuck there, as it leaves a run.

The proof is an induction on the number of machine steps of a run that
ends. Until round 4 it was written for finished runs only, and said nothing
of stuck ones, while the soundness statement claimed "does not get stuck";
a stuck run ends after finitely many steps too, so the same induction
covers it, as follows. Take a run ρ of `f[a]` that ends, and assume P of
every shorter one. Take a call in ρ back into a function on the chain,
`f[b]`, which the verification takes by declaration. Its argument and the
callee's captures hold no unknown (hypothesis "step"), so the work it adds
to ρ's branch is the work of a run of `f[b]` by itself, except that a fork
in it waits behind earlier work of the caller that may still choose, as any
fork does. That work is strictly less than ρ, and one of four things
happens to it:

- It ends as the run of `f[b]` does. That run is shorter than ρ, so P
  holds of it: it is not stuck, it broke nothing, and it has a count the
  effect allows, of results the range accepts (the body ends with the
  range's check, which is not stuck). That is what the step taken for the call gives in some
  world: a result skolem the range accepts, a failure, or for `<decides>`
  one copy of each.
- It waits for good inside the callee's own body. Then the run of `f[b]`
  by itself is stuck in its body, and shorter than ρ: P excludes it. This
  is the case the earlier text did not cover.
- It waits for good in the parameter's matches of `f[b]`, or as a fork
  behind earlier work of the caller. The matches are run for real in the
  world, and the step taken for the call waits wherever a fork waits, so
  the world is stuck with that step waiting. Such a world makes the
  verdict inconclusive (`stuckBy`, which asks this first, whatever else waits),
  not proved.
- It is cut: other work fails its branch. That work fails the world too,
  whether the call's step was taken or still waits; nothing of the call was
  used.

So, up to its recursive calls, ρ takes the steps of one world: the worlds
split on every question the body asks of the argument and of each result,
and one of them has ρ's answers. If the function is proved, that world
passed its check or failed in the parameter's matches, and is not stuck
(a world stuck with its check held is a finding or an inconclusive, never
proved, and so is one its check failed before the matches were done); so ρ
has a count the effect allows, broke no check, and is not stuck. That is P
of ρ.

P is used only of strictly shorter runs, and never to conclude that a run
ends. Hence `f(n: int)<succeeds>: int := f(n)` is proved: no run of
it ends. Mutual recursion needs nothing more: verifying
`even` inlines `odd` (not on the chain) and takes the call back to `even`
by `even`'s declaration.

What the argument takes from elsewhere, so that it is not more than it is:

- "the work of a run of `f[b]` by itself, except that a fork waits": that
  the step taken for a call and the call's own work agree on when they
  wait. "The audit of skolem steps" argues it case by case (R2); it is not
  proved, and the grid oracle is its test (no run of a proved function may
  be stuck).
- proviso 2: a capture bound only by the function's own call is seen
  bound by the world and unbound by that call ("Open questions").
- the induction is of a function that is proved. One with a finding has no
  P to assume of its shorter runs, so what its worlds conclude from its
  own declaration, a discharge above all, is not a fact about runs: its
  findings then say "may" (A′).

**Budgets.** Per verification: machine steps, worlds, and the assumptions on
one path. Per program: the steps of the verifying run, the program's own
included (`VERIFY_RUN_STEPS`). Running out gives inconclusive for that function,
never a verdict, and `Verdicts.complete` is false where a budget left a
function inconclusive.

**Selection.** `src/verify.ts` runs the mode and returns one report per
declared function, and the product shows its verdicts alone ("Decision").
`infer()` is unchanged and feeds none of them. The table records both
verdicts and the authors', for comparison.

**Modular "proved"** (decided). A caller passes relative to its callee's
declared range, as the authors', even when the callee's own verify fails;
the callee is the one reported.

**Functions made inside a verify are not verified there** (decided). Each
closure the program's own run makes of a declared function is verified, and
a function's report joins them. (The authors' rewriter verifies a function
made inside a verify by a callee's code where it is made, `fun_verify` in
the lambda's body; one made from the verified function's own code gets no
verify, as here.) What funl does instead with such a function's
ascriptions is decided too (departure (d), "Skolemise"): a call to it is
run, and an ascription its value comes from is run as written, then its
value is forgotten, so a caller relies on its type only, as the authors'
skolem gives. A declared function the run
makes no closure of (one made only inside another function's body, or on a
path the run does not take) still has a report: its verdict is inconclusive, with
the reason `no-closure` (a cut run has the reason `run-cut` for every
function: "A cut run proves nothing").

**Discharged copies are a trace message in stage 1** (decided). Asking first
means an implied comparison never forks: its step reads "holds under the
assumptions". After a split, a copy is discharged when the solver's
`assume` finds what its `ask` did not, or when a bound drawn again for a
computed integer contradicts the new fact (`withBounds`). Since stage 2 a
whole world is discharged as well, with no split: when a declared range
rejects the unknown result of a call, or is stuck on it for good. The
first two hold whatever is declared. The last two hold as far as the callee keeps
its declaration: the machine records which declaration ruled the world out
(`Branch.dischargedBy`, "g's declared range"), and the debugger says so.

**Two oracles** (decided). Replay: every finished world yields witnesses,
arguments its path condition allows (`witnesses` in `src/world.ts`); the
ordinary Machine run on each must end as the world says
(`src/testing/replay.oracle.ts`). The integers solve the facts (taken from the
zone's bounds against those already chosen, nearest zero first, then at the
ends of the bounds and inside), a computed skolem (`x * 2`) is computed from
its operands so facts about it are checked on values, and what the
assumptions leave open is varied: a value never asked about is an integer,
`()`, a function and a tuple holding a function in turn. The tests replay
every finished world of every program they verify, and list the worlds that
are not replayed with the reason. The grid: a world whose path takes a call
by its declaration has no witness (no argument determines the callee's
result), so the verdict itself is held to runs: a function reported proved
is run over a grid of arguments, every finished run must keep the effect,
and no run may be stuck, in the body or in the parameter's matches
(`src/testing/grid.oracle.ts`). Each argument is run twice (review round
2, 2). The call as the program runs it says how it ends: a stuck call is a
violation as it stands. Where it ends with results, the
checked form counts them against the effect, per alternative of the
matches, and a count the effect does not allow is a violation. Only an
alternative whose matches passed supplies a count: one counted beside
matches that never finish, or that go on to reject the argument, is no
call's. Nothing
else is taken from the checked form: its check may end a run another way,
and a check stuck in it that the call does not have is listed apart
(`Grid.unestablished`; review round 4, 3). For a stuck
call it says where (in the body, in the matches, or in the matches with
the body's results waiting behind the check, `stuckBehindCheck`). A run the
step budget cuts short is passed over, and one whose values outgrow the
host (`boundedRun`). Replay reads a held check the same way: such a world
claims a stuck run where the body counted results, and nothing otherwise.
On the grid a count of the checked run beside matches that are not done
is no call's count (`countsBy`): the matches may go on to reject the
argument, or never finish. The grid is the integers from -4 to 9, eight far from zero (to
±10^12), small tuples of them, and the program's own boundaries: each
integer it writes with the one below and the one above, as tuples of the
parameter's length where it is a tuple pattern. It applies only where every
declaration the function relies on, transitively, is proved too, and to a
function whose own parameter has a function type only on arguments known to
keep the type. (A callee's function type does not restrict its caller's
arguments: the caller is never proved through it, see R1.)

**A choice in the parameter's matches** (decided: as the authors'). With `t := ((n: any) => (n | n))`, `f := (x: t)<succeeds> => 1` gives two
results per call. The authors' `u ⇝ at` is outside the check, so each
alternative of the match is verified on its own, and each passes; the
analysis is silent too. The machine mode does the same (each alternative is
a world), reports proved, and adds a note to the report. Replay lists those
worlds as not replayed for their count (a call's count is the sum over
them), and holds one that is stuck to a run that is stuck; the grid runs
the function in its checked form, which counts per alternative too.

**A verification never changes the program** (decided, fixed in stage 2). A
branch whose only remaining work is verifications that cannot end succeeds
as it would without them; a verification that could not start for the
machine's nesting limit is skipped. A test runs the example catalog with
and without the mode and compares status, answers and branches.

## As built (stage 1)

| File                           | What                                                                                                                                                                                                                                                                |
| ------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `src/world.ts`                 | `World` (facts, each skolem's kinds, items and excluded lengths, the path condition as text), `Question`, `ask`, `assume`, `resolveSkolem`, `witness`                                                                                                               |
| `src/runtime.ts`               | the `skolem` value, the `verify` search kind and operation, the `assume` and `unmodelled` transitions                                                                                                                                                               |
| `src/store.ts`                 | `Store.world`, a holder shared by the stores of one world; `dereference` resolves a skolem through it                                                                                                                                                               |
| `src/ast.ts`                   | `checkedBody`: the body as `matches; check<fx>{ rest }`, with the names the matches do not mention declared inside the check                                                                                                                                        |
| `src/unification.ts`           | `unifySkolem`                                                                                                                                                                                                                                                       |
| `src/evaluator.ts`             | `executeOnSkolems`, `selectBySkolem`, the type checks, `withVerifications` (a declared function made outside a verify starts one), references as `unmodelled`                                                                                                       |
| `src/machine.ts`               | the `verify` search, `actOnRequest` (the world split), `abandon`, `enforceLimits`, `Machine.verifications()`; `new Machine(program, { verify: limits })` turns the mode on (the end of a verify search, `verifiedInto`, is in `src/verify.worlds.ts` since stage 2) |
| `src/verify.ts`                | `verify(program)`: runs the mode and reads worlds as `proved`, `violated`, `stuck` or `inconclusive`, with findings worded as `infer`'s diagnostics, each with a path condition and a witness                                                                       |
| `src/testing/replay.oracle.ts` | the replay oracle (a test oracle: nothing in the product imports it)                                                                                                                                                                                                |
| `src/verify.machine.test.ts`   | the mode's own tests                                                                                                                                                                                                                                                |
| `src/verify.table.test.ts`     | a `machine` column, replay of every row, and the list of rows where the two verifiers differ                                                                                                                                                                        |

How a request reaches its world: the step that cannot answer returns
`assume` (or `unmodelled`) and is recorded as an event of kind `assume`
carrying a `WorldRequest`; each search around it passes the request up on its
own event; the branch of the `verify` search acts on it. The task that asked
is left untouched and runs again.

Where the code left the design:

- Every operation outside the table above is `unmodelled`, including every
  reference operation: the world is abandoned and the verdict is inconclusive.
- In stage 1 all calls were inlined, declared range or not. A call that does
  not re-enter its function is still inlined in stage 2, and a function
  proved through one is proved soundly (row call-result); only recursion
  ran to the budget of assumptions (32 on a path), as inconclusive. The
  machine's own nesting limit, met inside a world, is inconclusive too, not a
  stuck check.
- A fork of the program copies its verifications; a copy that found the same
  is reported once.
- (Stage 1 only, fixed since.) A sum or product of two skolems had no facts;
  a stuck world left the program's own branch stuck.

Table, stage 1: 7 rows differ from the analysis, all as planned (T4, T44,
Rec2 stuck; one-cover, exclusive, unbound, call-result pass). 11 rows are
inconclusive: recursion (Rec1, Rec3, down, down-equal, down-gt, range-down,
range-sum), a function argument (HO1, HO14-arg), references (ref-write,
ref-read). The other 47 agree. No replay mismatch.

## As built (stage 2)

| File                           | What                                                                                                                                                                                                                                |
| ------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `src/runtime.ts`               | `closure.lambda` (the function term, optional: a hand-built closure declares nothing); `Call`, `CallChain`; `Declaration`; the `opaque` and `assume` operations; the `assume` search kind; the `discharge` transition               |
| `src/ast.ts`                   | `bodySpine` (the parameter's match statements and the names the spine declares), `contractCall` (a contract wrapper taken apart: wrapped callee, result name, range match)                                                          |
| `src/declaration.ts`           | calls taken by declaration: the three policies (`contractAroundSkolem`, `declaredRange`, `reentrantDeclaration`), the hypotheses and `discharge`, `callByDeclaration`, `finishByDeclaration`, `VerifyContext`; `inlinedCallVouched` |
| `src/skolemise.ts`             | Skolemise of the ascriptions a verification reaches ("Skolemise"): `skolemiseAt`, which a step evaluating an `ascription` or `ofType` asks first                                                                                    |
| `src/evaluator.ts`             | `apply` asks `declarationAt`; a closure records where in a verification it was made (`closure.inside`)                                                                                                                              |
| `src/machine.ts`               | `Task.calls`, `domainPending`, the `discharge` request, `SearchState.matching/obligation`; a branch left with only verifications succeeds                                                                                           |
| `src/verify.worlds.ts`         | a verification read from the machine's state: `WorldOutcome`, `Waiting`, `Verification`, `verificationsIn`, `worldOutcome`, `waitingWork`, and the ends of the verify and assume searches (`verifiedInto`, `assumedInto`)           |
| `src/world.ts`                 | `computed` as a map to each computation, `impliedBounds`, `withBounds`, `results`, `relies`, the `returns` question, `resultSkolem`, `isArgumentPart`, `witnesses`                                                                  |
| `src/solver.ts`                | `difference`: the bounds the zone gives on `left - right`                                                                                                                                                                           |
| `src/verify.ts`                | `stuckBy`; `FunctionReport.relies`; `relative`, which holds each world to the reports of what it relied on                                                                                                                          |
| `src/testing/replay.oracle.ts` | several witnesses per world, `skipped` with reasons                                                                                                                                                                                 |
| `src/testing/grid.oracle.ts`   | the grid oracle: `grid`, `runsOver`, `declaredNames`, `boundaryArguments`; it runs the product's `checkedCallOf` and `boundedRun` (`src/verify.examples.ts`)                                                                        |
| `src/verify.machine.test.ts`   | the mode's tests, one group per finding and per kind of call                                                                                                                                                                        |
| `src/verify.table.test.ts`     | the `machine` column, replay with the unreplayed worlds listed per row, the grid over every top-level declared function of every row, and the counted coverage                                                                      |

How a call is taken by declaration. `apply` on a closure inside a
verification asks `declarationAt`. If it answers, the step becomes: the
parameter's unification, the body's first `domain` statements as ordinary
work that carries the call's `Call` object, and an `opaque` operation. The
`opaque` work waits while any work to its left carries its `Call`
(`domainPending`): the domain is checked before the declaration is used, so
`g(n: nat)<succeeds>: ((r: any) => fail) := n` called on a negative argument is
still a failed call, not a discharged world. It also waits, as a choice
does, while earlier waiting work may still make a choice (R2 in the log). Then:
`<fails>` fails; otherwise a result skolem is made (`resultSkolem`, which also records
the callee in `World.relies`), `<decides>` asks the `returns` question of
it, and a declared range starts an `assume` search on a variable bound to
the skolem, in the callee's scope with the parameter's names bound. (The
callee's captures are known by then, so in practice a range no longer waits
on an unknown; the waiting branch of `assumedInto` is kept as a guard.) The
`assume` search runs the range as a search like `all`; when it ends,
`assumedInto` gives its one result to the call's destination, discharges
the world if it has none or is stuck for good (a waiting step with reason
`unsupported`, as `>=` on a result that is not an integer: the callee never
returned such a result), waits if it is stuck but not for good, and gives
up (unmodelled) on several results.

The call chain. `Task.calls` is a linked list of `Call`s. A verification's
root work starts with its own function on the chain; an inlined call's body
work, and the domain work of a call taken by declaration, push theirs
(`evaluate.call`), and all work a task becomes inherits its chain, as do
the root tasks of a search it starts. A call to a lambda term on the chain
of the calling task is re-entrant. The chain exists only inside a
verification: an ordinary run never sets `evaluate.call`.

Decisions made while building, to review:

- **An `<iterates>` function is not taken by declaration.** Nothing bounds
  the number of results of `g(a: int)<iterates>: t := …`, and a call
  taken by declaration stands for one unknown result, or none: the call is
  inlined, and a recursive one, or a function type's, is inconclusive. (Before
  the default count, this was "a range without a count effect"; with the
  default, `g(a: int): t := …` is `<succeeds>` and taken by its
  declaration.) Authors: untested.
- **A declaration is used only where a verification stands behind it**
  (from the stage 2 review; each was a wrong "proved"). A declaration is
  verified for the closures the program's own run makes, on a known
  argument, and says how many results a call has, not what else it does.
  So:
  - a closure made inside the verification (`closure.inside`) is never
    taken by its term's declaration: it is inlined, which is exact, or, if
    it re-enters a function, inconclusive. A factory `mk[6]` called in a body
    makes a closure no verification saw, and an inner function's
    declaration may simply be false;
  - a call whose argument, or whose function's captures, hold an unknown
    when the call is reached (`reachesUnknown`: through tuples and through
    what functions capture) is inlined: the body may bind the unknown,
    directly or by calling a function passed in. Where it cannot be inlined
    (recursion, an unknown function) the call is marked `late` and waits;
    if the unknown then comes, the world is given up, since the body would
    have run before whatever bound it;
  - a function whose results may hold unknowns (`exists y { y }`) keeps its
    count, and its report says `knownResults: false`. A caller that took a
    call to it by declaration took the result for a known value, so its
    "proved" becomes inconclusive (`relative` in `src/verify.ts`). The same
    when the relied-on function's own verdict is inconclusive: nothing is
    reported of it, so nothing stands behind the caller's proof. A callee
    that is violated or stuck is reported itself, and the caller stays
    proved relative to it, as decided.
    An unknown function behind a function type is assumed to bind nothing of
    the caller's: part of "keeps the type". Its result is taken for a known
    value only where the type's range leaves it an integer; a world whose
    result may be a tuple or a function, which a real argument can return
    holding an unknown (`(q: any) => exists y { (1, y) }`), makes the verdict inconclusive
    (`trustsOpenResult` in `src/world.ts`; second review round).
- **A stuck world is one of three things** (`stuckBy` in `src/verify.ts`),
  asked in this order. Stuck with a call taken by declaration, its range,
  or a late call among the waiting work, wherever that is, a parameter's
  type that declares effect and range included (inconclusive: the step taken
  for the call is not the body's, which starts whatever the parameter's
  matches do and may fail the run, wait to fork, or not wait at all, so
  the run may be stuck, fail or go on). Otherwise stuck in the parameter's
  matches: a stuck finding, the type being run where the call is, or,
  where the check is held, stuck behind the body's results, or inconclusive
  ("What is a call"; in stage 1 always a note). Otherwise stuck as a run would be (the
  finding). Until the second review round a world with a declared step
  waiting was a finding where something else waited for good; a body that
  fails at once made that a false "may get stuck", and a replay mismatch.
  The declared step is asked first for the same reason: `other := (n => {
  n >= 0; n }); nat(n: other)<decides>: int := n; f := (x:
  nat)<succeeds> => 1` leaves a world waiting in `other` behind the step
  for `nat[x]`, while the run of `f[()]` is stuck in `other` (and nat's
  range would reject the tuple, which leaves its check stuck).
- **Re-entrancy is by function term, not by closure.** A call to another
  closure of a term on the chain, made by the program's run, is taken by the
  term's declaration, which that closure's own verification checks (a
  report joins a term's closures); it is recorded in `relies`. One made
  inside the verification is inconclusive, as above. Re-entrant is not always
  recursive in the usual sense (`map` inside a function passed to `map`):
  such a call is taken by declaration or is inconclusive, never unfolded.
- **A contract wrapper no value was matched against is not reported.** A
  function type used only for a parameter makes its wrapper inside
  verifications, where nothing is verified; reporting "no closure" for it
  made every such program inconclusive (HO1).
- **Functions made inside a verification** are still not verified by the
  mode; calls to them are run, so the caller's verdict does not depend on
  what they declare. Such a function has a report all the same, since a
  report is per function term: where the program's own run makes no
  closure of it either, its verdict is inconclusive ("The run created no closure of
  this function"), and the row says it is "not verified on its own".
- **Bounds on arithmetic.** A computed skolem gets the bounds its operands'
  bounds imply, as facts, when it is made and again each time a comparison
  is assumed (`withBounds`: the world keeps each defining equation in
  `computed`, so `z := x + y` made before `x >= 0` and `y >= 0` is at least
  0 after them; R4). One pass over the computed skolems, operands first, not
  a fixpoint. A bound that contradicts the facts discharges the copy: no
  argument satisfies them. `r = a + b` gives `a + min(b) <= r <= a + max(b)`
  and the same with the operands swapped; `r = a - b` gives the zone's
  bounds on `a - b` (and is that integer when they meet, as under `a = b`)
  and `a - max(b) <= r <= a - min(b)`; `r = a * b` gives the corner
  products when all four bounds exist, the sign rules otherwise, and
  `r >= a` (`r <= a`) when `b >= 1` and `a >= 0` (`a <= 0`). These are
  consequences of the world's facts, so they exclude no argument. This
  closes rows mult and range-sum.

Scoped out of stage 2, with the reason:

- Recursion through a function with no declared count, or no declared
  range: inconclusive.
- References (stage 4).

## As built (stage 3, UI)

Decided: the verdict shown is the machine mode's, and only that; where it
says inconclusive, the row says why. (Until the analysis was taken out of
verify, the row showed what the analysis found instead: "via analysis", or
"no finding". See "Decision".) `infer` keeps inferred signatures and the
shape and count view of the Core.

| File                                         | What                                                                                                                                                                                                                                                         |
| -------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `src/verdicts.ts`                            | `verdicts(program)`: per declared function the verdict, findings in the diagnostics' shape with path condition and witness, relied-on callees, "relative to g, which may fail", the inconclusive reasons; plain data                                         |
| `src/verify.ts`                              | `verifyingMachine` (the machine `verify` runs, also the one the debugger steps), `declaredFunctions`; the reasons for no verdict as data (`InconclusiveReason`, worded by `inconclusiveText`; `isBudget`), and a finding's `Problem` (worded by `claimText`) |
| `src/machine.ts`                             | `VerifyLimits.only`: verify one function term, for stepping it; `BranchSnapshot.dropped`                                                                                                                                                                     |
| `src/world.ts`, `src/store.ts`               | a printed skolem value is marked `⟨x⟩` (`markedSkolemText`), so the debugger can draw it; names, path conditions and findings stay plain (`unmarked`)                                                                                                        |
| `src/ui/worker/*`, `src/ui/useMachine.ts`    | every state carries the program's verdicts; `reset` takes `verifying`, a declared function's index, and history replays the same verifying machine                                                                                                           |
| `src/ui/VerdictList.tsx`, `src/ui/worlds.ts` | the rows under the program; how a world is worded (Returns, Fails, Violates, Stuck, Discharged, Abandoned), a discharge relative to a declaration ("ruled out by g's declared range"), an open world, "no assumptions"                                       |
| `src/verify.examples.ts`                     | runs of a function on concrete arguments, as written and in its checked form: the grid's arguments, and the search for an example of a finding (round 4, C)                                                                                                  |
| `src/ui/SearchTree.tsx`, `panels.tsx`        | a verify search's branches as worlds: edges are assumptions, a split is not a fork, the inspector shows what the world assumes                                                                                                                               |
| `src/learn/runProgram.ts`                    | the guide's examples list the same diagnostics                                                                                                                                                                                                               |

Since the sixth review round the machine's state types are in
`src/machine.state.ts` (`Branch`, `SearchState`, `Task`, `StepEvent`,
`VerifyLimits`, and `AbandonCause`, why a world was abandoned), which
`src/machine.ts` owns and `src/verify.worlds.ts` reads: neither of those
two imports the other's code both ways. `verdicts` reads kinds, not text:
`InconclusiveReason` and `Problem` from `src/verify.ts`.

Choices made here, to review: the UI's budgets are smaller than `verify`'s
defaults (`VERDICT_LIMITS`, `VERDICT_RUN_STEPS`), and a row whose verdict a
budget made inconclusive says "budget".

## The audit of skolem steps

Finding S2 of the stage 1 review: a step on a skolem must be the same kind
of transition as the step on the value it stands for, not only reach the
same outcome, because the scheduler treats kinds differently (a choice
waits behind earlier work that may choose; blocked work is a stuck run, not
a failed one). Each skolem case, against the concrete case:

| Step                                        | Concrete                                                                        | On a skolem                                                                                            |
| ------------------------------------------- | ------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------ |
| arithmetic, comparison (`executeOnSkolems`) | blocked on an operand that is not an integer; else progress or failure          | the same, after a split on "is an integer"                                                             |
| `int[v]`, `tuple[v]` (`checkType`)          | progress or failure                                                             | the same, after a split                                                                                |
| `t[i]`, i an integer                        | progress or failure (out of bounds)                                             | the same, after splits on `i = k`                                                                      |
| `t[i]`, i not an integer                    | a choice over positions, each of which fails                                    | the same choice (was: failure at once; fixed, S2)                                                      |
| `v = v`                                     | integer, reference: progress; function: blocked; tuple: by items                | split on kind; a tuple of unknown length is unmodelled (was: progress; fixed, S1)                      |
| `v = w`, different skolems                  | integers compared; integer against another kind fails                           | the same; two non-integers are unmodelled                                                              |
| `v = (a, b)`                                | by items, or failure                                                            | split on "is a tuple of 2": items, or failure                                                          |
| `v = k`, `v = function`, `v = ref`          | failure unless the kinds agree; functions are blocked                           | the same after a split; a skolem reference is unmodelled                                               |
| `v[x]`, v a skolem                          | a call, an index, or blocked (integer, reference)                               | unmodelled, but through a contract wrapper                                                             |
| a variable bound to a skolem, occurs check  | as any ground value                                                             | the same                                                                                               |
| barriers (`mayChoose`, `mayUseReferences`)  | a waiting call is choice-free (as Verse's `choiceFree`), and may use references | the same for a skolem callee (`mayUseReferences` was false; no effect while references are unmodelled) |
| the check ahead of a fork (`failureAhead`)  | failure found ahead fails the branch                                            | a question for the world is no conclusion; run on a scratch world                                      |

A call taken by declaration is deliberately not the concrete step: the body
is not run. What it keeps: the parameter's unification and domain
statements are the concrete ones, in the concrete order relative to the
rest. What it cannot keep is the kind of each step of the body, which the
declaration does not say: the body may fork (and then waits behind earlier
work that may choose), fail at once, or return at once. The step taken for
it is the most patient of these: it waits for the parameter's matches and
as a choice waits. So a world can only wait where the run goes on, never go
on where the run waits; and a world left stuck with such a step waiting
says nothing, since the run may have gone on to fail or finish (`stuckBy`).
The step is not itself a barrier to later choices (`mayChoose` is false for
it): whatever holds it back as a choice is earlier work, which holds them
back too, and in the same order once it resolves; and where it waits for
good on its parameter's matches, later work can only fail the world, which
fails the run too, or leave it stuck, which says nothing. The rest is the
hypotheses below: the body does nothing to the caller but return a known
value.

## The hypotheses of a declaration

Taking a call by a declaration is a proof step. Its hypotheses are listed
once (`hypotheses` in `src/declaration.ts`) and each is established where
the call is made, in `discharge`, or the call is not taken: it is inlined
where that is exact (not re-entrant), and inconclusive otherwise.

| Hypothesis   | Says                                                                      | Established by                                                                                                                                                                                                                                                                                                                                                                                                     |
| ------------ | ------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| count        | a finished call has the count the effect allows                           | a verification of the callee: the closure is one the program's run made (`closure.inside` unset), and the report holds the world to that verification's verdict (`World.relies`, `relative`). For a function type: the wrapper was made by the verified function's own parameter matches (`closure.inside === "matches"`) around a part of its argument (`isArgumentPart`), which is what the verification assumes |
| step         | the call does to the caller's branch only what the step taken for it does | the argument and the callee's captures hold no unknown (`reachesUnknown`), so the body binds nothing of the caller's; the `opaque` step waits as a choice does (R2)                                                                                                                                                                                                                                                |
| domain       | the argument is in the callee's domain, function types included           | the parameter's matches are run for real (integers, tuples). A function type's match only wraps, so the hypothesis is open whenever the matches may make a contract (`mayWrapArgument`: a contract's function term in the matches, in a function they can reach, or in the argument)                                                                                                                               |
| known-result | a result holds no unknown                                                 | recorded at the call (`World.results`), settled in the report: a callee with `knownResults: false` makes the world say nothing (`relative`), and a function type that allows more than an integer makes the verdict inconclusive (`trustsOpenResult`)                                                                                                                                                              |

Which declaration a call could be taken by is one of three policies, tried
in this order: `contractAroundSkolem` (the type's count and range, vouched
by the verification's assumption), then, for a function on the call chain,
`reentrantDeclaration` (the declared count by induction and the declared
range; an open hypothesis, or no range, is inconclusive), otherwise
`declaredRange` (an open hypothesis inlines).

Where a closure was made is recorded on it (`closure.inside`): `"matches"`
for work of a verify search outside its obligation (`SearchState.matching`,
false from the search of the function's own `check<fx>` down), with no
declared function's call between it and the verified function on the call
chain (a type may be a function that builds the contract; a declared
function called from a type wraps for itself); `"body"` anywhere else in a
verification.

## Skolemise

Decided by the user: verify follows the authors' Skolemise for every
ascription it reaches (it used to, for declared ranges only). This section
is the rule as `reduction/Red.hs` has it, how funl matches it
(`src/skolemise.ts`), where it does not, and what was measured.

### The rule in the rewriter

`reduceOfType` (1771-1791) reduces an assertion `OfType e1 fx e2`, `e1
|><fx> e2`:

- **Where it fires.** Inside a verify, once `e2` is a value with no free
  variable bound inside the verify (`skolValue`, 1304-1313), it becomes
  `z = e2[sk]` for a fresh skolem sk, floated with sk to the innermost
  `verify` (`FloatFlexi`, put at the top of its block, outside every check,
  by `wrap_ver`, 1817-1820), and the assertion's value is z. Outside a
  verify it is the call `e2[e1]`, its effect ignored (1787-1788). Inside a
  verify with `e2` not yet such a value it waits (1790-1791), and the
  search reduces inside `e1` meanwhile (`find_recursive`, 1087-1088).
  `find_step`, which holds `reduceOfType` (1192), is tried before the
  search goes into the parts (1031-1042), and a part to the left first
  (`find2`, 1200-1203): so whatever is to its left reduces first, but
  nothing inside `e1` does once `e2` is a value. It does not ask whether
  the context to its left may still choose (`leftCF`), as a choice does.
- **What becomes of e1.** It is dropped, with whatever it would still do:
  its statements, a failure, a choice, a stuck part. Statements before the
  assertion are not in `e1` (`MSemi`, `t1; t2` is `matchTop t1 :> Match x
  t2`), so they run.
- **fx.** `<succeeds>` gives the copy with z; `<decides>` that copy and a
  failing one (`NoVerFloats Fail`), `<fails>` only the failing one
  (1781-1784). `<iterates>` is an error (1785), never reached from source.
  Which fx an assertion has is decided where it is made (below): an
  ascription's is `Succeeds ∩ fx` with fx the function's, and
  `intersectEffect Succeeds _ = Succeeds` (`Core/Expr.hs` 818; the
  ascription's own `|>` is read as `<succeeds>`, `Red.hs` 565-567 and the
  hack at 1557), so a range ascription always gives the one copy, even in
  a `<decides>` function; `:t` (Mcolon1) has the function's fx itself, and
  splits there.
- **A choice inside the ascription** is in `e1`, so it is dropped: one
  skolem stands for it. A choice whose branches each ascribe (`(:int = e)
  | 5`, an if's branches) is outside: the branches run, each with its own
  assertion.

Which assertions a verify reaches is decided where the code is matched
against its term (`matchOfType`, 1567-1592, `Mcolon1`/`MColon2`,
1497-1501, the effect intersection `intersectEffect` in `Core/Expr.hs`,
811-818):

| Term                       | in a range                                                     | in a domain (a statement, an operand: `matchTop`, 200-211) |
| -------------------------- | -------------------------------------------------------------- | ---------------------------------------------------------- |
| `e \|> t` outside a verify | TOfTypeXR: `(x ⇝ e) \|><Succeeds ∩ fx> t`, always `<succeeds>` | TOfTypeXD: `x = t[e]`, no assertion                        |
| `e \|> t` inside a verify  | TOfTypeVR: `y = e; check<succeeds>{ t[y] }`, no assertion      | TOfTypeVD: `y = e; check<succeeds>{ t[y] }; y \|><fx> t`   |
| `:t`                       | Mcolon1: `x \|><fx> t`, on the matched input                   | MColon2: `t[x]`                                            |

`e |> t` is what a declared range (`f(p): t := e`), `:t = e` and `x: t :=
e` desugar to; a range is the function's body and what its value comes
from (the end of a block, an if's branches, a choice's alternatives, a
where's left side, a name bound as the body). A function's term is matched
twice (`matchFun`, 1594-1643): its verify's copy inside a verify, the
lambda the program calls outside one (at top level). A lambda's body is
not reduced, except for matches, until it is called (`find_rec_matches`, 1107-1125). So:

- **The function's own verify** checks a range ascription (VR, exact),
  skolemises a statement `z: t := e` after its check (VD), and skolemises
  `:t` in its range (Mcolon1).
- **A caller's verify** that calls the function runs the lambda's body:
  statements run (XD), a range ascription is skolemised (XR), `e` dropped,
  and `:t` too. A recursive call is the same lambda, inlined, so a range
  ends the unfolding.
- **A function made inside a verify** from the verified function's own code
  gets the inside forms (VR, VD) and no verify; one made by a callee's code
  (a factory, a curried definition) gets the outside forms and a verify of
  its own, where it is made.

### In funl

funl keeps one body for a run, the function's verification and its callers'
verifications: the inside forms, as before (a run is the authors' "verified
code"). The parser marks the two assertions (`src/ast.ts`):

- `ascription`, Verse's `e |> t` in a range: its body is VR's `y := e;
  check<succeeds>{ t[y] }`, which a run and the function's own verification
  run; the declared range `f(p): t := e` is one, and so is `:t = e` or `x:
  t := e` wherever a body's value comes from it. A function whose body is
  one, through the names it declares, has its range (`lambda.range`), for
  both spellings alike: the parser no longer lowers `(p) => (:t = e)` to a
  definition.
- `ofType`, Verse's assertion, `position: "range"` for `:t` in a range, and
  `"domain"` for the end of VD.

`skolemiseAt` decides, at the step, by whose code the work runs (the
innermost call on the chain):

| Reached                                                                 | Rewriter                            | funl                                                                              |
| ----------------------------------------------------------------------- | ----------------------------------- | --------------------------------------------------------------------------------- |
| own body, range ascription                                              | VR, checked                         | the same                                                                          |
| own body, statement `z: t := e`                                         | VD, skolemised                      | the same, after the check; run (t[y]) where y holds an unknown (a)                |
| own body, `:t` in the range                                             | skolemised                          | **run**, t on the unknown input: stuck (b)                                        |
| body of an inlined callee the program made, range ascription or `:t`    | XR, skolemised                      | the same: from the assertion on the call is taken by the callee's declaration (c) |
| body of an inlined callee, statement                                    | XD, `t[e]`                          | `y := e; check{ t[y] }; t[y]` run, as in a run                                    |
| function made in the verification from its own code                     | VR, VD                              | the same (range checked; statement skolemised)                                    |
| function made in the verification by a callee's code (factory, curried) | XR, skolemised, verified where made | **run, then forgotten** (d)                                                       |
| a contract's wrapper: made by the program's run / in the verification   | Mcolon1, skolemised                 | the same / **run, then forgotten** (d)                                            |
| an `<iterates>` function's ascription                                   | (no source syntax)                  | **run** (e)                                                                       |

(c) The step is the `opaque` work of a call taken by declaration
(`finishByDeclaration`): it relies on the callee (`World.relies`, so the
caller is proved relative to it, and a callee with open results makes it
inconclusive), it fails, returns, or splits on "returns" by the assertion's
effect, and the result is a skolem run through t in an `assume` search. It
is held to the hypotheses of a declaration, established at the assertion
for the call it ends (`inlinedCallVouched`): the closure is one the program
made, the call's argument and captures hold no unknown, and its matches
made no contract. Where one is open the assertion runs as written, as a
call with an open hypothesis is inlined. Two more conditions, from the
first review, since the hypotheses were written for a whole call and
this is a part of one (each a departure, (g) and (h) below): the effect is
the function's only where the function's count is the assertion's own
(`countAt`), and, once the work before it is done, nothing the dropped
part reads may hold an unknown (`openAscription`). It waits, as a call taken by
declaration does, for the work before it in the same call and as a choice
does, and, unlike such a call, it is a barrier to later choices
(`mayChoose`, `ascriptionOpen`) while something it reads is still unknown:
a later choice could otherwise bind a name it reads on one alternative,
where a run's dropped part started with it unknown (review rounds 2 and 3,
R2-1, I1). A type still unknown is such a name: the step does not wait
for it, as the rewriter does, but runs as written if it is unknown when
the step fires (R3-1), a departure, where the rewriter waits for the type and then skolemises. Otherwise the rewriter fires at once.

Not as the rewriter, each a departure the user has approved (each runs the
assertion, which is exact, splits it, or runs it before forgetting its
value, where the rewriter skolemises; (a), (b), (d), (e), (f), (g) and (h)
make verify prove less than the rewriter, and only (g)'s `for` body more,
where funl runs what it skolemises):

- ⚠ Approved. (a) A statement's value that holds an unknown (`z: any := _; z = (1 |
  2)`): one skolem would stand for a value the alternatives bind
  differently, and the function would be proved where a run gives two
  results. The rewriter skolemises it, and accepts that function as
  `<decides>` (measured, A1, also with `w: any; z: any := w`).
- ⚠ Approved. (b) `:t` in the function's own range: nothing checks it, and a run of
  `(x: int) => :int` is stuck. The rewriter accepts it (S4's g, P12's g,
  and `f(x:any) := :never`, whose call fails). funl reports it stuck; its
  callers are skolemised by (c), relative to it.
- ⚠ Approved (decided by the user, changed from "run"). (d) A function
  made inside the verification by a callee's code, and a contract's
  wrapper made there: funl does not verify functions where they are made
  ("Functions made inside a verify are not verified there"), so nothing
  stands behind their ascription. The rewriter verifies them where they
  are made (`fun_verify` in a lambda's body, with the outer assumptions)
  and skolemises without running. funl runs the ascription as written
  (exact: its count, failures and bindings are the run's), then forgets
  each value it gives, as the function's own statement's value is
  forgotten (`forgetAfterRunning`, `checkedAscription` in
  `src/skolemise.ts`; a value that holds an unknown is kept, as in (a)).
  That proves less than running it, never more, so no hypothesis is
  needed. It agrees with the rewriter on R3-1 (`g(x: int)(w: int): int :=
  x + w; f(y: int)<succeeds> := g(y)(1) > y`, both spellings), P7 (a
  factory) and P8 (a wrapper around a known function), all rejected. Where
  the wrapped function breaks the type it differs, soundly: the run fails
  or is stuck before anything is forgotten, so `main` of the authors' HO15
  (`gg := (x: int) => ()` through `type{(:int)<succeeds> => :int}`) is
  stuck in funl, where the rewriter accepts it and a run fails (H15). A made-inside function whose range is `:t` alone runs it
  too, t on an unknown input, which is stuck, as (b): `mk(n: int) :=
  ((x: int) => :int); f(y: int)<succeeds> := (mk(1)(y); 1)` is stuck in
  funl, accepted by the rewriter (J1).
- ⚠ Approved. (e) An `<iterates>` function's ascription: one skolem cannot stand for
  any number of results (the rewriter would give it `Succeeds ∩ Iterates`,
  one). As before, for declared ranges.
- ⚠ Approved. (f) The effect of an ascription in a `<decides>` function is
  `<decides>`: it splits on whether it returns. The rewriter gives it
  `Succeeds` and accepts a `<succeeds>` caller that a run fails
  (`g(x:int)<decides> := (:int = (x > 0; x)); f(y:int)<succeeds> :=
  g[y]`, rows D2 to D4 of the review; for a declared range this predates
  the change). Here funl proves less than the rewriter.
- ⚠ Approved. (g) A `<succeeds>` function's count is the sum over its alternatives,
  so it says how many results one ascription gives only where no
  alternative is made on the way to it: before it in its block, or around
  it (a choice). Where one is, the ascription splits as `<decides>`; in a
  `for` body, a search, a condition or another ascription's value it runs.
  The rewriter skolemises with the function's count and proves callers a
  run breaks: `g := ((x:int) => (:int = (x > 0; x)) | (:int = (x <= 0;
  0))); f(y:int)<succeeds> := (t := all{g[y]}; t[1])`, accepted, while
  `f[-1]` fails (review F1, also through `one`, `for`, and an earlier
  statement `a := (1 | 2)`).
- ⚠ Approved. (h) The dropped part may bind an unknown of the callee's own that later
  work reads: `g := ((x:int) => (w:any; (:int = (w = 5; x), w)));
  f(y:int)<succeeds> := (g(y)[1] = 7)` is accepted by the rewriter, and
  every run fails (review F2). funl runs the ascription when, the work
  before it done, a name its dropped part reads (or the call's argument or
  captures) holds an unknown; until then later choices wait for it
  (R2-1), so no alternative binds such a name first. A type still unknown when the step fires is such a name: the ascription runs as written, where the rewriter waits for the type and skolemises (R3-1).

(f), (g) and (h) close soundness holes where Verse's own rule proves
callers whose runs fail, consistent with the approved choice to keep
funl's verify sound (the soundness statement under "Decisions").

- Conservative, and not the rewriter's: a recursion through an ascription
  in a branch, `g(n:int)<succeeds> := if (n < 1) then {0} else {:int =
  g(n-1)}`, has no range (its body is not one ascription), so the
  recursive call is not taken by declaration: inconclusive, where the
  rewriter, which unfolds it, accepts g (E1). A function made in the body
  whose range is `:t` alone is run as (b) (E10). A statement `z: any := (x,
  1)` forgets a tuple, and indexing an unknown tuple is not modelled:
  inconclusive, where it was proved (E15; the rewriter rejects).

Also changed with it: a declared range whose type is not a name evaluates
the type before the body, as it must be known to skolemise without running
the body (it was evaluated after). And `<fails>` intersected with
`<succeeds>` is an error in the rewriter; funl's `<fails>` ascription fails.

### Measured

The tester's verify mode at `d0eabab` (`scratchpad/sk/meas.cmp`), against
funl before and after. "rejects" is the rewriter's remaining verify of the
caller.

| Row       | Program (caller `f`, callee `g`)                                                       | Rewriter             | funl before            | funl now                                               |
| --------- | -------------------------------------------------------------------------------------- | -------------------- | ---------------------- | ------------------------------------------------------ |
| S1        | `g := (x: int) => (z := x + 1; :int = z)`, `f(y) := g(y) > y`                          | rejects f            | proved                 | violated                                               |
| S2        | an ascription in each branch of an if                                                  | rejects f            | proved                 | violated                                               |
| S3        | `g := (x: int) => (z: int := x + 1)`                                                   | rejects f            | proved                 | violated                                               |
| S4        | `g := (x: int) => :int`                                                                | accepts g, rejects f | g stuck, f stuck       | g stuck (b), f violated                                |
| S7        | `(:int = x + 1) \| 5`                                                                  | rejects g, f         | g, f violated          | the same                                               |
| R3-1      | curried, `g(y)(1) > y`, both spellings                                                 | rejects f            | proved                 | violated (d)                                           |
| R3-2      | `g := (x: int) => (:int = (z := x + 1; z))`                                            | rejects f            | proved                 | violated                                               |
| VD1-VD6   | declared ranges, `:t = e` bodies                                                       | as pinned            | agree                  | agree                                                  |
| inc5/inc7 | slides 4-5                                                                             | rejects f5 and f7    | f5 violated, f7 proved | the same (f7: their solver's overflow)                 |
| P1        | `f(x: int) := (z: int := x - 1; z < x)`                                                | rejects f            | proved                 | violated                                               |
| P5        | the same statement in a callee, `g(y) < y`                                             | accepts              | proved                 | proved                                                 |
| P5c       | `g := (x: int) => (z: int := x - 1)` as the whole body                                 | rejects f            | proved                 | violated                                               |
| P6        | the range ascription of a function made in f's body                                    | accepts              | proved                 | proved                                                 |
| P7, P8    | a factory's function; a wrapper around a known function                                | rejects f            | proved                 | violated (d)                                           |
| H15       | the authors' HO15: a wrapper around `gg := (x: int) => ()`                             | accepts m; runs fail | stuck                  | stuck (d)                                              |
| P12       | `g := (x: int) => (:int, :int)`                                                        | accepts g, rejects f | g, f stuck             | g stuck (b), f violated                                |
| P14       | `(z := x - 1; :int = z)`, `g(y) < y`                                                   | rejects f            | proved                 | violated                                               |
| P16       | `(:int = (x > 0; x))`: the failure is dropped                                          | rejects g, accepts f | the same               | the same                                               |
| A1        | `f(x: int)<decides> := (z: any := _; z = (1 \| 2))`                                    | accepts f            | violated               | violated (a)                                           |
| F1        | ascriptions in a choice's branches, `all{g[y]}[1]`                                     | accepts f; runs fail | violated               | violated (g)                                           |
| F2        | the dropped part binds g's own `w`                                                     | accepts f; runs fail | violated               | violated (h)                                           |
| D2        | `g(x:int)<decides> := (:int = (x > 0; x)); f(y:int)<succeeds> := g[y]`                 | accepts f; runs fail | violated               | violated (f)                                           |
| G1        | `g(x:int)<decides> := (a := (x > 0; x); :int = a)`, `f(y:int)<fails> := (y < 0; g[y])` | accepts f            | proved (inlined)       | proved (after the review; violated in the first round) |

Pinned where they agree, and the departures as such, in
`src/machine.verse.test.ts` ("Essential Verse's verify on ascriptions").
The soundness fuzz `src/verify.ascription.soundness.test.ts` generates
callees with these shapes (ascribed values that fail, choose, are not of
the type, or bind an unknown argument; declared ranges, curried
definitions, factories, every effect) and callers that use them, replays
every world and holds every proved function to the grid; it catches each of
four planted bugs (the effect ignored, the hypotheses skipped, a value with
an unknown skolemised, `<iterates>` skolemised).

## An example for every finding

A world's path condition may be one no argument satisfies: the facts keep
only bounds of a product, so `y := x * x; y < 0` is a world, and so is
`x * y ≠ y * x`. A finding from such a world is a sound "may" (the verifier
never says more than "may" of it), but `f := (x: int)<succeeds> => { y := x

- x; if (y < 0) then { () + 1 } else { 1 } }` read as stuck with nothing to
  show for it.

Decided: a finding carries an example, or says it has none.

- An example is always a concrete run (since the fifth review round, F1).
  A witness the solver draws from a world's path condition is run on the
  ordinary machine and shown only if that run shows the finding (up to
  four witnesses of the finding's worlds are tried). A world that took a
  call by a declaration draws no witness.
- Otherwise the function is run on the ordinary machine over the grid of
  arguments the second oracle uses and the program's own boundaries, small
  integers first (`src/verify.examples.ts`, on which
  `src/testing/grid.oracle.ts` rests). The first run that shows the
  finding is its example: a call stuck where the world is for "may get
  stuck" (a broken check among the places), the body's count for the
  others.
- (The examples of this bullet predate round 7: their "errors" are now
  stuck checks, and the reading is the same.) How a call ends is read from the call as the program runs it, `all{
  f[argument] }` with no check added (`endingOf`; review round 2, 2 and
  3). The checked form `matches; check<fx>{ rest }` is verify's reading,
  and its check changes how a run ends. With `t := (n => { (n >= 0; n) |
  check<succeeds>{ fail } })`, every call of `f := (x: t)<fails> => 1`
  errors in the type, but the checked form's `check<fails>{ 1 }` errors
  first and leaves the other alternative stuck on a tuple: `f[()]` was
  shown as a stuck call. With `=> fail` under `<succeeds>` every call ends
  with no result, and the checked form errors. And a count read in one
  alternative of the matches hid a check the body breaks in another (`t
  := (n => (0 | 1))`, `if (x = 0) then { 1 } else { check<succeeds>{ fail
  } }`: every call errors). So a stuck or broken example is a call the
  plain run leaves stuck or broken. (Since round 7 every such "error" is
  a stuck check, and the example a stuck call; the reading is the same.) Only where the plain run ends with
  results is the checked form run, for what the plain one cannot say: the
  body's count in one alternative (the plain total is the sum over them,
  and none is also what a rejected argument gives). A count is shown only
  if the plain run has that many results (`shownOn`), and only from an
  alternative whose matches were done (review round 6, 2: the plain run's
  "no result" may be a rejection, and the checked body's count of none
  beside an unfinished match is then no example of "may fail"). Where the
  matches
  choose, the checked run has a count per alternative, and each is shown
  (`countsBy`; review round 5, 2): with `t := ((n: any) => (0 | 1))`, `if (x = 0)
  then { 1 } else { (1 | 2) }` gives one result and then two, and `f[0]`
  is the example of "several results". Both runs are charged to the
  function's budget of steps.
- The closure called is the function's own (review round 7, 1): `'called
  := f` (the checked form, for the checked run) is put right after the
  function's definition, under a name no source can write, and the
  program's end calls that. Made at the end instead, the closure captured
  what a later binding shadows there: `k := 1; f := …k…; exists k { k = 0;
  f[0] }` ran `f` with `k = 0`, and showed `f[0]` stuck where it returns.
- The program's last expression is kept and run before the call (review
  round 8, 2): it may bind what the function captures (`exists c { f :=
  …c…; c = 0 }`), and a call made in its place ran with `c` unknown. Where
  the last expression has no result, no branch is left to call in, and
  the finding has no example. The call is not put in its place (review
  round 9): what a failing expression bound before it failed can matter
  (`finish := ((u: any) => { c = 0; all{f[0]}; fail }); finish[0]` binds `c`,
  calls `f`, and fails; a call made without it showed `f[0]` stuck, where
  every call in the program returns). Otherwise the call is appended after
  the last expression, which need not finish first: with `() + 1` last, the
  injected `all{f[0]}` still runs and can show its example. There is no
  example only when the injected call never runs or gives no usable ending.
- The call's branches are those of the injected `all`, known by a mark on
  it, not the last search the run recorded: where the program's own code
  errors before the call starts (a top-level `one{ check<succeeds>{ fail }
  }`), no call ran, and the run shows nothing (review round 3, 1). Since
  round 7 that `one` is stuck and the call runs beside it: its branches,
  not the `one`'s, say how it ends.
- An example of "may get stuck" is a call that waits on work written where
  a world of the finding waits (review round 4, 2), a broken check
  included: a function may break several checks, and `f[0]` breaking one
  is no example of another, which stays "(no example found)" (review round
  3, 2, then for "may error"). `Finding.searched` says the example
  was found this way: it is a real run, on a path that need not be the
  one the finding's condition describes. This also gives an example to a
  world that took a call by its declaration, which has no witness.
- With none, the finding stays, worded "may get stuck (no example
  found)", "may fail (no example found)", and `Finding.unconfirmed` is
  set. A definite wording is not used without an example. The verdict
  does not change: such a function is stuck or violated, never proved.

Limits, ours: only a function the program defines at top level is run (its
captures are in scope at the end of the program); a function whose
parameter has a function type is not (no argument on the grid keeps the
type, and a run on one that does not shows nothing of the function). That
is read from the parameter's matches, through the names the program
defines (`mayTakeFunctionType`), whether or not a world called the
parameter. A function that cannot be run has no example at all, a
confirmed witness included: a finding on a function type reads "(no
example found)".

A search for an example never throws and never runs away (`boundedRun`).
Each run has a step budget (`VerifyOptions.exampleSteps`, 0 for no run,
and then no example), and is given up when a step prints more than a bound
(a value that doubles at each call, `f[(x, x)]`, is printed in full by
every step that handles it, and exhausts the host long before the steps
do); the runs made of one function share a budget of steps too
(`SEARCH_STEPS`). A run given up shows nothing, and the finding reads "(no
example found)". The two oracles run arguments the same way.

Every bound counts what the machine does, none reads a clock, so
`verdicts()` is a function of the program alone. That matters because the
wording depends on the example: a finding without one says "may … (no
example found)", and "fails" or "succeeds" (every call does) is only said
with one. The same program gives the same wording on any host.

## What a finding shows

`Finding.assumptions` is the whole path condition, in the order assumed.
`Finding.condition` is what is worth showing of it (`minimalCondition` in
`src/world.ts`; `World.asked` keeps the questions beside their text): a
comparison the other comparisons imply is left out (`x <= 5` beside `x <=
3`), and so is what the parameter says of every argument it takes (`x is an
integer` for `x: int`, `argument is a tuple of 2` for `(x, y)`). A part of
the argument the source does not name is called by its place, `argument`
or `argument.0`, never by the parser's `'1` (`partName`).

Nothing shown names what the source does not write (`readerText` in
`src/world.ts`): a skolem is printed without its marks, an unknown variable
by its name (`c`, not `?c#2`), and a name the machine made up as `…`: the
result of a call whose callee is not a variable is `…[n]` in a path
condition, and a broken check reads `f(…) gave no result` where the
argument is not a variable. The machine's own trace keeps its names, for
the debugger. A row is named by the definition that binds the function
term (`f := …`); a function that is only part of what a name is bound to,
or has no name, is `function at line N`; a function type is named by the
type.

## Table, stage 2

68 rows (66 until the rule for a stuck type, which added nat-loose and
nat-declared and made the shared `nat` ask for an integer, as the authors'
prelude `nat` does). The machine mode differs from the analysis on 11: T4,
T44, Rec2, nat-loose (stuck, a verdict of its own); one-cover, exclusive, unbound, call-result
(pass by a case split, a woken comparison, an inlined call); range-sum, mult
(pass by bounds on a sum and a product); mutual (pass: the analysis reports
a false "may error"). All eleven are improvements or the stuck decision; no row
regresses. Two rows are inconclusive, both references. Every target row of the
plan has its expected verdict: Rec1, Rec3, down, down-equal, down-gt,
range-down, call-range, HO1, HO14-arg pass; down-not, range-shift,
range-captured, range-dispatch, HO2, HO13-arg, HO15-arg fail.

Since the analysis was taken out of verify ("Decision"), the seven
recursive rows with no declared range (Rec1, Rec3, down, down-equal,
down-not, down-gt, mutual) are inconclusive: nothing stands for their recursive
calls. Rec2 is still stuck, on a tuple, before its recursive call. So the
mode differs from the analysis on 10 rows, and 9 rows are inconclusive. The
authors' rewriter does not end on the same rows as written (note 1 below).

Coverage, asserted by "the two oracles cover the table as counted": replay
ran 189 worlds on 706 witnesses with no mismatch and left 11 worlds, all
because their path takes a call by its declaration; the grid held 50 proved
functions to 2170 runs, 2161 of which finished, with no violation and no
stuck run. (With the analysis's summaries, before: 190 worlds on 707
witnesses, 18 left; 58 functions, 2522 runs, 2489 finished.) (Before the second review round: 1847 runs, 1547 finished, on
integers from -4 to 9 only, stuck runs not looked at. Before the rule for
a stuck type: 56 functions, 2434 runs, 2071 finished; the runs of a tuple
through the untyped `nat` were stuck in it and passed over, and now fail in
`int`.)
The runs that do not finish are cut short by the step budget or the
nesting limit: recursion from an argument far from zero, which gets a
smaller budget (`FAR_STEPS`).

No table verdict changed in the second review round.

## Three-way comparison

Measured, stage 3, and again for the rows about `nat` when the rule for a
stuck type was decided (note 5): each of the 68 rows under the analysis (`infer()`), the
machine mode (`verify()`) and the authors' tester at `d0eabab`. For
classing, `stuck` counts as a rejection (the authors have no such verdict).
The machine column is as measured then, with the analysis's summaries
standing for rangeless recursion. Without them, which is the rule now
("Decision"), Rec1, Rec3, down, down-equal, down-not, down-gt and mutual
are inconclusive in the machine column, as they do not end in the authors'
rewriter as written (note 1).

| Row            | About                                    | Analysis | Machine      | Authors   | Class          |
| -------------- | ---------------------------------------- | -------- | ------------ | --------- | -------------- |
| T3             | x + 1                                    | pass     | pass         | pass      | agree          |
| T4             | int + tuple gets stuck                   | fail     | stuck        | fail      | agree          |
| T15            | decides on x > 0                         | pass     | pass         | pass      | agree          |
| T16            | if/else both succeed                     | pass     | pass         | pass      | agree          |
| T39            | if 0 <= x                                | pass     | pass         | pass      | agree          |
| T43            | exists bound in both branches            | pass     | pass         | pass      | agree          |
| T44            | comparison on unbound exists             | pass     | stuck        | fail      | with authors   |
| T49            | x = 3 on any int                         | fail     | fail         | fail      | agree          |
| T50            | x = 3 on domain three                    | pass     | pass         | pass ⁴    | agree          |
| Rec1           | recursive sum, base n < 1                | pass     | pass         | pass ¹    | agree          |
| Rec2           | recursive sum, untyped parameter         | pass     | stuck        | fail ¹    | with authors   |
| Rec3           | recursive sum, base returns n            | pass     | pass         | pass ¹    | agree          |
| Dec11          | decides callee always succeeds           | pass     | pass         | pass      | agree          |
| FO20-suc       | call with tuple outside domain, succeeds | fail     | fail         | fail      | agree          |
| FO20-dec       | same, decides                            | pass     | pass         | pass      | agree          |
| Dec8a          | domain fixes z = 666, arithmetic         | pass     | pass         | pass      | agree          |
| Fin2b          | if on fact from domain                   | pass     | pass         | pass ⁴    | agree          |
| HO1            | call function-typed parameter            | pass     | pass         | pass      | agree          |
| HO2            | call it on a tuple                       | fail     | fail         | fail      | agree          |
| HO13-arg       | pass nat->int where int->int wanted      | fail     | fail         | fail      | agree          |
| HO14-arg       | pass any->int                            | pass     | pass         | pass      | agree          |
| HO15-arg       | pass int->tuple                          | fail     | fail         | fail      | agree          |
| implied        | x > 5 implies x > 3                      | pass     | pass         | pass      | agree          |
| not-implied    | x > 5 does not imply x > 6               | fail     | fail         | fail      | agree          |
| else           | else of x > 5                            | pass     | pass         | pass      | agree          |
| offset         | x + 1 > x                                | pass     | pass         | fail      | with analysis  |
| equal          | x = 3 implies x > 2                      | pass     | pass         | pass      | agree          |
| join           | fact kept across join                    | pass     | pass         | pass      | agree          |
| nat            | nat x: x + 1 > 0                         | pass     | pass         | fail      | with analysis  |
| nat-not        | nat x: x > 0                             | fail     | fail         | fail      | agree          |
| call           | guarded call into nat domain             | pass     | pass         | pass      | agree          |
| call-not       | unguarded call into nat domain           | fail     | fail         | fail      | agree          |
| down           | nat countdown, base n < 1                | pass     | pass         | pass ¹    | agree          |
| down-equal     | nat countdown, base n = 0                | pass     | pass         | fail ¹    | with analysis  |
| down-not       | nat countdown, wrong base                | fail     | fail         | fail ¹    | agree          |
| nat-loose      | untyped type, stuck on a tuple           | pass     | stuck        | fail ⁵    | with authors   |
| nat-declared   | type declaring effect and range          | pass     | pass         | pass ⁵    | agree          |
| nat-ge         | nat x: x >= 0                            | pass     | pass         | pass      | agree          |
| minus          | x - 1 < x                                | pass     | pass         | pass      | agree          |
| sequence       | check<succeeds> after a guard            | pass     | pass         | pass      | agree          |
| two-vars       | x < y implies y > x                      | pass     | pass         | pass      | agree          |
| alias          | fact through alias                       | pass     | pass         | pass      | agree          |
| disequal       | else of x = 3 twice                      | pass     | pass         | pass      | agree          |
| tuple          | fact through tuple projection            | pass     | pass         | pass      | agree          |
| down-gt        | nat countdown, test n > 0                | pass     | pass         | pass ¹    | agree          |
| choice-in      | one{} with a covering alternative        | pass     | pass         | pass      | agree          |
| compound-else  | else of a conjunction                    | fail     | fail         | fail      | agree          |
| all-escape     | fact inside all{} escaping               | fail     | fail         | fail      | agree          |
| ref-write      | fact after cell write                    | fail     | inconclusive | n/e ³     | not comparable |
| unbound-bad    | comparison waiting on binding, false     | fail     | fail         | fail      | agree          |
| else-equal     | else of x = 3 then x = 3                 | fail     | fail         | fail      | agree          |
| join-identity  | joined value is not x                    | fail     | fail         | fail      | agree          |
| unproved       | callee with unproved effect              | fail     | fail         | fail      | agree          |
| not-exclusive  | overlapping alternatives, decides        | fail     | fail         | fail      | agree          |
| one-cover      | one{} over covering alternatives         | fail     | pass         | pass      | with authors   |
| exclusive      | disjoint alternatives, decides           | fail     | pass         | pass      | with authors   |
| unbound        | comparison woken by binding, true        | fail     | pass         | pass      | with authors   |
| ref-read       | fact through cell read                   | fail     | inconclusive | n/e ³     | not comparable |
| call-result    | g(x) > x via body n + 1                  | fail     | pass         | fail      | alone          |
| range-down     | declared nat range on recursion          | pass     | pass         | fail      | with analysis  |
| call-range     | dependent range r > n                    | pass     | pass         | fail      | with analysis  |
| range-bad      | range not met                            | fail     | fail         | fail      | agree          |
| range-shift    | range that changes the value             | fail     | fail         | fail      | agree          |
| range-captured | range returning captured value           | fail     | fail         | fail ²    | not comparable |
| range-dispatch | range dispatching on shape               | fail     | fail         | fail ²    | not comparable |
| range-sum      | nat range on n + f(n-1)                  | fail     | pass         | fail      | alone          |
| mult           | nat x: x * 2 >= x                        | fail     | pass         | fail      | alone          |
| mutual         | even/odd mutual recursion                | fail     | pass         | timeout ¹ | alone          |

1. Measured with an `:int` range added on the Verse side. As written in
   funl, with no range, the seven recursive rows (Rec1, Rec2, Rec3, down,
   down-equal, down-not, down-gt) time out in the rewriter, as every
   recursive function without a range does. mutual times out as written;
   with `:int` ranges it fails, and with ranges and `n < 1` as the test it
   passes.
2. The rewriter also rejects sound controls of these rows (a range
   `{r > 0; r}`, a body declared `<fails>`), so its rejection says nothing
   about the trap.
3. Not expressible: the authors' front end stops on `var`.
4. With the domain as `where x = 3`, `type{3}` or a `<closed><decides>`
   type. An unannotated `three(n:any) := …` fails there.
5. The rows that use `nat` were measured with the authors' prelude type,
   `nat(x:any) := { isInt$[x]; x >= 0; x }`, which asks for an integer
   first. funl's shared `nat` did not until the rule for a stuck type; it
   is now `(n: int) => { n >= 0; n }`, and the fifteen rows that use it
   were run again at `d0eabab` with the same verdicts. nat-loose:
   `f(x:any where x >= 0)<closed> := { x >= 0; x }` is rejected, and
   accepted with `x:int where …`; so is the row with a named `loose(n:any)
   <closed><decides>` type, where the type is rejected by itself as well.
   nat-declared: the row's type asks for an integer first, `strict(n:any)
   <closed><decides>:nat := { int[n]; n >= 0; n }`, and the row passes.
   Without `int[n]` the type is rejected by itself in both verifiers: a
   tuple reaches the range while `>=` waits, which breaks the range's check
   (stuck in both, since round 7).

Totals:

| Class                                             | Rows |
| ------------------------------------------------- | ---- |
| all three agree                                   | 49   |
| machine agrees with the authors, against analysis | 6    |
| machine agrees with the analysis, against authors | 5    |
| machine alone                                     | 4    |
| not comparable                                    | 4    |

Reasons, per row. Every row where the machine and the authors differ was
run on the ordinary Machine on concrete arguments: each run has exactly one
result, so the machine's `pass` is right on all of them.

- **With the authors** (T44, Rec2, nat-loose, one-cover, exclusive,
  unbound). T44, Rec2, nat-loose: a stuck run, which the analysis does not
  model; in nat-loose it is stuck in the parameter's type. one-cover,
  exclusive: a case split, which a join cannot make. unbound: a comparison
  woken by a later binding, which the analysis reads in evaluation order.
- **With the analysis** (offset, nat, down-equal, range-down, call-range).
  offset, nat, call-range: the authors' solver fails on `x + 1 > x`
  (`x - 1 < x` is accepted), from an overflow in it (see the note below);
  call-range passes there with `n - 1` and `r < n`. down-equal, range-down: `n >= 0` and `n <> 0`
  do not give `n >= 1` in their solver; range-down passes there with
  `n < 1` as the test.
- **Machine alone** (call-result, range-sum, mult, mutual). call-result:
  both verifiers inline the callee; the authors fail on the same overflow,
  the analysis has no fact across the call. range-sum, mult: bounds on a
  sum and a product, which neither other verifier keeps (the authors
  reject `x + y >= 0` for two naturals, and `x * 2 >= x` in four
  spellings). mutual: induction on the declaration; the analysis reports
  a false "may error", the rewriter times out.
- **Not comparable** (ref-write, ref-read, range-captured,
  range-dispatch): notes 3 and 2. On the last two the machine agrees with
  the analysis.
- **Stuck** (T4, T44, Rec2, nat-loose): the machine says `stuck` where the
  authors say `fail`. Both reject; funl names the reason (the Machine is
  stuck on `f[1]`, `f[1]`, `f[(1, 2)]`, `f[(1, 2)]`).

No machine verdict among the 68 was found wrong on the merits, nor on
adversarial variants near the disputed rows (`x * 2 >= x` on an int,
`x * 2 > x` on a nat, a `one{}` with a gap at 5, a lying range, mutual
recursion with `even(n - 2)`: all violated with a witness). Two verdicts
that are right but worth knowing:

- `f := (n: int)<succeeds> => f(n)` was proved (by the analysis too): no
  run ends, so the claim holds of none. It is inconclusive now, with no range;
  `f(n: int)<succeeds>: int := f(n)` is proved.
- `f := (n: int)<succeeds> => if (n < 1) then { 0 } else { f(n - 1) >= 0; 1 }`
  was violated though every run keeps the effect: the recursive result had
  a kind and no bound. It is inconclusive now; with `: nat` it is proved.

The table's recorded `authors` column (`src/verify.table.test.ts`) now holds the measured values on the three rows where it differed: mult (was pass, measured fail), range-shift (was n/a, measured fail, with a control that passes) and mutual (was n/a, measured timeout as written). For the recursive rows it records the verdict with a range added (note 1).

**Note: the authors' solver overflows on `x + 1 > x`.** This is not a
departure. funl proves `x + 1 > x`, and the slides' f7 (slides 4-5:
`inc7(x:int) := x+1; f7(x:int)<succeeds> := inc7(x)>x`, "Accept f7"),
as the slides intend. The authors' rewriter fails both, and the cause is a
bug, not a rule (measured at `d0eabab`, 2026-11-15):

- The call is not the cause. Inside verify the rewriter applies a known
  closure: f7's remaining verify holds `r1 = intAdd$[<u1, 1>]`, inc7's body.
  `reduceVerifyApp` makes only a skolem function opaque (VSkolApply), and
  only an ascription is opaque (Skolemise), so f5 (`inc5(x:int):int`)
  is rightly rejected, with a skolem `sk`. f7 written with no call at all,
  `(x+1) > x`, fails the same way.
- The facts are refutable. `not(r1 > u1)` and `r1 = u1 + 1` give a
  negative cycle in the difference constraints `Core/Solver.hs` builds
  (`defEdges` reads `x = y + k`). But `Epic/BellmanFord.hs` gives a vertex
  it has not reached the distance `maxBound`, and `shrinkEdge` computes
  `du + w` with no guard: across an edge of weight +1 out of such a vertex
  that wraps to `minBound`, and the poisoned distances hide the cycle.
  Whether a case is hit depends on the order of the vertices, so the
  result looks arbitrary: `x - 1 < x`, `x > x - 1` and `x + (-1) < x`
  pass; `x + 1 > x`, `x < x + 1`, `1 + x > x`, `x + 2 > x`,
  `x - (-1) > x` and `{ y := x + 1; y > x }` fail. The variable's name
  makes no difference.
- Confirmed on a private patched copy of the tester (the shared one is
  untouched): with `shrinkEdge` relaxing only from a vertex already
  reached, f7 is proved in 275 steps, f5 is still rejected, `x + 1 > x`
  and every spelling above pass, and the rows offset, nat, call-result
  and call-range pass. All 204 verdicts of the authors'
  `tests/verify.versetest` are unchanged by the patch. down-equal,
  range-down, range-sum and mult still fail there: they need other
  reasoning (sharpening, bounds on sums and products), and the
  departures below stay as recorded.

The guide's verifyOpacity example keeps f7 as proved, the slides' verdict.

## Decision

The machine mode's verdict is the product's (decided after the comparison:
no row regresses against the analysis, ten (now eleven) improve or name a
stuck run, and the two inconclusive rows are references).

Then, later: verdicts come from running only. The analysis had four jobs
in verify, all removed, because it is funl's own addition, not Essential
Verse, and it doubled the outcomes the guide must teach ("via analysis",
"no finding", "not checked"). In the authors' design a verify block that
does not reduce is rejected; here that is the verdict `inconclusive`.

- **No fallback.** A function running cannot decide (a reference, something
  not modelled, a budget, a call before a capture is bound) is inconclusive,
  with the reasons why. `verdicts()` (`src/verdicts.ts`) shows proved,
  violated, stuck or inconclusive, and nothing else; it no longer takes or runs
  the analysis. (Before: the analysis's finding, marked "via analysis", or
  "unrefuted", shown as "no finding".)
- **No summaries.** A recursive call is taken by its declared count with
  its declared range only, as the authors' Skolemise; with no range the
  verdict is inconclusive (`reentrantDeclaration` in `src/declaration.ts`).
  (Before: the kinds of the analysis's summary stood for a missing range.)
- **No notes outside functions.** Only functions get verdicts (every
  function term, a function with no count being `<succeeds>`); a call such
  as `f[i]` with `i` a logic variable, or a check `f(x)` outside any
  function, is not reported. (Before: the
  analysis listed them at the call.)
- **No heap effects.** `<reads>`, `<writes>`, `<allocates>` (and
  `<transacts>`, `<computes>`) are parsed and accepted, and not checked, as
  the authors' front end parses them and their core `Effect` has count
  effects only. (Before: the analysis checked them, and a broken one made a
  proved function violated.)
- `Verdicts.complete` is false when a budget, the run's or a
  verification's, left a function inconclusive.
- The analysis (`src/infer.ts`) stays, with its own tests, for the
  debugger's view of the Core: inferred signatures, and the shape and count
  of each node.

## Departures from the authors

- Ask before forking: an entailed comparison does not fork, so a discharged
  copy is a message, not a branch. Verdicts are the same.
- Verify is a mode, run beside the program; theirs runs with the program.
  As theirs, it verifies every function term, a function with no count
  written being `<succeeds>`, and only closures the program's run makes
  (theirs adds a `verify` where a function term is matched: measured, a
  function made only inside an uncalled function's body, or only on a
  failing path, is not verified there either). Ours lists the others as
  inconclusive; theirs says nothing.
- Rangeless recursion is inconclusive instead of diverging.
- Disequality sharpening comes from our solver (row down-equal, which their
  rewriter rejects). Offsets, `x + 1 > x` (rows offset, nat): their
  rewriter rejects them too, but from an overflow in its solver, so funl
  follows the slides there (the note under "Three-way comparison").
- A call is taken by declaration only once its parameter's matches are done
  and no earlier work may still choose, only for a closure the program
  made, only if its argument and captures hold no unknown when it is
  reached, and only if its parameter's matches make no contract; theirs
  fires where the rewriter reaches it.
- An `<iterates>` callee is inlined, not taken by declaration, and its
  ascriptions are run.
- Skolemise is held to the hypotheses of a declaration, waits as a call
  taken by declaration does, and is not applied to the function's own `:t`
  or to a statement's value with an unknown; the ascriptions of functions
  made inside the verification by a callee's code run before their value
  is forgotten; and a `<decides>` or alternative ascription splits (see
  "Skolemise": (a), (b), (d) to (h), each ⚠ Approved).
- A computed integer keeps the bounds its operands give (sums, differences,
  products); theirs is a fresh unknown.
- Budgets and "inconclusive"; theirs times out.
- A stuck world is its own verdict, not a rejection like any other. (A
  world stuck in the parameter's matches was a note until "What is a
  call"; it is the function's now, as theirs.)
- References: see below. They have none.

## Heap effects

Stage 1 and 2: any reference operation inside a verify makes it inconclusive
(rows ref-write, ref-read). Heap effects are not checked at all
("Decision"). Proposed later, if wanted: references allocated in the world are exact (its
heap is the branch's); a read of an older reference gives a fresh skolem; a
write to one is recorded; worlds never hand their heap to each other; the
recorded operations are checked against `<reads>`, `<writes>`,
`<allocates>`.

## Risks

- **A symbolic step that disagrees with the concrete Machine.** Every place
  that inspects a value's kind must handle a skolem; `Value` is a
  discriminated union, so the compiler lists them. Oracle: replay. For each
  finished world, draw several witnesses of its path condition (integers at
  the ends of its bounds and inside, and each kind of value where the
  assumptions leave one open: `()`, a function, a tuple holding one), run
  the ordinary Machine on each, and require the world's outcome.
- **Assumption forks in the wrong place** (in the search, not the world).
  Rows T16, one-cover, all-escape and compound-else each fail if this is
  wrong.
- **Path explosion.** Bounded by the world budget; asking first and
  taking recursive calls by declaration keep the count small. A tuple index by a skolem costs
  one world per item.
- **Induction or circularity.** A recursive call assumes the declared effect:
  induction over the runs that end, finished or stuck, as the authors'
  Rec0a (spelled out under "Calls"). It holds of a proved function only: a
  function with a finding takes nothing definite from its own declaration.
- **Discharging too much.** A world is discharged when a declared range
  rejects the unknown result. If the callee's declaration is false this
  hides runs; the callee is the one reported, and `relies` names it.
- **Solver incompleteness.** A dropped fact (the 32-variable cap) or an
  unused disequality can only keep an infeasible world: a false diagnostic,
  never a missed one.
- **Shared state between copies.** `peek` and the check ahead run on copies;
  the world holder and the skolem counter must be copied or restored with
  them.

## Stages

1. **Skolems and worlds.** First-order integer functions, tuples of them,
   inlined calls, no heap. Expected to change from today: one-cover,
   exclusive, unbound, call-result (pass); T44, Rec2, T4 (stuck). All other
   rows without recursion, ranges at calls or function types must agree with
   today.
2. **Calls** (built). Calls taken by declaration, summaries for rangeless
   recursion (since removed: "Decision"), contracts, the grid oracle. Rows Rec1, Rec3, down, down-equal,
   down-gt, down-not, range-down, call-range, range-shift, range-captured,
   range-dispatch, HO1, HO2, HO13-arg, HO14-arg, HO15-arg; a new row,
   mutual. range-sum and mult pass too, by bounds on sums and products.
3. **Comparison, then UI** (done). Three verdicts per row (analysis,
   Machine mode, the authors' tester) over the whole table, each difference
   explained ("Three-way comparison"). Then: stepping a verification in the
   debugger, with path conditions and discharged copies; guide Part III;
   docs.
4. **Optional: references** as above.

## Stop lines

- No join inside a body, no SMT, no invariant inference beyond the analysis's
  shapes.
- Functions made inside a verify are not verified there; they are
  inconclusive where the program's own run does not make them, and their
  ascriptions run before their values are forgotten (departure (d)).
- Each closure made outside a verify is verified; nothing bounds how many but
  the run's steps.
- Unknown-length tuples, skolem references and function equality on skolems
  are inconclusive, not modelled.

## Open questions

- (Decided by the user: follow Skolemise for every ascription verify
  reaches, with the departures (a), (b), (d) to (h) approved; see
  "Skolemise". For (d) the user chose to run, then forget.)

- (Decided.) A world stuck in the parameter's matches was a note, not a
  finding. It is a call now, blamed as with a callee, and so is one whose
  check ended meanwhile with results. One whose check ended with no result
  has no verdict from running (review round 6, "What is a call"): reading it needs the body run as a call runs it, beside the
  matches and not inside a check, which is the open question here.
- Should a discharged copy appear as a pruned branch in the tree, for
  teaching, although no state is copied for it? (Stage 3.)
- (Decided in round 4, C.) A finding on a path through arithmetic the
  bounds do not pin down may be infeasible (`y := 0 - x; y + x = 0` "may
  fail"). It stays a finding, marked unconfirmed, unless a run on the grid
  shows it: "An example for every finding". Still open: a finding of a
  function whose parameter has a function type is always unconfirmed where
  its world has no witness, since no argument on the grid keeps a function
  type. Generate functions of the type?
- An `<iterates>` callee is inlined; a call holding an unknown is
  inlined or given up; a caller of a function with open results or no
  verdict is inconclusive. Each is a choice of ours (see "As built (stage 2)").
  Keep?
- (Decided in the fifth review round, F3.) A capture unbound when its
  function is verified is taken as the program ends up binding it; a call
  the run makes before then saw an unknown, and may bind it itself (`g`
  returning `(1, c)`, `f` matching it against two tuples: every world has
  one result, the run has two answers). Such a function is now inconclusive,
  never proved: proviso 2, and the fifth round in the log.
- From the second review round: a function type is established of an
  argument in no way but "it is the verified function's own typed
  parameter", and even then the callee is inlined, not taken by
  declaration, since a wrapper around a function that keeps a type keeps
  it only for types that are idempotent (`t := ((k: any) => { k > 0; k - 10 })`
  as a range is not). So recursion with a function-typed parameter is
  inconclusive. Establish the hypothesis instead: verify the wrapper on a skolem
  inside the caller's world (a nested verification), or compare types?
- From the second review round: a stuck world in which a call taken by
  declaration waits is inconclusive, though the run is often stuck too (R2's
  first example). A declaration does not say whether the body forks; a
  declared "may fork" would let the step wait only where the body does,
  and make these worlds findings again.
- `trustsOpenResult` flags a world as soon as the result's skolem exists,
  also where the call then fails (`<decides>`) and no result was used: an
  inconclusive reason more than needed, never a wrong verdict.
- A caller stays proved relative to a violated callee: the UI must show
  "relative to g, violated" prominently. (It does, through callees too:
  "relative to t (through u), which may get stuck".)
- (Superseded in round 7: a broken check is stuck, and a failure beside it
  fails the call, in a world as in a run, so `f` below is proved. Kept for
  the history.) (Decided, review round 2: the run is the ground truth.) A world that
  ends with an error in the parameter's matches is a broken check only
  where a call is known to reach that error. The ordinary machine ends a
  branch on whichever of a failure and an error it reaches first: with `t
  := (n => { (n >= 0; n) | check<succeeds>{ fail } })` and `f := (x:
  t)<decides> => fail`, the body fails first and every call ends with no
  result. The world cannot say which comes first: its body starts later
  than a call's, inside the check, and had not started when the error
  came. So it is read as the error only where the body cannot fail (it is
  a value as written) or had already given a result; otherwise as inconclusive,
  reason `error-beside-body`, never as "may error"
  (`WorldOutcome.errorBesideBody`). Reading it as the call with no result
  it is here would take a guess about the order of steps. The cost: that
  `f` is inconclusive, where a run-faithful reading would
  prove it; under `<succeeds>` it is "may fail" with `f[0]`, from the
  other worlds.
- Not fixed, from review round 2: a capture the program never binds. `exists
  c { f := (x: int)<succeeds> => { c = 0; 1 }; 0 }` reads "may get stuck"
  with `f[0]`. The example's run is stuck, since it calls `f` inside `all{
  … }`, where `c` is rigid as in the check; a call at top level, outside
  any search, binds `c` and returns. Proviso 2 reads captures as the
  program finally binds them, and a body that binds one itself is outside
  it. Inconclusive instead, as for an unknown the matches made?
- From the stage 2 review, not fixed: `x = (x,)` on a skolem splits "tuple
  of 1" to the budget (inconclusive) where the Machine is stuck at once
  (no occurs check, as in Essential Verse); and the grid can run a proved function that does not end
  into huge integers (`f[x * x]` recursion) before its step budget stops it.
- `finishByDeclaration` and arithmetic write the world holder in place
  before returning; safe because `peek` and the check ahead run on copies
  with holders of their own (tested), but fragile.
- The grid cannot hold a function whose own parameter has a function type
  to runs without arguments known to keep the type. Generate such functions
  from the type?
- (Decided: "Decision".) After the comparison: does the Machine mode replace
  verify's count diagnostics, with the analysis kept for shapes, heap effects
  and summaries? It replaced them, and later the analysis was taken out of
  verify altogether: no fallback, no summaries, no heap effects, no notes.

[repo]: https://github.com/augustss/verse-semantics
