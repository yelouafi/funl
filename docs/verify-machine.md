# Verify as a mode of the Machine

Status: stage 1 built (skolems and worlds); stages 2 to 4 are a plan. `infer`
is still the verifier the UI shows; the mode is reached through
`src/verify.ts` and tests only. This note builds design C of
[domains.md](domains.md) ("verify as a Machine mode"), which that plan kept
as a reference. "As built" below says where the code is and where it left
the design.

## The gap

Today's verify (`src/infer.ts`) is an abstract interpretation: where two paths
meet it joins them, so it cannot count across alternatives.

```
h := (x: int)<succeeds> => one{ (x > 5; 1) | (x <= 5; 2) }     # always one result; flagged today
```

Proving it takes a case split on `x > 5`. The authors' verifier splits; ours
joins. The decision (the user's) is to build the splitting verifier on the
real Machine and keep the analysis beside it.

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
- A call to a function with a declared range does not run its body: the
  result is `z = range[sk]` for a fresh skolem, placed at the top of the
  verify, outside every check, so a copy where the range rejects `sk`
  vanishes (`Skolemise`, 1772-1785). `<decides>` forks a failing copy as well.
  A function without a range is inlined; a recursive one never ends.
- A skolem applied as a function gives a fresh skolem (`VSkolApply`).

## Decisions

**Soundness statement.** Unchanged from domains.md: no diagnostic means every
finished run on an argument of the domain gives a count the effect allows.
"Proved" is modular: it assumes the declared effect and range of each opaque
callee, which that callee's own verify checks. Results are proved, may
violate, may get stuck, or unknown.

**A skolem is a value, not a variable.** `Value` gains
`{ kind: "skolem", id, offset }`: an unknown constant, plus a literal offset
when it is an integer (the solver's `Term`). It is ground: it binds a logic
variable like any value, it crosses search boundaries without a proxy, and
nothing binds it. What is known about it is not in the value but in the world.

**A world.** A world is one copy of a verification: a path condition and the
whole machine state under it. The path condition is

- `facts`: a zone over int skolems (`src/solver.ts`, unchanged);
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
true })`; a normal run is unchanged), evaluating a function term with a
declared count effect also starts a search of a new kind, `verify`, for the
closure just made, as MFUN sequences `verify{}` before the lambda. Its body
is the authors': the parameter matched against a fresh skolem, the domain
statements, then `check<fx>` over the rest of the body (which ends with the
range's match, so a range needs no obligation of its own). Captures are rigid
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

| Operation                                | Question                                                                                    |
| ---------------------------------------- | ------------------------------------------------------------------------------------------- |
| `a < b` and the other comparisons        | each operand's kind is int (else blocked, as now), then the comparison                      |
| `sk + k`, `sk - k`                       | kind int; the result is the skolem with a new offset                                        |
| other arithmetic on skolems              | kind int; the result is a fresh int skolem, with the bounds the operands' bounds give       |
| equation with an integer or a skolem     | kind, then `=`                                                                              |
| equation with an n-tuple                 | "is an n-tuple": yes gives it a structure of fresh skolems, then items are matched as usual |
| `int[sk]`, `tuple[sk]`                   | kind                                                                                        |
| `t[sk]`, t a known tuple                 | `sk = 0`, then `sk = 1`, …; none holds: out of bounds, it fails                             |
| a skolem callee at a contract's call     | none: assumed a function with the type's effect (stage 2)                                   |
| anything else on a skolem (`sk[i]`, ref) | not modelled: the verification is unknown                                                   |

A comparison on an unbound variable still waits; binding it to a skolem wakes
it (row `unbound`).

**Obligations.** When no world is running, per world: it failed before the
check (not a call) or its check passed: fine. Its check saw a wrong count, or
a check inside broke: may violate, with the same messages as today. It is
stuck: may get stuck. The path condition is the counterexample. Culprits are
the sources of the failing steps of the check's branches (or of the branches
that succeeded, for "several results").

**Stuck worlds are reported, as a verdict of their own** (decided). The
authors reject on a stuck copy; today funl is silent (rows T44, Rec2). A
stuck world mirrors real runs, so it is reported as "may get stuck", apart
from "may violate". One exception, ours: a world stuck while one of the
parameter's matches still waits is not a call, as a world that fails there is
not. `x: nat` with `nat := (n => { n >= 0; n })` waits forever on a tuple;
that is the type's doing, and is given as a note on the report, not a
finding.

**Calls.**

| Callee                                                    | Inside a verify                                                                                                                                       |
| --------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------- |
| declared range                                            | opaque, as the authors'                                                                                                                               |
| contract wrapper around a skolem function                 | opaque, by the type's effect and range                                                                                                                |
| no range, not already being run in this world             | inlined, as the authors'                                                                                                                              |
| no range, already being run (recursion), ground argument  | summarized: the declared effect if it has one (induction), else the analysis's count; the result is a fresh skolem with the analysis's inferred shape |
| recursion with an argument that is not ground, no summary | inlined until the budget: unknown                                                                                                                     |

An opaque call runs the parameter's match and the domain statements for real
(so a call outside the domain is still found), then, per effect, returns
(`<succeeds>`), fails (`<fails>`), or splits the world on an oracle
(`<decides>`). A returning call's result is the range applied to a fresh
skolem, run in an `assume` search: a world where the range rejects the skolem
is discharged, not failed. Running the range, rather than assuming "the result
is in t", keeps the traps closed with no identity probe (range-shift,
range-captured, range-dispatch). A range with several results or a heap
effect: unknown.

Recursion is detected as it happens: work carries the chain of function
bodies it runs inside, and a call to one of them is a recursive call.

**funl's addition.** A recursive function with no range does not loop the
verifier: `infer.ts` exposes a summary per function (range shape and count,
for a ground argument of any shape), and the recursive call is assumed to
have it. The fixpoint supplies the invariant; the Machine checks with it.
Only shapes cross: numeric invariants still need a declared range.

**Budgets.** Per verification: machine steps, worlds, and the assumptions on
one path. Per program: steps over all verifications. Running out gives
unknown for that function, never a verdict, and falls back to the analysis's
verdict in the UI, marked as such.

**Selection.** `src/verify.ts` runs the mode and returns one report per
declared function. `infer()` is unchanged and remains the default until the
three-way comparison; the table records both verdicts and the authors'.

**Modular "proved"** (decided). A caller passes relative to its callee's
declared range, as the authors', even when the callee's own verify fails;
the callee is the one reported.

**Functions made inside a verify are not verified there** (decided), as the
authors'. Each closure the program's own run makes of a declared function is
verified, and a function's report joins them.

**Discharged copies are a trace message in stage 1** (decided). Asking first
means an implied comparison never forks: its step reads "holds under the
assumptions". A copy is only discharged after a split when the solver's
`assume` finds what its `ask` did not.

**Replay is the oracle** (decided). Every finished world yields a witness, an
argument its path condition allows (`witness` in `src/world.ts`); the
ordinary Machine run on it must end as the world says (`src/verify.replay.ts`).
The tests replay every world of every program they verify.

## As built (stage 1)

| File                         | What                                                                                                                                                                                       |
| ---------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `src/world.ts`               | `World` (facts, each skolem's kinds, items and excluded lengths, the path condition as text), `Question`, `ask`, `assume`, `resolveSkolem`, `witness`                                      |
| `src/runtime.ts`             | the `skolem` value, the `verify` search kind and operation, the `assume` and `unmodelled` transitions                                                                                      |
| `src/store.ts`               | `Store.world`, a holder shared by the stores of one world; `dereference` resolves a skolem through it                                                                                      |
| `src/ast.ts`                 | `checkedBody`: the body as `matches; check<fx>{ rest }`, with the names the matches do not mention declared inside the check                                                               |
| `src/unification.ts`         | `unifySkolem`                                                                                                                                                                              |
| `src/evaluator.ts`           | `executeOnSkolems`, `selectBySkolem`, the type checks, `withVerifications` (a declared function made outside a verify starts one), references as `unmodelled`                              |
| `src/machine.ts`             | the `verify` search, `actOnRequest` (the world split), `abandon`, `enforceLimits`, `verifiedInto`, `Machine.verifications()`; `new Machine(program, { verify: limits })` turns the mode on |
| `src/verify.ts`              | `verify(program)`: runs the mode and reads worlds as `proved`, `violated`, `stuck` or `unknown`, with findings worded as `infer`'s diagnostics, each with a path condition and a witness   |
| `src/verify.replay.ts`       | the replay oracle                                                                                                                                                                          |
| `src/verify.machine.test.ts` | the mode's own tests                                                                                                                                                                       |
| `src/verify.table.test.ts`   | a `machine` column, replay of every row, and the list of rows where the two verifiers differ                                                                                               |

How a request reaches its world: the step that cannot answer returns
`assume` (or `unmodelled`) and is recorded as an event of kind `assume`
carrying a `WorldRequest`; each search around it passes the request up on its
own event; the branch of the `verify` search acts on it. The task that asked
is left untouched and runs again.

Where the code left the design:

- Every operation outside the table above is `unmodelled`, including any call
  whose callee is a skolem and every reference operation: the world is
  abandoned and the verdict is unknown.
- All calls are inlined, declared range or not. Recursion ends on the budget
  of assumptions (32 on a path), as unknown. The machine's own nesting limit,
  met inside a world, is unknown too, not a broken check.
- A sum or product of two skolems is a fresh integer skolem with no facts.
  A violation through one is still reported as "may fail" (row mult), as the
  analysis does; such a world has no witness.
- A fork of the program copies its verifications; a copy that found the same
  is reported once.
- A stuck world keeps its verify task waiting, so in verify mode the
  program's own branch ends stuck where an ordinary run succeeds. Its
  answers are the same. This matters once the UI shows the mode.

Table, stage 1: 7 rows differ from the analysis, all as planned (T4, T44,
Rec2 stuck; one-cover, exclusive, unbound, call-result pass). 11 rows are
unknown: recursion (Rec1, Rec3, down, down-equal, down-gt, range-down,
range-sum), a function argument (HO1, HO14-arg), references (ref-write,
ref-read). The other 47 agree. No replay mismatch.

For stage 2, not foreseen by the design:

- A closure value does not know its function term, so a call cannot see a
  declared range or effect: the value needs its `Lambda`.
- Recursion detection needs the chain of bodies on tasks; the machine has no
  call stack, only frame labels.
- `infer` keeps no signature for a function the main run never calls (verify
  there swaps the signature map out): the summary needs a new query.
- An opaque call's result is a skolem no argument determines, so its worlds
  have no witness and replay does not cover them. They need another oracle,
  such as bounded runs over a grid of arguments.
- There is no budget over all the verifications of a program, only the run's
  steps.

## Departures from the authors

- Ask before forking: an entailed comparison does not fork, so a discharged
  copy is a message, not a branch. Verdicts are the same.
- Verify is opt-in (a mode), and only for functions with a declared count
  effect; theirs runs with the program.
- Rangeless recursion is summarized from the analysis instead of diverging.
- Offsets and disequality sharpening come from our solver (rows offset, nat,
  down-equal, which their rewriter rejects).
- Budgets and "unknown"; theirs times out.
- A stuck world is its own verdict, not a rejection like any other; one stuck
  in the parameter's matches is only a note.
- References: see below. They have none.

## Heap effects

Stage 1 and 2: any reference operation inside a verify makes it unknown, and
the analysis's verdict stands (heap effects, rows ref-write, ref-read).
Proposed later, if wanted: references allocated in the world are exact (its
heap is the branch's); a read of an older reference gives a fresh skolem; a
write to one is recorded; worlds never hand their heap to each other; the
recorded operations are checked against `<reads>`, `<writes>`,
`<allocates>`.

## Risks

- **A symbolic step that disagrees with the concrete Machine.** Every place
  that inspects a value's kind must handle a skolem; `Value` is a
  discriminated union, so the compiler lists them. Oracle: replay. For each
  finished world, take an integer witness of its path condition, run the
  ordinary Machine on it, and require the same outcome.
- **Assumption forks in the wrong place** (in the search, not the world).
  Rows T16, one-cover, all-escape and compound-else each fail if this is
  wrong.
- **Path explosion.** Bounded by the world budget; asking first and
  summarizing recursion keep the count small. A tuple index by a skolem costs
  one world per item.
- **Induction or circularity.** A recursive call assumes the declared effect:
  induction over finished runs, as today and as the authors' Rec0a. The shape
  comes from the analysis, proved separately by its fixpoint, so nothing
  assumes what it is proving. A summary applies to ground arguments only.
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
2. **Calls.** Opaque calls, summaries for rangeless recursion, contracts.
   Rows Rec1, Rec3, down, down-equal, down-gt, down-not, range-down,
   call-range, range-shift, range-captured, range-dispatch, HO1, HO2,
   HO13-arg, HO14-arg, HO15-arg; a new row for mutual recursion (a false "may
   error" today). range-sum and mult pass only if sums and products get
   bounds from their operands; otherwise they stay conservative.
3. **Comparison, then UI.** Three verdicts per row (analysis, Machine mode,
   the authors' tester) over the whole table, each difference explained.
   Then: stepping a verification in the debugger, with path conditions and
   discharged copies; guide Part III; docs.
4. **Optional: references** as above.

## Stop lines

- No join inside a body, no SMT, no invariant inference beyond the analysis's
  shapes.
- Functions made inside a verify are not verified there (as the authors');
  the analysis's verdict stands for them.
- Each closure made outside a verify is verified; nothing bounds how many but
  the run's steps.
- Unknown-length tuples, skolem references and function equality on skolems
  are unknown, not modelled.

## Open questions

- A world stuck in the parameter's matches is a note, not a finding (as
  built). The authors would reject it. Keep?
- Should a discharged copy appear as a pruned branch in the tree, for
  teaching, although no state is copied for it? (Stage 3.)
- A violation on a path through an unmodelled product (`x * y`) may be
  infeasible: it is reported as may violate today, like the analysis. Or
  unknown?
- After the comparison: does the Machine mode replace verify's count
  diagnostics, with the analysis kept for shapes, heap effects and summaries?

[repo]: https://github.com/augustss/verse-semantics
