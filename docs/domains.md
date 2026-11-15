# Step 6 plan: facts on paths (layer d)

Status: built (6a to 6c), then superseded as the verifier. Design A below,
facts inside the analysis, is what `src/infer.ts` does. Design C, verify as
a Machine mode, was built after it ([verify-machine.md](verify-machine.md))
and now gives every verdict the product shows. The analysis feeds none of
them: it is no fallback, supplies no summaries, and checks no heap effect
for verify (verify-machine.md, "Decision"); it stays a standalone analysis
of the Core, with signatures, shapes and counts. The rest of this note is kept as the history: the decisions taken before any
code for step 6, and the route as it was walked.

## The gap

Step 4's verify knows each value's shape (int, tuple, function) and counts
results. Comparisons carry no information, so this function gets a false
"may fail" on `x > 3`:

```
g := (x:int)<succeeds> => if (x > 5) then { x > 3; x } else 0
```

Step 6 adds _facts_: inside the `then`, `x > 5` holds, and it implies `x > 3`.

## What the authors do

The authors' rewriter ([augustss/verse-semantics][repo] @ `d0eabab`) verifies by
running the program on a skolem, an unknown constant:

- A comparison or equation on a skolem forks into two branches, one assuming
  it and one assuming its negation (`reduceVerifyOpGV`, `reduction/Red.hs`
  1862-1904; `reduceVarEq`, 1233-1238). Every branch must verify; a branch
  whose assumptions contradict each other is discharged (`VUnsat`, 1801).
- The solver (`Core/Solver.hs`) combines union-find over equalities, type
  predicates, and Bellman–Ford over difference constraints `a - b ≤ k`. It
  handles `x + k` and `x - k` for literal `k` only; nothing for `*` or `/`.
- A function with a declared range is opaque: a call to it inside a verify
  returns a fresh skolem assumed to satisfy the range (`Skolemise`, 1771-1789),
  and its own verify checks its body. A function without a range is inlined,
  and an ascription its value comes from is skolemised the same way.
  So recursion needs no invariant inference: the range is the invariant.
  Divergence is not checked (`f(n:int):int := f[n]` passes).
- `tests/verify.versetest` holds about 200 `pass`/`fail` verdicts. About ten
  involve arithmetic.

## Decisions

**Soundness statement.** No diagnostic means: for every ground argument in
the domain, every run that finishes gives a number of results the declared
effect allows. Missing a violation is a bug; a diagnostic on a correct
program is a loss of precision. Results are proved, may violate, or unknown
(a budget ran out), as today.

**Architecture: facts inside today's analysis.** Three designs were weighed:

| Design                                     | Idea                                                                  | Verdict                                                                                    |
| ------------------------------------------ | --------------------------------------------------------------------- | ------------------------------------------------------------------------------------------ |
| A. Facts in `infer.ts`                     | Each path carries facts; a comparison asks the solver what they imply | Chosen                                                                                     |
| B. A separate symbolic executor            | A new checker for first-order int programs                            | Rejected: it avoids logic variables, choice and references, so integration stays unknown   |
| C. Verify as a Machine mode (the authors') | Run the interpreter on skolems, forking on each comparison            | Kept then as the reference design; built since, see [verify-machine.md](verify-machine.md) |

With A, a comparison on known numbers asks the solver whether the facts
entail it (it succeeds), refute it (it fails) or neither (it decides, as
today). `if` passes the condition's facts to `then`, and the negation of a
single comparison to `else`. Where paths join, only common facts survive.
This is abstract interpretation over zones (difference-bound matrices). With
no facts it gives today's answer, so step 6 can only remove diagnostics. That
is a departure in mechanism from the authors, not in verdicts: a branch they
fork and discharge is one whose fact we keep.

**Which values carry facts.** Only ground symbolic integers: the skolem,
literals, and `+`/`-` by literals on them. A comparison with an unbound
operand may suspend, so it records nothing. Each reference read gives a fresh
value with no facts, so writes never invalidate a fact.

**Lifetime.** Facts are dropped at `all`, `for` and `one` boundaries and do
not cross calls, except a callee's declared domain at its verify entry. This
keeps the per-call-site fixpoint convergent.

**Stop line.** Equalities, plus difference constraints with literal
offsets, plus disequalities used to refute and to sharpen a bound they sit
on (`n ≥ 0, n ≠ 0` gives `n ≥ 1`, the shape of `fact`; the authors' solver
does not do this). Anything else is unknown and falls back to today's
answer. No SMT, no invariant inference.

**What joining gives up.** Joining facts where paths meet, rather than
forking as the authors do, cannot count across alternatives:
`one{ (x > 5; 1) | (x <= 5; 2) }` always succeeds, but proving it takes a
case split. Such rows stay conservative under the analysis (`one-cover`,
`exclusive` in the table). This is the gap design C was built to close:
the machine mode splits, and proves both.

**For 6a to settle.** A value the facts fix to a constant should be used as
that constant (`708 - z` with `z = 666`, row Dec8a). Call results cached
under facts must not be reused without them (`callCache` keys), the likeliest
soundness bug in the integration. A dead path (unsat) contributes nothing
to a join.

## Oracles

- The Machine: `src/infer.soundness.test.ts` runs random programs and
  functions through it and checks that every accepted function keeps its
  effect.
- Monotonic refinement: step 6 may remove step 4's diagnostics, never add
  one.
- Bounded exhaustive runs: for each accepted function, run the Machine on
  every int argument in a small range.
- The solver alone, checked against brute-force enumeration over small int
  ranges.
- The authors' verdicts, translated by hand where funl has the features.
  Their tester builds in Docker (`haskell:9.10`, `cabal build exe:tester`)
  and runs both their table and ours written in Verse. Their file's
  expectations and their rewriter's results differ on 27 of 204 tests, so
  each row records what the rewriter does.

## Route

1. ✅ An explainer, [verify-explained.md](verify-explained.md), tracing
   about eight of the authors' tests by hand (T16, T39, T43/T44, T49/T50,
   Rec1, Rec0a, Guard10/11/11b, HO13).
2. ✅ A verdict table, `src/verify.table.test.ts`: 55 small functions, 22
   translated from the authors' tests and 33 of ours, each with the verdict
   verify should reach, its verdict today, the authors' rewriter's verdict,
   and what closes the gap. The Machine confirms every expected verdict on
   concrete arguments; a function that breaks its effect must fail today,
   for a recorded reason. Five rows are traps for unsound facts (a compound
   condition's `else`, facts escaping `all`, a write after a fact, a
   comparison on an unbound variable, overlapping alternatives). The gap
   today:

   | Needs                                   | Rows                                          |
   | --------------------------------------- | --------------------------------------------- |
   | a range on the callee (6c)              | call-result                                   |
   | beyond the plan (may stay conservative) | one-cover, exclusive, unbound, ref-read, mult |
   | a decision on stuck runs                | T44, Rec2 (silent today; T4 is reported)      |

   6a closed the facts-on-a-path rows (implied, else, offset, minus, equal,
   sequence, two-vars, alias, disequal, tuple, choice-in, join), and two more
   traps guard it (else-equal, join-identity): 57 rows in all.
   Before 6a, 26 rows were right. The authors' rewriter rejects
   `offset`, `nat` and `down-equal` from ours: the first two from an
   overflow in its solver (it accepts `x - 1 < x`; see verify-machine.md,
   the note under "Three-way comparison"), the last needs sharpening.

3. ✅ The solver, `src/solver.ts`: facts `x + k ≤ y + k'`, `<`, `=` as a
   closed difference-bound matrix, `≠` used to refute and to sharpen, with
   `assume`, `entails`, `ask`, `join`, `forget`, `equals`, and a cap of
   32 variables past which facts are dropped. `src/solver.test.ts` checks it
   against brute force over a box of integers proven large enough: exact for
   difference constraints, sound with disequalities, and a join that
   entails exactly what both paths do. Planted bugs are caught.
4. ✅ **6a:** facts at comparisons, equations, `if` and sequences, known
   indexes and joined values, used in the whole inference and shown in the
   Core view. Facts travel with each path's store; integers carry numbers
   tagged with the call analysis they belong to, so neither facts nor
   constants specialize a body shared by a call key. Twelve rows of the
   table now verify; `src/infer.soundness.test.ts` adds a fuzzer of integer
   functions run on an argument grid.
   Review findings fixed with it: a cell a branch copied but did not change
   keeps its number at the join (without this, facts died after any `if`);
   when facts reach 32 symbols, ones no cell holds are forgotten first; the
   frame check has a test (a capture's constant meeting the call cache).
5. ✅ **6b:** domain facts at verify entry (`x: nat`), and domain checks at
   calls. A type check (`x: t`, `:t`, marked at parse time) runs the type's
   body in the caller's frame and facts, uncached, so what its checks learn
   is a fact there; a type that recurses is an ordinary call. A call to a
   function with a declared effect, with a ground argument and settled
   captures, is summarized once verify proved the effect (or by induction
   in its own verify): its domain statements run under the caller's facts,
   times the declared effect, met with the analysis of the body. Fixed with
   it: a statement that may fail before one with no finished run gives
   0 results, not "no result" (`f(-1)` failing its domain was lost).
   From its review: a declared type with an argument that is not ground
   stays an ordinary call, so its call-site check still applies; and a
   deferred closure is verified as soon as an equation binds what it waits
   for, on the store it was made in, so `dec := … dec(n - 1) …; dec(2)`
   takes the proved summary. Known limit: mutual recursion (`ev` calling
   `od` calling `ev`) is not assumed as a cycle, so it still gets a false
   "may error".
   Nine table rows now verify (T50, Dec8a, Fin2b, nat, nat-ge, call, down,
   down-gt, down-equal); a trap row and a test keep an unproved effect from
   being a summary.
6. ✅ Step 5 (side effects): heap effects are declared and checked (since
   removed from verify: parsed, not checked; see the
   roadmap and the README). A summarized call is still followed into its
   body, so its writes are in the heap whatever it declares; an unknown
   function's writes are covered by the whole-program heap, so verify no
   longer needs "touches no state" as an assumption for its counts.
7. ✅ **6c:** declared ranges, in Verse's definition form `f(p)<fx>: t := e`.
   The body ends `q := e; t[q]`, so a result outside the range fails the
   call, and every call that returns satisfies it. A caller therefore
   assumes it without a proof: after following the body as before, the
   parameter's matches and the range's check run again in the caller's
   frame on fresh numbers for the result, and their facts stay when the
   range gives back what it checked (a range that changes its value tells
   the caller nothing; applying it to its own output was unsound). Whether
   it does is tried first, with nothing left behind, on a fresh input of any
   shape: the range must return a value with that input's number, so one
   that returns what it captured or branches on its input's shape is not
   taken for an identity (traps range-captured and range-dispatch). t may
   mention the parameters, which closes call-result's gap when the callee
   declares `((r: any) => { r > n; r })`, and the recursive call inside a verify
   gets its invariant the same way. Rows range-down, call-range, range-bad,
   range-shift (a trap: a range that changes its value) and range-sum (a sum,
   beyond difference constraints). The authors' rewriter rejects range-down
   (the sharpening down-equal needs) and call-range.
   Known limit, older than 6c: a type whose body keeps a var of its
   argument (`var t := n; set t = t + 1`) may fail where it is inlined in
   the checked part of a body, as the var's content is only known by shape.

Each of 4–7 gets a design discussion and its own verdict rows.

8. ✅ Design C: verify as a mode of the Machine, with skolems, worlds and
   calls taken by declaration, and this analysis supplying the kinds of a
   recursive result where no range is declared. The table has 68 rows and
   three measured columns. See [verify-machine.md](verify-machine.md).
   Since then the analysis supplies nothing to verify: a recursive call
   with no declared range makes the verdict inconclusive, and heap effects are
   parsed, not checked.

**Open for 6b** (from the 6a review). A callee sees no number from outside
and no facts cross a call, yet `x: nat` is a call to `nat`, so domain facts
need both directions designed first: importing a caller's value as a local
symbol, and exporting a callee's exit facts about imported symbols back.
Checking a call under facts conflicts with the call cache, keyed by shapes:
either take a declared function's verified effect as its summary and analyze
only the domain under the caller's facts (closer to the authors), or put the
imported facts in the key. Exported facts around a recursive fixpoint need
widening, or come only from calls that do not recurse. The facts text shows
a parameter `x'` as `x`, which is wrong once a type changes its argument
(`x: bump`) and import makes such a fact reachable.

[repo]: https://github.com/augustss/verse-semantics
