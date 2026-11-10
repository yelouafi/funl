# Step 6 plan: facts on paths (layer d)

Status: plan, not started. This note records the decisions taken before any
code, so each later step can be checked against them.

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
  returns a fresh skolem assumed to satisfy the range (`Skolemise`, 1772-1785),
  and its own verify checks its body. A function without a range is inlined.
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

| Design                                     | Idea                                                                  | Verdict                                                                                  |
| ------------------------------------------ | --------------------------------------------------------------------- | ---------------------------------------------------------------------------------------- |
| A. Facts in `infer.ts`                     | Each path carries facts; a comparison asks the solver what they imply | Chosen                                                                                   |
| B. A separate symbolic executor            | A new checker for first-order int programs                            | Rejected: it avoids logic variables, choice and references, so integration stays unknown |
| C. Verify as a Machine mode (the authors') | Run the interpreter on skolems, forking on each comparison            | Kept as the reference design that the explainer walks through, not built                 |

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
offsets. Anything else is unknown and falls back to today's answer. No SMT,
no invariant inference.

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
  Their tester is not built here; their table is read as data.

## Route

1. An explainer, tracing about eight of the authors' tests by hand (T16,
   T39, T43/T44, T49/T50, Rec1, Rec0a, Guard10/11/11b, HO13).
2. A verdict table: program, expected verdict, step 4's verdict, and the
   mechanism needed (shape, equality, difference, contract). Rows step 4
   already gets right are not step 6 work.
3. The solver as a pure module with `entails` and `unsat`, property-tested
   against brute force.
4. **6a:** facts at comparisons, equations, `if` and sequences, shown in the
   Core view.
5. **6b:** domain facts at verify entry (`x: nat`), and domain checks at
   calls.
6. Step 5 (side effects), so that "the callee touches no state" is checked
   rather than assumed before calls are summarized.
7. **6c:** declared ranges on definitions as call summaries, which gives
   recursion.

Each of 4–7 gets a design discussion and its own verdict rows.

[repo]: https://github.com/augustss/verse-semantics
