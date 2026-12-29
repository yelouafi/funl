# What changes when two calls agree only at one size?

Consider this recursive definition on natural numbers.

```text
f(0)     = 0
f(n + 1) = require a number from f(n)
           return f(0) + 1
```

The requirement is a filter. If the answer is a tuple the branch fails
normally. Adding one to a tuple would be a fault. The body is
[`probe`](RankedChecks.v) in the existing checked core.

At input 1, the first call and the second call both ask for `f(0)`.
If the filter passed, the addition is safe. At input 2, the first call
asks for `f(1)`. Learning its result tells us nothing about `f(0)`
**from the call contract alone**.

| Input       | Assuming only a numeric argument and zero or one answer of either kind | Using the definition above |
| ----------- | ---------------------------------------------------------------------- | -------------------------- |
| 0           | Safe                                                                   | Returns 0                  |
| 1           | Safe, both calls agree                                                 | Returns 1                  |
| 2 and above | A legal function can break the addition                                | Returns 1                  |

Both columns are proved for all inputs. For the middle column, a
function returning a tuple at zero and a number everywhere else witnesses
every violation. For the right column, the actual zero case rules out
that function. The recursive calls all finish and safely return numbers.

As a control, `broken` returns a tuple at zero, a number at one, and
uses the same filter and addition from two onward. This time the closed
program reaches `Wrong` at every input of at least two once the depth
exceeds the input. The fault at two propagates through the filter at
three. See `probe_boundary`, `probe_closed` and `broken_fault` in
[RankedChecks.v](RankedChecks.v).

## What the analysis keeps

[Relational.v](Relational.v) already tracked answer order, ordinary
failure, faults, and the origin of repeated calls. A known numeric input
now uses the same representation as a numeric literal. Arithmetic on
known numbers preserves the exact result. A numeric case on zero selects
the zero arm. On a successor it passes the predecessor to the other arm.
The syntax of the argument plays no role in the lookup.

[RankedCalls.v](RankedCalls.v) gives the same analysis two sources of
information about a call.

- **Open body.** `openAt keys e n` checks input `n` against every legal
  implementation of the optional call contract. The selected numbers
  have a shared table of possible replies. If two keys coincide they
  have one reply. Untracked calls give an unknown effect. `Some true`
  certifies the contract. `Some false` has a legal counterexample at
  this very input. `None` leaves the question open. Selecting a different
  list cannot reverse a definite decision (`openAt_exact`, `openAt_witness`,
  `keys_agree`). The number of assignments grows as six to the length
  of the key list, so this is a small reference procedure.
- **Closed definition.** `ranked e n` computes rows in increasing numeric
  order. Row `n` can use all earlier rows. A call on anything else gives
  an unknown effect. A consumer can discard the unknown tail, as in
  `One (Or Input Self)`. No table of arbitrary implementations is needed.
  The result models the original evaluator at every depth greater than
  `n` (`ranked_sound`).

An effect can contain many answers. The optional contract applies only
to the open question above. The closed analysis reuses the earlier
[stream measurement](Batches.v). If `countRow u e n` reports `Batch m`,
all depths are safe at shape `u`, no depth exceeds `m` answers, and
every exhausted run has exactly `m` answers. Depth `n + 1` suffices for
exhaustion (`ranked_total`). These are observations of `Core.evalIn`.
The analysis does not validate the static annotations attached to
`Cases` or impose a whole-body scope check.

## Unbounded inputs

A computed row establishes a fact at one input. To cover all inputs,
`solve_rows` lets us propose a formula and prove that applying the body
to that formula at smaller arguments reproduces it at the current argument.
Induction then establishes the formula for every input.

For example, a countdown emits the current number and continues on its
predecessor, ending by emitting zero. The proved formula gives the whole
ordered list of answers from `n` down to `0`. Its count is exactly
`n + 1` (`countdown_rows`, `countdown_total`). The formula and its proof
were supplied in Coq. The executable analysis alone does not infer a
general recurrence solution. It can also materialize large answer lists.

## Exactly where precision runs out

[RankBoundary.v](RankBoundary.v) gives an independent description using
the evaluator. For this comparison, stop at a call unless its argument
is a **strictly smaller natural number** than the current invocation's
input. Use depth `n + 1`, which allows every strictly descending chain
from `n`. The comparison leaves the original evaluator unchanged.

For a numeric input, no fixed arguments, and any body without `Each`
or `TupleCases`, the entire ranked result equals this reference search
with tuple contents erased and a cutoff marked unknown (`ranked_exact`).
This includes nested cases, locals, assertions, collection and choice.
For output shape `Any` the consequences are exact (`countRow_exact`,
`unknown_iff_cut`).

| Where the reference search ends              | Count result   |
| -------------------------------------------- | -------------- |
| Exhaustion after m answers                   | `Batch m`      |
| A demanded fault                             | `NoBatch`      |
| A demanded call outside the decreasing order | `Undetermined` |

A narrower output shape can already be disproved by an answer before
a cutoff. The theorem concerns the closed rows. In the open analysis,
an arbitrary call can also return a number of unknown magnitude.

## A surprise that remains

Consider two definitions. Both return zero except at input 1, where the
first calls itself on 0 and the second calls itself on 2. **Their closed
runs are identical at every input and depth.** Both calls immediately
return zero if enough depth is available. Yet at 1 the first definition
gets `Batch 1` and the second gets `Undetermined`. Only the first call
goes down in the chosen order (`equal_runs_different_precision`).

This puts a limit on the coherence claim. Two definite counts agree when
the original runs agree at depth `n + 1` (`countRow_coherent`). The
algebraic laws such as distribution through choice preserve even unknown
results (`ranked_congruent`, `openAt_congruent`). Arbitrary equality of
closed runs can still cross the documented boundary.

The next design question is whether to let a programmer supply a different
well-founded order and check it. For the two definitions above, putting
both 0 and 2 before 1 would suffice. This would change the available
proof of progress without adding rules for particular spellings.
