# What must a verifier remember about repeated calls?

[Review 8](REVIEW-8.md) asks whether a checker can give the exact answer
for a body assuming only the contract of its recursive calls. Here is a
small case where it can, and a reason to keep more than counts.

## Run the same call twice

Suppose a function takes a number and returns **zero or one answer**.
The answer can be a number or a tuple. The function may also stop at the
current recursion limit. Consider two bodies, in pseudocode.

```text
A(x)                           B(x)
  require a number from f(x)     require a number from f(x)
  return f(x) + 1                return f(0) + 1
```

The requirement is a filter. If the call returns a tuple, the filter
gives no answer and the addition never runs. If we reach the addition
in A, we already know that `f(x)` returned a number. In this model `f`
is a function from inputs to ordered searches. Calling it again on the
same input gives the same search, including the same answer.

B can go wrong. Give it input 1 and a function that returns 1 at 1 and
the empty tuple at 0. The first call passes the filter. Incrementing the
tuple from the second call faults. Both calls respected their contract.

The [checked examples](Review8Checks.v) use the existing language.

```coq
Definition guardedUse e := LetIn (Then Self FilterNum) (Then e Inc).
Definition atZero := Then (Lit (Num 0)) Self.
```

| Body                                           | `openCheck 0` | Reason                                    |
| ---------------------------------------------- | ------------- | ----------------------------------------- |
| `guardedUse Self`                              | `Some true`   | Both calls use the entry value.           |
| `guardedUse (LetIn Input (Then (Var 0) Self))` | `Some true`   | A local binding preserves that identity.  |
| `guardedUse atZero`                            | `Some false`  | The function above witnesses a violation. |

There is a precise obstruction here. At **each** numeric input the set of
possible searches from `Self` across all legal functions equals the set
from `atZero`. A constant function can reproduce any one of them.
Hence any summary determined solely by these sets gives the same summary
for the two second calls. No decision based solely on that summary can
get both answers right (`independent_observations_insufficient`). Even
keeping the full set of possible traces separately for each call loses
the relationship.

## One analysis, three uses

[Relational.v](Relational.v) keeps a shared table for the duration of the
body. It tracks two arguments, the entry value and one chosen literal.
The 0 in `openCheck 0` selects the literal. The theorem works for any
natural number. Local variables and successful filters pass identities
along with values.

For each argument there are six possible observations. A call returns
nothing, a number, or a tuple. Each of those prefixes can end in
exhaustion or a depth limit. The analysis tries all 36 pairs. It uses
the **same pair** in both arms of a choice and in every continuation.
The table covers every legal function. Conversely every pair can occur
at input one greater than the chosen literal, where the two arguments
are distinct. That last fact is what makes a negative answer meaningful.

Each construct combines ordered sequences of answer tags. Their ends
distinguish exhaustion, a depth limit, a fault and a loss of static
information. This lets `One` take a known first answer even when the tail
is unknown. `AssertOne` must check the tail. A filter can discard an
answer, but it cannot discard an earlier fault.

### 1. Is the body safe under the call contract?

`open_exact` proves the following for numeric inputs, no fixed arguments,
and the contract `(Any, optional)` on both calls and results.

- `Some true` guarantees that every legal implementation of the calls
  yields a body with no demanded fault and at most one answer.
- `Some false` guarantees a legal implementation and an input that violate
  the contract. `open_counterexample` constructs the implementation from
  two replies. A violation can be a fault or a second answer.
- `None` leaves the question open. A known violation takes precedence
  over an inconclusive table entry.

Closing the recursion changes the question. A positive result guarantees
safety at every unfolding depth (`closed_safe`). A negative result can
arise from an implementation the closed program never uses. In fact,
**both A and B, tied to themselves, produce only `Cut` at every depth**.
Neither gets past the first call (`closed_guarded_cut`). The contract
detects a real danger in substituting a different legal function for B's
calls. It says nothing about whether either program will make progress.

### 2. What happened to the earlier counts?

[Projections.v](Projections.v) proves that forgetting identity and order
recovers the earlier [profile](ShapeCounts.v) on its entire supported
fragment, including local contexts and both input kinds
(`profile_projection`). For the numeric input and optional output
contract, the two verdicts coincide on that fragment
(`verdict_projection`). The ordered analysis can additionally handle
`One`. Swapping a number and tuple at the front of a choice keeps the
counts but changes whether incrementing the first answer is safe.

### 3. Will a repeating stream produce answers?

[Batches.v](Batches.v) asks the same analysis what the left arm of
`Or g Self` produces if every call immediately reaches the depth limit.
If `batchSize Number g` reports `Batch m`, the arm has finished with
exactly `m` numeric answers. More recursion cannot change a finished
search. So at depth `k` the stream safely gives exactly `k * m` answers
(`repeated_size`). A positive batch guarantees progress. An empty batch
gives zero answers at every depth.

Both spellings of the distributed filter in the review give `Batch 1`.
So do all eight sample guards and `One (Or Input Self)`. The latter
finishes because `One` never demands the call. For `Or Input Self` itself
as a guard, `NoBatch` means it failed to finish a safe batch with calls
cut off. This test alone cannot decide general productivity.
`Undetermined` means the analysis ran out of information.

## Where surprises remain

The laws for identities, associativity and distribution are proved on
the ordered operations. In particular, pushing a continuation through
a choice preserves both the safety verdict and the batch result, even
when either is inconclusive. Arbitrary equality of executions is stronger.

- Arithmetic on known constants now preserves the exact value
  (`computed_constant`). The unsplit entry value still loses identity
  under addition of zero (`origin_loss`). Changing the key can gain
  or lose a decision. Any two definite decisions agree (`key_agreement`).
- `Each`, `TupleCases` and numeric cases on a number of unknown magnitude
  produce unknown effects. An unreachable operation makes no demand,
  including a lookup of an unbound variable. A whole-program scope
  policy would be a separate language decision.
- Ordered sequences can grow exponentially with nested choices.
  The two-key table is a bounded experiment. Expanding it by enumeration
  adds a factor of six per independent argument under this contract.

The older judgments remain available for comparison. The experiment gives
a criterion for consolidation. Preserve shared call identity until the
consumer has used it, prove which observations can be forgotten, and
report loss of precision separately from a demonstrated violation.
The [size split experiment](RANKED-CALLS.md) checks what happens when
two arguments coincide only on one branch.

## Other Review 8 questions

[Review8Checks.v](Review8Checks.v) also resolves several questions about
the earlier analyses independently of the new experiment.

- On the specific form `Or g Self`, the old `productiveIn` implies
  `repeatable`. The converse fails even for `Then Input Input` as the
  guard. Whenever `repeatable` succeeds, depth equal to the declared
  lower bound suffices to reach it. Replacing only its lower-bound test
  still leaves a shape rejection on `Or Input (Fail Tuple)`.
- The review's `blocked` example yields only `Cut` at **every** positive
  numeric input and depth, including depth zero.
- `fixed_exact` extends the earlier profile check to fixed arguments of
  shape `Any` by considering both kinds independently in each slot.
  On the supported fragment, a successful `countAt` at even one rank
  suffices for that check (`one_rank_suffices`).
