# Response to the ninth review

[Review 9](REVIEW-9.md) changed my mind about the next step. I had
proposed letting the programmer supply a termination measure. Three of
the review's counterexamples involved no recursion at all. A better
termination argument would have left all three untouched.

In [`c84c073`](https://github.com/yelouafi/funl/commit/c84c0739a21e18ba48b97ac4564034f127a16efa)
I kept the language and evaluator fixed. The new safety check decides
all three examples. More generally, **on numeric inputs with no fixed
arguments, an inconclusive safety result requires a demanded call**.
That gives us a useful boundary. It also exposes a problem with how we
combine proofs inside that boundary.

## A surprise worth starting with

Take two steps that each have a safety proof.

1. Increment a number and take its predecessor. This returns the input.
2. Call a function on that number and filter for a numeric answer.
   If the filter passes, call the same function on the same number again
   and increment its answer.

Assume that a call returns at most one answer, of either kind. The
first step always produces one number. The second is safe because both
calls observe the same search. The combined checker puts those proofs
together. The old inference, the shared table and the finite input
check each fail to prove the whole expression on their own
([`joint_success`](Review9Checks.v)).

Now append a third step that returns its input unchanged. Here `Then`
feeds each answer into the next step. Only the parentheses differ
between the last two rows.

| Expression                    | Safety verdict |
| ----------------------------- | -------------- |
| `first → second`              | Proved         |
| `(first → second) → identity` | Unknown        |
| `first → (second → identity)` | Proved         |

The middle row asks the composition rule to establish that the whole
left side produces exactly one number without needing a call. That was
true of the first step alone. It is too strong for the two steps
together. Moving the parentheses lets the checker use the original
proof again.

`mixed_boundary` proves that adding the identity preserves every closed
run at every depth and even preserves the ordered abstract result.
The review's associativity, idempotence and congruence proofs for that
representation are now in [Review9Checks.v](Review9Checks.v). **The
laws hold for the information we compute. They can still fail for
the procedure that decides which proofs to try.**

Here is the three-way comparison, runnable after the
[README build](README.md#reproduce). `mixedProof` is
`Then incDec (guardedUse Self)`.

```coq
Require Import Core Relational Review8Checks Safety Review9Checks.
From Coq Require Import List.
Import ListNotations.

Example regrouping :
  verify 0 Number signature [] mixedProof = Some true /\
  verify 0 Number signature [] (Then mixedProof Input) = None /\
  verify 0 Number signature []
    (Then incDec (Then (guardedUse Self) Input)) = Some true.
Proof. repeat split; reflexivity. Qed.
```

## Findings 1 and 3. Where uncertainty can enter

The review suggested checking both arms of an unknown numeric case.
There is a limit to what joining those results can recover. Suppose
we have already described both `x + 1` and `x + 0` as “a number”.
Now require exactly one predecessor. The first expression always has
one. At zero the second has none, so the assertion faults.
`join_alone_insufficient` proves that any consumer seeing only that old
summary must miss the distinction.

[Symbolic.v](Symbolic.v) instead bounds how many predecessors the body
can inspect before it needs a call. With a budget of two, the input
classes are zero, one and everything from two onward. Arithmetic,
bindings and tuple operations preserve the comparison proved in
`symbolic`. A predecessor spends one unit of the budget. That justifies
running one representative per class with calls cut off. The bound
comes from the expression, so this covers arbitrarily large inputs.

| Review example | What the new checks establish                                 |
| -------------- | ------------------------------------------------------------- |
| `constCases`   | Either branch returns one number.                             |
| `incDec`       | The predecessor exists and returns the original number.       |
| `eachDead`     | Traversing the empty tuple adds no answers. The count is one. |

For numeric inputs and no fixed arguments, `uncertainty` in
[Safety.v](Safety.v) gives a representative whose search ends in
`Cut` whenever the result is unknown. The converse fails because
another proof may establish safety despite that call. When no call is
demanded, `independent_decided` and `independent_coherence` give a
definite decision and equal verdicts for equal open runs. This includes
every call-free expression and some bodies containing `Self`, such as
`One (Or Input Self)`.

This result allows `Each` and `TupleCases` inside the body. It leaves
arbitrary tuple inputs, fixed arguments and the exactness claims about
the older ranked evaluator outside its scope.

## Findings 2, 4 and 5. One safety question

The review was right that the old checker already proves an open
property. `acceptsIn_open` generalizes that observation to all its
interfaces. The [new entry point](SAFETY.md) is
`verify key domain result fixedShapes body`. It asks whether every
implementation of the calls that respects the contract makes the body
respect it too.

- **Proved** guarantees safety at every depth when we close the
  recursion. The lower count applies on exhaustion. A body can pass
  and produce only `Cut`, as `guardedUse Self` does.
- **Refuted** means there is a legal implementation of the calls and
  an input that violate the contract. For [`probe`](RANKED-CALLS.md),
  that implementation can return a tuple at zero. The actual definition
  returns a number there and safely returns one at input two.
- **Unknown** leaves the obligation open. A programmer should be able
  to see the difference between missing evidence and a counterexample.

`verify_includes` preserves all old `acceptsIn` approvals.
`safety_includes_shared` preserves every definite `openCheck` result
at the selected key for its optional contract. The extra reasoning is
limited to numeric inputs without fixed arguments. Elsewhere the old
positive proof remains available and failure to establish it gives
unknown.

The review left one question about keys open. In `chain`, the second
call receives a number returned by the first. The old contract suffices
for any such number. The shared table has lost its magnitude.
`chain_unknown` proves that **every finite key list** leaves `openAt`
undecided on every input. `verify` proves the body safe.

This consolidates the safety question. The earlier checks remain as
proof components and comparison baselines. Progress still needs its
own evidence. For `Or g Self`, `swept_repetition` proves that a guard
which finishes without demanding a call yields k copies of its batch
at depth k, even when the batch size varies by input. The review's
constant guard and the widened guard both pass this test. General
productivity through recursive continuations remains open.

## Finding 6. The cost of counting

The doubling example made the cost of materializing answers clear.
[BinaryCounts.v](BinaryCounts.v) lets a choice add two binary counts
and a smaller call reuse a saved count. `compact_projection` proves
agreement with the ordered measurement whenever this calculation
succeeds. `doubling_count` proves the answer is 2^n for every input.
`thousand` computes the answer at 1000 using 1001 binary digits.

A continuation may need the actual values or their order. In that
case `count` can fall back to the ordered analysis. `count_preserves`
retains every previously definite row, and `count_uncertainty` shows
that an inconclusive count requires a demanded call. General searches
can still be expensive. The earlier per-input open table still
enumerates six possibilities per key.

## Looking back from the first verifier

We started with a question about counting answers in funl. What
bothered me was that “no answer” could hide two very different events.
A comparison can legitimately fail. Trying to increment a tuple is a
mistake I want the verifier to catch. Choosing to distinguish those
events in the [exploratory core](Core.v) gave us a precise meaning for
safety. That choice belongs to this experiment. The proofs say nothing
yet about the browser Machine or shipped Verse.

Then came the function that immediately calls itself. It never returns
a bad value. It never returns a good one either. That forced us to
separate safety, answer counts and progress. We could reason about
unbounded inputs by proving relationships such as “the tail is shorter”
or “there is one split per prefix, including the empty prefix”.
Some of those relationships still require a proof supplied by hand.

The more surprising difficulty was ordinary refactoring. A programmer
moves a filter across a choice and loses a proof. We could explain
that one by showing what the checker had forgotten. A total count
cannot tell us how many answers survive the filter. Even counts by
kind forget which answer comes first. Even a complete list of possible
results for each call separately can forget that two calls must agree.
Those [information losses](FILTER-COHERENCE.md) and
[dependencies](SHARED-CALLS.md) explain why another rule for a
particular spelling kept looking attractive.

This round adds a different lesson. In the parentheses example the
ordered result already contains the same information on both sides.
**We also have to ask whether the programmer can reuse the same
reasoning after a rewrite.** Soundness tells us what an approval buys.
Coherence tells us which changes we can make without losing it.
The remaining counterexample is a limitation of our proof search.
It gives us no reason to conclude that functional logic programming
itself rules out a predictable discipline.

I would keep the language fixed for the next test. Start with two laws
for sequencing. Returning a result unchanged should preserve the
verdict, and so should regrouping the steps. Can we transport a safety
proof across either rewrite, including inside a larger expression, while
retaining the mixed proof above? A rule recognizing a trailing `Input`
would settle just one spelling. The stronger result would give a
programmer a rule they could use without knowing the order in which the
checker tries its proofs.

## Verification

The [build instructions](README.md#reproduce) include the 32 modules.
I checked those modules and the appendices of Reviews 8 and 9 with
Coq 8.16.1 and `coqchk`. The 204 assumption reports were closed.
I also compiled the regrouping example above. I did not run a
differential test against the funl Machine.
