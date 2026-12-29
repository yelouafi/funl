# What must a verifier remember about choice?

[Review 7](REVIEW-7.md) asks whether refactoring an expression using a
law of the evaluator can change the verifier's answer. Here is a small
experiment with one law, distribution of sequencing over its producer.

```text
Then (Or a b) c  =  Or (Then a c) (Then b c)
```

Both sides feed the answers of `a` to `c`, then the answers of `b`, in
order. [`eval_distributes`](FilterCoherence.v) proves equality of the full
traces for every input, environment and interpretation of recursive calls.
Putting the choice in the **continuation** would give a different law.
For example, emitting each of 1 and 2 twice gives 1, 1, 2, 2. Repeating the
whole search gives 1, 2, 1, 2.

## Two searches the old summary cannot tell apart

Take `c` to be `FilterNum`. It keeps numbers and fails normally on tuples.
Write `[]` for an empty tuple, which is one answer when used as a literal.

| Search          | Old summary    | Filter after choice | Filter each alternative | Actual numeric answers |
| --------------- | -------------- | ------------------- | ----------------------- | ---------------------- |
| `1 \| 2 \| []`  | Any, exactly 3 | [0,3]               | [2,2]                   | 1, 2                   |
| `1 \| [] \| []` | Any, exactly 3 | [0,3]               | [1,1]                   | 1                      |

[`previous_bounds`](FilterChecks.v) proves the four `countAt` results for
every rank under a loose numeric contract. With a declaration of exactly
two answers on the first search, one spelling fails verification and the
other passes. The same happens at exactly one on the second search.
Both searches have lost the relationship between kind and multiplicity.

## The limitation is in the information available to the filter

[`no_distributive_report`](FilterCoherence.v) rules out the following
combination of requirements.

1. Each of the two searches above gets one sound output shape from
   `Number`, `Tuple`, `Any` and its exact total count.
2. The filter sees only this summary of its producer.
3. Filtering a numeric literal gives exactly one answer. Filtering a
   tuple literal gives exactly zero.
4. Choice adds successful count intervals.
5. Distributing the filter over choices of literals preserves its report.

Both searches force the same summary, so the filter must give both the
same answer. But adding the filtered leaves gives two for the first and
one for the second. Returning an imprecise interval or rejecting both
still violates distribution. A checker that revisits the producer's
syntax for each consumer has dropped requirement 2, so this theorem
does not apply to it.

There is also a general result. Consider **any** representation of trees
of literals and ordered choices. Suppose the exact total is recoverable,
and the filtered count is exact on leaves and additive on choices.
Then equal summaries imply equal counts of numbers and tuples
(`minimum_information`). The proof recovers the numeric count by induction
over the tree. The total determines the rest. This is a lower bound on
which distinctions the checker must preserve. It says nothing about the
best data layout or the number of bits needed.

## A small exact checker

[ShapeCounts.v](ShapeCounts.v) gives each expression a result for a
numeric input and a result for a tuple input, under the kinds of its
local variables. Each successful result contains two natural numbers.
For the examples above they are (2,1) and (1,2).

- A choice adds the two components separately. Ordinary failure gives
  (0,0), independent of the annotation on `Fail`.
- If a producer returns (n,t), sequencing adds n copies of the
  continuation's numeric-input result and t copies of its tuple-input
  result. A row used zero times imposes no obligation. A demanded fault
  remains a fault even if a later step would have filtered everything.
- `FilterNum` maps (n,t) to (n,0). This follows from the general sequencing
  rule. There is no test for a particular spelling of the producer.
- For input shape `Any`, both input kinds must meet the contract separately.
  For example, `Input` always gives one answer.

The public function is `verdict domain declaration context expression`.
The context lists the known kinds of fixed arguments, nearest first.
`Some true` means the contract holds, `Some false` means it fails, and
`None` marks syntax outside the experiment. The earlier `countAt` and
`productive` interfaces are unchanged.

After the [README build](README.md#reproduce), try these queries in the
build directory.

```coq
Require Import Core Sizes ShapeCounts FilterCoherence.
From Coq Require Import List.
Import ListNotations.
Eval compute in profile nnt [] Numeric.                 (* Some (Counts 2 1) *)
Eval compute in profile ntt [] Numeric.                 (* Some (Counts 1 2) *)
Eval compute in verdict Any (Number, exactly 2) [] (filtered nnt). (* Some true *)
Eval compute in verdict Any (Number, exactly 2) [] (filtered ntt). (* Some false *)
Eval compute in verdict Any (Number, single) [] (One nnt).        (* None *)
```

## What is proved

| Claim                                                                                                                                                                                                          | Coq result                                                                                      |
| -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------- |
| The static counts agree with the actual completed search. Faults give no successful count.                                                                                                                     | [`profile_exact`](ShapeCounts.v)                                                                |
| On the supported fragment the verdict is positive exactly when every input in the domain completes and meets the contract at positive depth. At depth zero the evaluator returns `Cut` and safety still holds. | [`verdict_exact`, `verdict_sound`](ShapeCounts.v)                                               |
| Sequencing distributes over producer choice for every continuation. It preserves the verdict under every declaration, including rejections.                                                                    | [`apply_add`](ShapeCounts.v), [`profile_distributes`, `verdict_distributes`](FilterCoherence.v) |
| The two filtering requirements that failed together at the old interface now hold together.                                                                                                                    | [`restored`, `filter_projection`](FilterCoherence.v)                                            |
| For supported expressions, equality of runs at depth one in every environment and on every input implies equality of profiles. Depth one suffices because the fragment has no recursive calls.                 | [`semantic_coherence`](FilterCoherence.v)                                                       |

The proofs also cover both identity laws for sequencing and choice,
associativity of each, and returning a local immediately after binding it.
Equal profiles can replace one another inside `Then`, `Or`, `LetIn`, `All`
and `AssertOne`. [`nested_distribution`](FilterChecks.v) uses these facts
to prove a verdict equality under a binder and an assertion.

## Where the proof stops

The fragment includes inputs, literals, failure, numeric filtering,
increment, choice, sequencing, local bindings and reads, `AddVar`,
`ConsVar`, `All` and `AssertOne`. It excludes `Each`, both case forms,
`Self` and `One`. There is no whole-body scope guarantee on unreachable
paths. The experiment changes neither the evaluator nor the browser demo.

Why exclude `One`? Both `1 | []` and `[] | 1` have counts (1,1).
Their first answers have different kinds. [`order_lost`](FilterCoherence.v)
proves that no function of the two counts alone can recover the exact
counts after `One`. This is the same design test again. A verifier that
wants exact first-answer information needs to preserve order information
somewhere. The evaluator continues to preserve order throughout.
