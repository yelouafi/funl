# One definition of append, run both ways

```text
append([], ys, ys)
append(a :: xs, ys, a :: zs)  if append(xs, ys, zs)
```

| Call                  | Answers in order                           | Verified count |
| --------------------- | ------------------------------------------ | -------------- |
| `append([1], [2], ?)` | `[1,2]`                                    | 1              |
| `append(?, ?, [1,2])` | `([], [1,2])`, `([1], [2])`, `([1,2], [])` | 3              |
| `append(?, ?, [])`    | `([], [])`                                 | 1              |

For a whole tuple of length `n`, the reverse call has exactly `n+1`
answers. Each `?` is a distinct output. There is one recursive definition
and one pair of explicit mode contracts. The executable checker verifies
both for **all** finite tuples of natural numbers.

## Try it

After [building the relational modules](RELATIONAL-TARGETS.md#try-the-checker),
run this in the same shell.

```sh
(cd "$proofdir" && coqtop -quiet <<'COQ'
Require Import TupleRecursiveChecks TupleRecursiveAgreement TupleCertificates Review26Checks Review27Checks.
Import ListNotations.
Print appendRel.
Eval vm_compute in certifyRecursive appendLib appendRel.
Eval vm_compute in inferRecursive appendLib appendRel (Join [1] [2]).
Eval vm_compute in runRecursive appendLib appendRel (Join [1] [2]).
Eval vm_compute in inferRecursive appendLib appendRel (Split [1;2]).
Eval vm_compute in runRecursive appendLib appendRel (Split [1;2]).
Eval vm_compute in runRecursive bitLib mapBits (Split [0;1;7]).
Eval vm_compute in inferRecursive appendLib duplicateEach (Split [1;2;3]).
Eval vm_compute in diagnoseRecursive appendLib falseSplit.
Eval vm_compute in diagnoseRecursive alphabet (stop 1).
Eval vm_compute in diagnoseRecursive alphabet (stop 0).
Eval vm_compute in rejectAt appendLib delayed (Join [1;2;3;4] []).
Eval vm_compute in certifyRecursive appendLib silentTwice.
Eval vm_compute in certifyWith zeroJoin appendLib silentTwice.
Eval vm_compute in inferWith zeroJoin appendLib silentTwice (Join [1;2] []).
Eval vm_compute in inferWith zeroJoin appendLib silentTwice (Split []).
Eval vm_compute in diagnoseRecursive deadLib (atMostSplits paddedBase 15).
Eval vm_compute in diagnoseOn [longer] deadLib (atMostSplits paddedBase 15).
Eval vm_compute in diagnoseRecursive [guard 7] (stop 0).
Eval vm_compute in diagnoseOn (sampleRequests 2 [7]) [guard 7] (stop 0).
COQ
)
```

The first result, `Bounds 0 (Some 0)`, is the existing success code for
checking a declaration. The next two pairs show the call's count and
ordered answers. `Built` carries a whole tuple and `Parts` carries the
two outputs of a split. `Some 1` represents a slot bound to 1.
The bit example gives three answers, stopping before the 7. The next
five commands exercise [Review 26](REVIEW-26.md). The final eight try
[private proofs](#private-induction-hypotheses) and
[explicit diagnostic inputs](#when-a-proof-fails) from Review 27.

| Example                                                | Expected result                                |
| ------------------------------------------------------ | ---------------------------------------------- |
| A step with two successes                              | `Bounds 4 None`                                |
| Claim one split for append                             | `(Problem CountViolation, Some (Split [2]))`   |
| Stop on 1, step on 0                                   | `(Bounds 0 (Some 0), None)`                    |
| Stop and step on 0                                     | `(Problem CountViolation, Some (Split [0;0]))` |
| Supply a longer input to refute a proposed upper bound | `true`                                         |

## Which recursive programs can we write?

[TupleTraversal.v](TupleTraversal.v) defines one family of three-place
relations. Pick two earlier [tuple relations](TUPLE-PATTERNS.md) for
`B` and `H`.

```text
R([], y, z)          if B(y, z)
R(a :: x, y, b :: z) if H([a], [b]), R(x, y, z)
```

- `B` relates the middle tuple to the remaining whole tuple. Both can
  have arbitrary length.
- `H` relates singleton tuples. Its clauses must have equal prefix
  widths on the two sides. Each success therefore supplies exactly
  one element. As elsewhere, alternatives keep their order and duplicates.
- Forward, `Join x y` consumes one element of the first argument per
  step. Only the empty case runs `B`.
- Backward, `Split z` first runs `B` backwards to offer the empty
  prefix. On nonempty input it then runs `H` backwards on the first
  element. Each result extends every split of the tail. The recursive
  input is the third argument's tail.

Thus each direction terminates by structural recursion. There is no fuel
or input-length cutoff. One alternative cannot assign to another's
outputs. Each constructs its own immutable pair. This tests independent
ground outputs, leaving interaction through a shared logic variable open.

For `appendRel`, both components copy their input. For `mapBits`, the two
clauses of [flip](TUPLE-PATTERNS.md#why-clauses-share-an-input) supply
`H`. Splitting `[0,1,7]` then gives

```text
([],    [0,1,7])
([1],   [1,7])
([1,0], [7])
```

No head clause accepts 7. The checked range is 1 to 4. The count
contract depends on length and cannot see where the first non-bit lies.
For `twiceAppend`, two identical base clauses give two copies of every
split. The checker proves exactly `2+2n` results.

## Safety and counts

Every listed direction requires certified base and head modes. The
checker also requires equal prefix widths in the head. Success means
the traversal terminates, never returns a fault and binds every element
of every answer. [`safe_from_components`](TupleTraversal.v) proves the
last two properties independently of any recursive count.

| Mode entry           | Promise                                                 |
| -------------------- | ------------------------------------------------------- |
| `None`               | This direction is unavailable.                          |
| `Some safetyOnly`    | The safety guarantees above, with zero or more answers. |
| `Some (AtLeast l)`   | Also at least `l(n)` answers.                           |
| `Some (Between l u)` | Also at least `l(n)` and at most `u(n)` answers.        |

At least one mode must be listed. A line `Line a b` stands for `a + b*n`
with natural coefficients. The size `n` measures the first tuple on a
join and the third on a split. In an inferred count, `Bounds 4 None`
means at least four answers and no upper promise. Every individual
run is still finite.

For example, duplicate the **head** of append. At each element both
copies continue. [`doubling_traces`](Review26Checks.v) proves that joining
gives exactly `2^n` answers and splitting gives `2^(n+1) - 1`.
`beats_every_line` exhibits a size exceeding any proposed line and
`no_finite_upper` rules out every such certificate, even with private hints. We can still certify
`duplicateEach` for safety when joining and at least `n+1` when splitting.
On a three-element split the actual count is 15. The guarantee is 4 or
more. There is no resource or running-time bound here.

## How the verifier checks a count for all lengths

By default the [induction check](TupleInduction.v) tests the proposed interval
`C(n)` as an induction hypothesis for the tail. For append, the base
gives one answer and the head copies one element once. The checker
therefore proves `C(n) = 1` forward and `C(n) = 1+n` backward.

| Input                      | Join                                   | Split                              |
| -------------------------- | -------------------------------------- | ---------------------------------- |
| Empty consumed tuple       | `B(y) ⊆ C(0)` for every middle tuple y | `B([]) ⊆ C(0)`                     |
| Head a, tail t of length n | `H([a]) × C(n) ⊆ C(n+1)`               | `B(a::t) + H([a]) × C(n) ⊆ C(n+1)` |

Here `B` and `H` denote count intervals for **the indicated call**.
The checker uses the visible tuple clauses and the numeric interfaces
from [tuple patterns](TUPLE-PATTERNS.md). A numeric call marked `Declared`
still hides its body. Every component must first certify its own listed
directions on all inputs, including those the recursion never uses.

Three details matter.

- **Singletons.** Copying a tuple and equating two singleton elements
  agree on every head call. The latter can fail on an empty tuple.
  Both spellings now verify the exact append counts.
- **Remaining length.** If the base accepts only the empty suffix and
  the head always copies, exactly one split succeeds. The empty case
  contributes one. Every nonempty step contributes only the tail's answer.
- **Shared values.** Suppose a step consumes a leading 0 and the base
  succeeds on a leading 1. At most one alternative can apply. Change
  the base to succeed on 0 and both can apply. On `[0,0]` the second
  program offers two splits. In [Review26Checks.v](Review26Checks.v),
  `same_profiles` proves that the two bases have the same set of possible
  counts at every length. Checking them separately by length would lose
  the distinction.

The procedure enumerates visible prefix and equality cases as in the
nonrecursive checker. It always includes the first element. In reverse
it also includes any further elements the base can inspect. Each short
length gets its own check. Beyond the widest inspected prefix the same
case represents every remaining length. [`line_spec`](TupleLines.v)
proves that comparing the two lines at the first represented size and
comparing their slopes covers that whole range.

With fully transparent numeric libraries and the prerequisites checked
(including valid modes and equal head widths),
[`transparent_certificate`](TupleCertificates.v) proves that the verifier
accepts exactly the claims satisfying the induction inequalities.
`recursive_count_coherence` gives the same acceptance decision at the
same recursive mode contracts when base counts agree on all inputs
and head counts agree on singletons in the listed directions. These
conditions concern the components. They do not cover all rewrites that
preserve the final result of a recursive program.

## Private induction hypotheses

A promise can be true and too weak to prove by induction. Take a base
that always fails and a step that copies an element **twice**. Every
join has zero answers. Suppose we publish “at most one”. The tail
hypothesis permits one answer, so the step could give two. The verifier
leaves the promise unproved. With “exactly zero” as the hypothesis, the
base gives zero and twice zero is still zero.

The author can now give that stronger fact just to the verifier.
[Review27Checks.v](Review27Checks.v) calls this relation `silentTwice`
and its proof annotation `zeroJoin`.

| Coq expression                                             | Result                 |
| ---------------------------------------------------------- | ---------------------- |
| `certifyRecursive appendLib silentTwice`                   | `Problem Inconclusive` |
| `certifyWith zeroJoin appendLib silentTwice`               | `Bounds 0 (Some 0)`    |
| `inferWith zeroJoin appendLib silentTwice (Join [1;2] [])` | `Bounds 0 (Some 1)`    |
| `inferWith zeroJoin appendLib silentTwice (Split [])`      | `Problem MissingMode`  |

`Using joinHint splitHint` takes an optional interval in each direction.
A missing hint uses the public promise itself. A supplied hint must
pass the same induction check and imply the public promise at **every**
size. A hint on an absent mode fails the check. A bad hint can leave
even a true promise unproved. The checker never silently discards it.

[TupleLines.v](TupleLines.v) compares the two lower bounds and the
two upper bounds in opposite directions. A private interval with no
upper bound cannot establish a finite public maximum. `refines_spec`
proves this comparison is exactly interval inclusion when the private
interval contains a count at each size. A successful induction supplies
such a count by running on a tuple of zeros of that length.
[`transparent_with`](TupleCertificates.v) characterizes acceptance
by these two obligations under the same visibility and prerequisite
conditions as `transparent_certificate`.

[`published_safe` and `published_interface`](TupleRecursion.v)
prove safety and the public bounds and show exactly what a caller gets.
[`agreement_with`](TupleRecursiveAgreement.v) extends the two-direction
multiplicity theorem to checked hints. The evaluator receives no hints.

## When a proof fails

[`certifyRecursive` and `certifyWith`](TupleRecursion.v) check the
declaration without searching for counterexamples. If a component
fails its own check, the verifier returns that problem. Otherwise an
unsuccessful proof gives `Problem Inconclusive`. No choice of test inputs
can change certification or the count returned by inference.

[`diagnoseRecursive`](TupleWitness.v) adds a finite search. For example,
promising **exactly one** split for append gives `Some (Split [2])`.
The two answers are `([], [2])` and `([2], [])`. The search estimates the
count through the same numeric interfaces as the proof. It reports a
violation only if this estimate and the **public** promise are disjoint.
A component error has no enclosing witness.

The budget is an **ordered list of concrete requests**. Use
`diagnoseOn tests ds d`, or `diagnoseWith tests hints ds d` when supplying
private hypotheses. An empty list disables search. `rejectAt` checks one
request directly. A negative result can be inconclusive. With valid
prerequisites, a listed mode and a transparent library,
`transparent_rejection` detects exactly the violations on that request.

The default list uses `sampleRequests 2 [0;1]` for every definition.
The tuple sampler distinguishes 0, 1 and fresh values, including equality
between the first two positions. It keeps one representative suffix
`[0]` beyond that depth. Each of the 24 sampled tuples serves as the middle
of seven joins (an empty prefix or one or two copies of 2, 0 or 1), then
as the whole of one split. These 192 requests are a diagnostic choice.
A larger input or a different value can expose a missed violation.
For example, let the base and step both accept a leading 7. The default
list leaves “at most one split” unproved. With the same depth and
`sampleRequests 2 [7]`, the verifier finds two splits of `[7,7]`. The last
two commands above show this trade-off. A program-specific budget can
find more witnesses, but comparing reports requires the same list.

Fixing the diagnostic budget does not bound verification cost. The
induction proof still considers the constants visible in the library.
[Review 27](REVIEW-27.md#5-smaller-points) measured a substantial
slowdown when adding unrelated constants to a two-element base.

[Review 27](REVIEW-27.md) shows why this matters. A step with two
successes gives 15 splits at length three and 31 at length four. The
old search got deeper when the author added a three-element base clause
ending in failure. Both spellings now give the same reports.

| Promise and search                          | Result                                   |
| ------------------------------------------- | ---------------------------------------- |
| At most 14 splits, default requests         | Rejected on `Split [2;3;0]`              |
| At most 15 splits, default requests         | Unproved                                 |
| At most 15 splits, supply `Split [1;2;3;0]` | Rejected on that request with 31 answers |

`diagnostic_acceptance` proves search preserves acceptance.
`first_witness` shows the returned input is exactly the first request
that `rejectAt` flags, independently of any private hypothesis.
`witness_sound` proves that its real run has fully bound answers and
violates the public count. [`shared_reports`](TupleCertificates.v)
extends `recursive_count_coherence` to the complete report, including
the first witness, for any shared request list and the same hints.
[`dead_stable` and `append_spellings_agree`](Review27Checks.v) apply
it to the extra failing clause and the two definitions of append.

## What a hidden interface can lose

The zero-argument helper `unchanged` now has a visible body. This puts
both append examples, bit flip and the swapped suffix under the general
transparency theorems. Explicitly declared definitions still hide their
bodies. A declared guard promising zero or one answer can hide whether it
accepts 0 or 1. The checker can then lose both the proof for the exclusive
stopping rule and the witness for its overlapping variant.

Even an **exact** count can hide information. Two generators each promise
one answer. One returns 1 and the other returns 2. A caller that keeps
only 1 gets different counts. [`exact_hidden_counts_insufficient`](Review27Checks.v)
proves that knowing every hidden count exactly cannot replace visibility
in `transparent_certificate`. The general safety theorem still applies.

## What else is proved?

- [`recursive_sound`](TupleRecursion.v) proves every inferred bound
  and safety guarantee on the public run. `recursive_erasure` makes
  results independent of annotations.
- [`recursive_agreement`](TupleRecursiveAgreement.v) proves equal
  multiplicity for every fixed triple when both directions are accepted.
  The head pair and the remaining triple contribute multiplicatively.
  This general guarantee leaves the order of different answers open.
- [`append_forward` and `append_backward`](TupleRecursiveChecks.v)
  give the exact ordered results. At cut `i` the pair is the first
  `i` elements and the rest. `every_cut_once` proves the prefix lengths
  are exactly 0 through `n` in order. `reappend` proves each pair
  reconstructs the input.
- [TupleBridge.v](TupleBridge.v), in the [full build](README.md#reproduce),
  proves agreement with the earlier ground programs `forwardAppend`
  and `splitBody` given enough fuel there, and proves the two output
  lengths sum to the original length.
- [Composing calls](TUPLE-COMPOSITION.md) exports a checked equation on
  the combined length of each pair. Rotate reuses that fact when it
  passes both outputs of a split to a join in the opposite order.
- [1,869 Machine comparisons](sweeps/RELATIONAL.md#recursive-relations)
  check nine encodings in 1,547 runs and composed queries in 322 more,
  including the order of answers. The
  [Review 26 replay](sweeps/RELATIONAL.md#review-26) checks another
  2,760 runs and two contract sweeps. The
  [Review 27 replay](sweeps/RELATIONAL.md#review-27) checks the public
  reports on 72,072 declarations.

The two clauses are built into this recursive syntax. For more general
bodies see [first-order recursion](FIRST-ORDER.md). Neither model
schedules blocked calls or admits mutual recursion. These Coq terms
have no Funl parser or translation theorem.

## Starting induction later

[Review 28](REVIEW-28.md) asks for the last element and everything
before it. The split has zero answers at length zero and one at every
positive length. At length one the base contributes one answer and
the step copies the count of the empty tail. The public interval
`0..1` allows one answer for that empty tail. Ordinary induction must
then allow two. A straight line that can grow by one here cannot
stay below one forever. [`no_possible_hint`](Review28Checks.v) proves
the failure for every old hint, beyond the 272 examples in the review.

[TupleStarts.v](TupleStarts.v) lets the author give exact private
counts for lengths 0 through k−1. The checker verifies those counts,
their inclusion in the public range and the transition into ordinary
induction. It uses the existing finite representatives for every head
and suffix the clauses can distinguish. An explicit cutoff keeps the
proof choice independent of counterexample search. A wrong hint fails.
The general proof rule `start_later` also accepts directly proved base
cases without requiring exact counts.

```coq
certifyStarts sameLib (lastOne atMostOneSplit) [] [0] = true
certifyStarts swapLib (lastTwo atMostOneSplit) [] [0;0] = true
```

In each case the first list is for joins, which are absent here.
The second list gives split counts. The caller sees only `0..1`.
[`checkPlans`](TupleStartQueries.v) mixes these certificates with
ordinary declarations in one query. Moving the last element to the
front now has a verified range of zero to one for every size, in
place of zero to n. The [exact result](Review28Checks.v) is no answer
on the empty tuple and one on every nonempty tuple.

Certification is the verdict. Searching for a counterexample is an
optional diagnostic. The same false promise with a renamed constant
can receive different evidence from the default 192 requests.
[`the_constant_decides_the_word`](Review28Checks.v) reproduces this for
six constants. All six fail certification in the same way.
