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
Require Import TupleRecursiveChecks TupleRecursiveAgreement TupleCertificates Review26Checks.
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
COQ
)
```

The first result, `Bounds 0 (Some 0)`, is the existing success code for
checking a declaration. The next two pairs show the call's count and
ordered answers. `Built` carries a whole tuple and `Parts` carries the
two outputs of a split. `Some 1` represents a slot bound to 1.
The bit example gives three answers, stopping before the 7. The last
five commands exercise [Review 26](REVIEW-26.md).

| Example                                                | Expected result                                |
| ------------------------------------------------------ | ---------------------------------------------- |
| A step with two successes                              | `Bounds 4 None`                                |
| Claim one split for append                             | `(Problem CountViolation, Some (Split [1]))`   |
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
`no_finite_upper` rules out every such certificate. We can still certify
`duplicateEach` for safety when joining and at least `n+1` when splitting.
On a three-element split the actual count is 15. The guarantee is 4 or
more. There is no resource or running-time bound here.

## How the verifier checks a count for all lengths

The [induction check](TupleInduction.v) tests the proposed interval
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

## When a proof fails

[`diagnoseRecursive`](TupleRecursion.v) checks prerequisites first. An
invalid component declaration has its own report and no enclosing
witness. Once those checks pass, a recursive count rejection always
includes a particular request. `recursive_witness` proves the real run
on that request has fully bound answers and violates the declared count.

For example, promising **exactly one** split for append gives
`Some (Split [1])`. The two answers are `([], [1])` and `([1], [])`.
The diagnostic computes counts on that input through the same numeric
interfaces. It reports a violation only if the estimated interval and
the promised interval are disjoint.

The [default search](TupleWitness.v) is finite. For joins it pairs each
sampled middle tuple with an empty prefix or one or two copies of a
sampled head. For splits it samples prefixes through the larger of two
and the base width, including a representative for longer inputs.
Samples can disprove a claim. Only the proof can establish it.
`rejectAt` checks an arbitrary supplied request. With valid prerequisites,
a listed direction and full transparency it detects exactly the count
violations on that request. Otherwise a negative answer can be inconclusive.

Two examples explain **unproved**.

- A doubled step with a base that always fails gives no answers. An
  upper promise of one is true, yet the induction hypothesis permits
  one answer for the tail and the step could double it. The stronger
  promise of zero proves itself.
- With a copying base, a doubled step and an upper promise of eight
  joins, the small probes miss the problem. A four-element prefix
  gives sixteen answers. `rejectAt` detects the violation.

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
- [1,291 Machine comparisons](sweeps/RELATIONAL.md#recursive-relations)
  check seven encodings, including the order of answers. The
  [Review 26 replay](sweeps/RELATIONAL.md#review-26) checks another
  2,760 runs and two contract sweeps.

The two clauses are built into the recursive syntax. The verifier does
not yet infer decreasing arguments in arbitrary equations, schedule
blocked calls, or support two freely recursive definitions calling one
another. These Coq terms have no Funl parser or translation theorem.
