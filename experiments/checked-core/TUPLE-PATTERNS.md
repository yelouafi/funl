# One relation on two tuples

Suppose `tag` relates a tuple to the same tuple with a 1 or 2 in front.

```text
tag(t, h :: t)  if pick(h)
```

| Call              | Answers in order     | Checked count for the whole direction |
| ----------------- | -------------------- | ------------------------------------- |
| `tag([8,9], ?)`   | `[1,8,9]`, `[2,8,9]` | Exactly 2                             |
| `tag(?, [2,8,9])` | `[8,9]`              | 0 to 1                                |
| `tag(?, [3,8,9])` | No answers           | 0 to 1                                |
| `tag(?, [])`      | No answers           | 0 to 1                                |

Here `?` is one fresh tuple variable. The input is an ordinary finite
list of natural numbers, with no bound on length. Both directions use
the [same numeric relation](ModeChecks.v) from the previous experiment.
Going forward calls `pick(out)` to obtain the head. Going backward calls
`pick(in)` to test the head. The rest of the tuple never enters `pick`.

## Try it

After [building the relational modules](RELATIONAL-TARGETS.md#try-the-checker),
run this in the same shell.

```sh
(cd "$proofdir" && coqtop -quiet <<'COQ'
Require Import TuplePatternChecks TuplePatternAgreement ModeChecks.
Import ListNotations.
Print tag.
Eval vm_compute in inferTuples [pick Declared] tag Forward.
Eval vm_compute in runTuples [pick Declared] tag Forward [8;9].
Eval vm_compute in runTuples [pick Declared] tag Backward [2;8;9].
Eval vm_compute in runTuples [pick Declared] tag Backward [3;8;9].
Eval vm_compute in inferTuples swapLib swapTwo Backward.
Eval vm_compute in runTuples swapLib swapTwo Forward [9;5;6;7;8].
COQ
)
```

Results use the numeric model's representation of bindings.
`Give [Some 8; Some 9]` is one answer, the tuple `[8,9]`.
`[Give []]` returns the empty tuple once. The trace `[]` means failure.
The last two commands give exactly one answer and `[5,9,6,7,8]`.

## How patterns work

A clause `Pattern l r ending i` takes a prefix of width `l` on the left
and `r` on the right. Numeric definition `i` relates the prefix slots,
always in left-to-right order. The input direction determines which
slots are known. The output prefix comes from the successful bindings.

- `End` requires the input to end after the prefix.
- `Rest` allows any remaining length, including zero. Its one shared
  suffix is copied to the output unchanged.
- Too short an input or a shape mismatch gives no answers. Every
  matching clause starts with the original input. Concatenate results
  in clause order, preserving duplicates.

For example, `tag` uses the single clause `Pattern 0 1 Rest 0`. Its
numeric library contains only `pick`. Its explicit modes are
`[fwd 2 2; rev 0 1]`. Repeating the clause yields four answers in
the forward direction and up to two in reverse. The output may contain
repeats even if each numeric test succeeds at most once.

[TuplePatternChecks.v](TuplePatternChecks.v) also defines a swap that
works on every length.

```text
swap([], [])
swap([a], [a])
swap(a :: b :: t, b :: a :: t)
```

The three clauses use `End` at widths 0 and 1 and `Rest` at width 2.
Their numeric relations are success, one equality, and two crossed
equalities. The unbounded part of the input is never enumerated.
`swap_exact` proves the ordered result for both directions.
`swap_roundtrip` proves it returns the original tuple on reversing.

## Why clauses share an input

[Review 25](REVIEW-25.md) gives a useful test.

```text
flip(0 :: t, 1 :: t)
flip(1 :: t, 0 :: t)
```

Each clause can produce zero or one answer. Adding those intervals
immediately would give zero to two. Instead, check both clauses on the
**same input**. For a nonempty tuple of any length the forward counts
are as follows.

| First element | First clause | Second clause | Sum |
| ------------- | -----------: | ------------: | --: |
| 0             |            1 |             0 |   1 |
| 1             |            0 |             1 |   1 |
| Anything else |            0 |             0 |   0 |

An empty tuple gives no answers. The promise of at most one holds.
It also holds when both alternatives are written inside one numeric
relation. The same rule handles different prefix widths, such as
`g(1 :: t, t)` and `g(2 :: a :: t, t)`.

Change the second clause to `flip(0 :: t, 2 :: t)`. Input `[0]` now gives
`[1]` and `[2]`. The mode tables and individual count intervals are
identical to those of the original pair. [Review25Checks.v](Review25Checks.v)
proves `no_interval_only_checker`. Any sound checker restricted to those
tables and the fixed tuple clauses must withhold approval for the first
pair too. The checker uses the ordinary numeric interface. Transparent
guards expose their tests. With both guards hidden, at most one remains
unproved.

## What the checker proves

[TupleSamples.v](TupleSamples.v) enumerates equality cases for **one**
prefix shared by all clauses in the direction being checked. If the
largest input width is `k`, every longer input has a representative of
length `k+1`. Its final zero stands for a nonempty, unexamined suffix.
Each prefix position can equal a visible literal, an earlier position,
or a fresh number. `samples_cover` proves coverage for every finite input.
There is no bound on the numbers or on the length supplied by a caller.

[TuplePatterns.v](TuplePatterns.v) checks the numeric library and the
required modes. It adds the counts of matching clauses on each sample
before checking the promise.

- `tuple_erasure` proves that the numeric bodies and tuple clauses
  alone determine the trace.
- `tuple_sound` proves that accepted calls return only fully bound
  tuples without faults and meet the declared count on **every input**.
- `clause_sound` gives the output length on each success. Subtract the
  matched prefix width from the input length and add the output width.
- `tuple_counterexample` proves that a rejected count against a certified
  numeric library has a concrete witness in `tupleConflicts` of length
  at most `k+1`. If two clauses both require a leading 1, the witness
  can be `[1]`. No tuple of zeros reveals that overlap. A loose interval
  that overlaps the claim can still give `Unproved`.

[TuplePrecision.v](TuplePrecision.v) proves a stronger result for a
**fully transparent, certified numeric library**, with all required
prefix directions available. For a given direction, `transparent_counts`
proves that the prefix check passes exactly when the promise holds
for every input. By `clause_coherence`, two such spellings with equal
counts on every input have the same acceptance decision for that count
promise. This is a theorem about one direction's count check. It does
not equate answer order, diagnostics or unsupported declarations.

[TuplePatternAgreement.v](TuplePatternAgreement.v) connects directions.
`accepted_directions_agree` needs only successful inference in both
directions. The number of occurrences of `ys` from `xs` equals the number
of occurrences of `xs` from `ys`. [Specialising](ModeSpecialise.v) to
the fully known pair in the proof requires no extra mode. A caller still
needs an explicit mode to make that call. Different answers can appear
in different orders in the two directions.

[Review 25's replay](sweeps/RELATIONAL.md#review-25) checks 40,480
Machine runs. All 506 generated definitions now pass at their observed
ranges in both directions, up from 498. The [smaller comparison](sweeps/RELATIONAL.md#tuple-patterns-on-the-machine)
includes longer inputs. These are comparisons on nested pairs.

## Boundary before recursion

A pattern has one fixed prefix on each side and at most one shared
suffix. It cannot inspect the last element of an arbitrary tuple or
bind two fresh tails. [Structural recursion](RECURSIVE-TUPLES.md) uses
two such definitions as the base and head operations of a three-place
relation. It adds ordered splits and length-dependent count contracts.
Composing arbitrary tuple goals in a query remains open.
