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

## What the checker proves

[TuplePatterns.v](TuplePatterns.v) first certifies the numeric library.
For each declared tuple direction it takes the count interval from
each matched prefix relation's mode, even for a transparent numeric
body. It adds the intervals of matching clauses at the **same input
length** and checks the promised interval. Ignoring that shared length
would let the checker count all three arms of swap together.

If the widest input prefix has length `k`, check lengths 0 through
`k+1`. The last row stands for every greater length because the set of
matching clauses cannot change again. In particular, an `End` pattern
at width `k` has stopped matching. The theorem `bounds_stable` justifies
that last case for arbitrary clauses.

- `tuple_erasure` proves that the numeric bodies and tuple clauses
  alone determine the trace. Changing declarations cannot change it.
- `tuple_sound` proves that accepted calls return only fully bound
  tuples without faults and meet the declared count on **every input**.
- `clause_sound` gives the output length on each success. Subtract the
  matched prefix width from the input length and add the output width.
- `tuple_counterexample` proves that, given a certified numeric library,
  a rejected count has a concrete witness. An all-zero input no longer
  than the cutoff suffices. A loose interval that overlaps the claim
  instead gives `Unproved`.
- [`tuple_agreement`](TuplePatternAgreement.v) connects the directions.
  When the certified numeric relations list both prefix directions
  and the all-input test, the number of occurrences of `ys` from `xs`
  equals the number of occurrences of `xs` from `ys`. The condition is
  executable as `forallb (linked ds) (rules d)`. It holds for tag, the
  repeated tag and swap. This compares multiplicities for one fixed
  pair. It makes no claim about the order of different pairs across
  directions.

The [252 direct comparisons](sweeps/RELATIONAL.md#tuple-patterns-on-the-machine)
check the order and multiplicity against Funl on examples encoded with
nested pairs. They do not establish equivalence with the Machine.

## Boundary before recursion

This is a separate layer with two whole-tuple arguments. Each direction
takes one ground input and generates one tuple per success. Clause bodies
can call the existing numeric library. Tuple definitions cannot yet call
one another, decompose a partly known tuple, bind two independent tails,
or run with both arguments fresh. A general call to `append` needs more
than a shared suffix. In particular it needs three argument positions
and a justification for recursive calls on smaller tuples.
