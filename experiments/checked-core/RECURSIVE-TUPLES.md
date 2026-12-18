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
Require Import TupleRecursiveChecks TupleRecursiveAgreement.
Import ListNotations.
Print appendRel.
Eval vm_compute in certifyRecursive appendLib appendRel.
Eval vm_compute in inferRecursive appendLib appendRel (Join [1] [2]).
Eval vm_compute in runRecursive appendLib appendRel (Join [1] [2]).
Eval vm_compute in inferRecursive appendLib appendRel (Split [1;2]).
Eval vm_compute in runRecursive appendLib appendRel (Split [1;2]).
Eval vm_compute in runRecursive bitLib mapBits (Split [0;1;7]).
COQ
)
```

The first result, `Bounds 0 (Some 0)`, is the existing success code for
checking a declaration. The next two pairs show the call's count and
ordered answers. `Built` carries a whole tuple and `Parts` carries the
two outputs of a split. `Some 1` represents a slot bound to 1.
The final example gives three answers, stopping before the 7.

## Which recursive programs can we write?

[TupleRecursion.v](TupleRecursion.v) defines one family of three-place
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

## How the verifier checks a count for all lengths

Declare the lower and upper bounds as lines `a + b*n` with natural
coefficients. The argument measured by `n` is the one consumed in that
direction. Each mode can be absent, but at least one must be listed.
The earlier definitions must certify the corresponding directions.

Let `B` and `H` now stand for their count intervals. Given a proposed
interval `C(n)`, check the following inclusions.

| Input size | Forward             | Backward                |
| ---------- | ------------------- | ----------------------- |
| 0          | `B ⊆ C(0)`          | `B ⊆ C(0)`              |
| n+1        | `H × C(n) ⊆ C(n+1)` | `B + H × C(n) ⊆ C(n+1)` |

For append, both components give exactly one result. Going backward,
the empty prefix adds one to the number of splits of the tail. The
proposed line `1+n` satisfies the base case and the step. The constant
line `1` fails the step.

The checker compares the constant terms and the slopes of the two sides
of each inequality. This proves the step for every natural `n`.
`recursive_sound` then uses induction on the actual input to prove the
count and the absence of faults or unbound answers. The checker needs
finite component upper bounds. A failed induction check gives
`Unproved`. A loose component contract can prevent a proof even when
the recursive program meets its promise.

## What else is proved?

- `recursive_erasure` makes results independent of annotations.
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
- [630 Machine comparisons](sweeps/RELATIONAL.md#recursive-relations)
  check three concrete encodings, including their order.

The two clauses are built into the recursive syntax. The verifier does
not yet infer decreasing arguments in arbitrary equations, schedule
blocked calls, or support two freely recursive definitions calling one
another. These Coq terms have no Funl parser or translation theorem.
