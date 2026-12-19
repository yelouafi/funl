# Composing calls with rotate

This note covers the specialized pipeline. The
[first-order language](FIRST-ORDER.md) also supports keeping a prefix
aside while the suffix passes through other calls.

A rotation cuts a tuple in two and puts the suffix first. Use one
[append definition](RECURSIVE-TUPLES.md) in both directions.

```text
rotate(z, result) if append(prefix, suffix, z),
                     append(suffix, prefix, result)
```

On `[1,2,3]` there are four cuts. Each row makes its own second call.

| Prefix    | Suffix    | Result    |
| --------- | --------- | --------- |
| `[]`      | `[1,2,3]` | `[1,2,3]` |
| `[1]`     | `[2,3]`   | `[2,3,1]` |
| `[1,2]`   | `[3]`     | `[3,1,2]` |
| `[1,2,3]` | `[]`      | `[1,2,3]` |

The first and last answers coincide. Both count. On the empty tuple
there is one cut and one empty answer.

## Try it

Paste this in Funl. The Machine examples encode lists as nested pairs
ending in `()`. The Coq model uses flat lists of naturals.

```text
ap(xs: any, ys: any, zs: any) :=
  (xs = (); zs = ys) |
  (exists a,t,r { xs = (a,t); zs = (a,r); ap[t,ys,r] });
rotate(z: any, out: any) :=
  exists p,q { ap[p,q,z]; ap[q,p,out] };
exists r { rotate[(1,(2,(3,()))),r]; r }
```

After the [relational build](RELATIONAL-TARGETS.md#try-the-checker),
run these commands in the same shell.

```sh
(cd "$proofdir" && coqtop -quiet <<'COQ'
Require Import TupleRotate TupleCompositionChecks.
Import ListNotations.
Print rotate.
Eval vm_compute in inferQuery rotationLibrary rotate 3.
Eval vm_compute in runQuery rotationLibrary rotate [1;2;3].
Eval vm_compute in inferQuery rotationLibrary (rotate ++ rotate) 3.
Eval vm_compute in runQuery bitEntries reverseIntoNext [7;0;1].
Eval vm_compute in inferQuery tagEntries insertAtCut 1.
Eval vm_compute in inferQuery rotationLibrary [Exchange] 3.
COQ
)
```

The first summary has layout `Forward` (one whole tuple), size `Some 3`
and count `Bounds 4 (Some 4)`. Each `Built` answer contains one `Some`
per bound element. Running rotate twice gives 16 answers of size three.
The last three examples show a failed alternative, a size-changing
operation and a shape error.

## What the checker knows

[TupleRotate.v](TupleRotate.v) expresses the query as a list of instructions.

```coq
Definition rotate : query := [Invoke 0 Backward; Exchange; Invoke 0 Forward].
```

Slot 0 holds append. A query starts with one whole input. `Backward`
takes a whole tuple and returns a pair. `Exchange` swaps the two parts
of the current answer. `Forward` takes a pair and returns a whole tuple.
Any finite sequence can use different table entries. Concatenating
instruction lists composes queries.

The checker tracks **one combined length per answer**. In a pair, this
is the sum of the lengths of its two parts. The two lengths can vary
from branch to branch.

| After      | Layout | Combined length | Answer count |
| ---------- | ------ | --------------- | ------------ |
| Input      | Whole  | n               | 1            |
| Splitting  | Pair   | n               | n + 1        |
| Exchanging | Pair   | n               | n + 1        |
| Joining    | Whole  | n               | n + 1        |

The split contract promises `n+1` answers. The join contract gives
one answer for every pair, regardless of the first part's length.
The verifier multiplies these bounds. It never enumerates the cuts
to infer the count.

There are two separate results in Coq.

- `rotate_inferred` and `rotate_verified` prove the count, output length
  and fully bound answers for **every** finite input. The query checker
  needs only the published contracts. `rotate_twice_inferred` gives
  `(n+1)²` by composing the same query twice. The checker computes a
  function of the input size. These formulas are theorems about that
  function, with no upper limit on n.
- `rotate_order` proves the answer at cut i is `skipn i xs ++ firstn i xs`,
  in order from 0 through n. This uses the proofs of what append
  actually returns. Another implementation can satisfy identical count
  and length contracts and return different values.

## What crosses the call boundary

Each [table entry](TupleComposition.v) contains a recursive definition,
its numeric library and any private proof hints. `publish` checks the
declaration once for the interface. A listed mode exports its public
count interval and a flag for the equation

```text
length(whole) = length(prefix) + length(middle)
```

[TupleLengths.v](TupleLengths.v) proves the equation by induction.
Each recursive step consumes one element on each side. In the base,
only clauses with unequal widths can break the equation. The verifier
checks whether those clauses together have zero successes on all inputs.
This handles an extra clause that always fails. With certified components,
equal head widths and visible numeric bodies, `length_exact` proves this
test succeeds exactly when every answer obeys the equation. Hidden
numeric relations keep their declared interfaces.

After [Review 28](REVIEW-28.md), use [`checkQuery`](TupleQueryShape.v)
as the entry point for a pipeline. It checks the layout and existence
of relation slots throughout the query, then calls `inferQuery`.
A double split has the wrong layout even after a proved empty result.
A missing direction of an existing relation is still checked on the
paths that reach it. The examples below the structural layer retain
`inferQuery` so the two policies can be compared. For a library that
includes [extra base cases](RECURSIVE-TUPLES.md#starting-induction-later)
use [`checkPlans`](TupleStartQueries.v). Both use the same composition proof.

`analyzeQuery` receives only published interfaces. `inferQuery` builds
those interfaces from implementations before analysis. A private proof
of zero answers behind a public promise of zero to one still gives a
caller zero to one. The evaluator runs the bodies. `query_erasure`
proves the same execution under changes to the annotations.

## What composition guarantees

- [`query_sound`](TupleCompositionSound.v) covers every instruction
  sequence. When the checker returns bounds, execution has no faults,
  all outputs are bound, the counts hold and every known length holds.
  Termination follows from finite sequencing and structural recursion
  inside the called relations.
- [`branch_isolation` and `continue_each`](TupleComposition.v) say that
  processing several answers gives exactly the concatenation of processing
  each separately. No part from one cut can be paired with a part from
  another. A failure contributes no answers. A fault propagates.
- `run_sequence` and `analyze_sequence` give the same rule for grouping
  successive steps in execution and analysis. `interface_only` permits
  replacing an implementation with one exposing the same interface.

## Limits you can observe

[TupleCompositionChecks.v](TupleCompositionChecks.v) exercises these cases.

- When a join's count depends on its first argument's length, a combined
  size n only places that length between 0 and n. The checker uses
  those endpoints for the lower and upper counts. For a split it uses
  n itself.
- A relation inserting a tag can still guarantee two answers per call.
  Its size flag is false, so the next step loses the length. On input
  `[7]`, inserting at every cut yields exactly four tuples. Splitting
  those again gives twelve answers. The checker promises at least four
  with no upper bound. It cannot express an output length of n + 1 yet.
- A bit transformation fails on a leading 7. With `[7,0,1]`, transforming
  the suffix after each split drops the first cut and keeps the other
  three. A consumer that succeeds twice keeps both copies together.
- Exchanging a whole tuple gives `WrongShape`. A required missing mode
  gives `MissingMode` when reached for certain, `UncertainPath` after a
  possibly empty result, and no problem after a proved empty result.

The intermediate bindings are fully determined and travel as a unit.
There is no general store for keeping additional variables live across
calls, unifying an open output later, or resuming suspended goals.
The [Machine comparisons](sweeps/RELATIONAL.md#recursive-relations)
exercise the encodings above. They provide finite tests of agreement.
