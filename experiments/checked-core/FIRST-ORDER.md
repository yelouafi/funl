# First-order recursion with explicit modes

Can we put a recursive call in the middle of a body, use its answer
in arithmetic, or pass it to another relation? In this Coq language we
can. Here is reverse, in equations.

```text
reverse([], []).
reverse(a :: xs, result) if
    reverse(xs, r),
    append(r, [a], result).
```

The checker establishes that the recursive call gets a shorter tuple,
returns a tuple on every success and can pass that tuple to append.
It only needs append's declared mode for two inputs and one output.
A [separate theorem](FirstOrderResults.v) proves the answer is the
reverse of the input.

The earlier [tuple traversal](RECURSIVE-TUPLES.md) builds the recursion
pattern into the evaluator. It still has the stronger automatic count
checker. This experiment lets the author choose the body and the
positions of calls. The two models agree on the full ordered traces
of join, split and rotate for all finite tuples
([FirstOrderBridge.v](FirstOrderBridge.v)).

## Try it

Use Coq 8.16.1 or 8.18.0 in this directory. The first-order language and
its proofs can be built independently. The bridge to the earlier language
is included in the [relational build](RELATIONAL-TARGETS.md#try-the-checker).

```sh
proofdir=$(mktemp -d)
cp FirstOrder*.v "$proofdir/"
(
  set -e
  cd "$proofdir"
  for m in Core Checker Frames Sound Depth Bindings Examples Results Checks
  do
    coqc "FirstOrder$m.v"
  done
  coqchk -bytecode-compiler yes -silent FirstOrderChecks
  coqtop -quiet <<'COQ'
Require Import FirstOrderChecks.
Import ListNotations.
Print reverseBody.
Eval vm_compute in check [reverse;append].
Eval vm_compute in verifyRequest [append] 0 [None;None;t [1;2]].
Eval vm_compute in evaluate [append] 0 [None;None;t [1;2]].
Eval vm_compute in oneResult [reverse;append] [1;2;3].
Eval vm_compute in oneResult [sum] [2;5;7].
Eval vm_compute in evaluate [reverseAcc] 0 [t [1;2];t [7];None].
Eval vm_compute in length (oneResult suffixLib [1;2;3]).
Eval vm_compute in check [rebuilt].
Eval vm_compute in check [rotate;joinOnly].
COQ
)
```

The first check gives `true`. The request selects the split mode and
the run produces three rows. The next answers are `[3;2;1]`, 14 and
`[2;1;7]`. Rotating a suffix gives ten rows. The last two checks give
`false`. Rebuilding the original input loses the decrease, and rotate
needs the split mode as well as the join mode.

A row includes the original arguments. `t xs` means a known flat tuple
of natural numbers, `n k` a known number, and `None` a fresh output.
`verifyRequest` checks the library and looks up a declared mode.
`evaluate` runs the code alone. It is also useful for observing an
unchecked program. A missing mode alone cannot change its execution.

## What is automatic

[FirstOrderExamples.v](FirstOrderExamples.v) contains the actual bodies.
The following definitions all pass the same executable checker.

| Relation       | What the body does                                                 | Result proved separately in Coq                       |
| -------------- | ------------------------------------------------------------------ | ----------------------------------------------------- |
| `append`       | One body, two directions, different decreasing arguments           | One concatenation or every cut, shortest prefix first |
| `reverse`      | Calls a previously checked relation after returning from recursion | Exactly the reversed tuple                            |
| `filterZeros`  | Chooses whether to wrap the recursive answer in a cons             | All nonzero elements, in order                        |
| `tupleLength`  | Adds one to the returned number                                    | Length of the input                                   |
| `sum`          | Adds the saved head to the returned number                         | Sum of the input                                      |
| `reverseAcc`   | Grows a second argument on each call                               | Reversed input followed by the initial accumulator    |
| `rotate`       | Calls the same definition first backwards and then forwards        | Every rotation in cut order, including duplicates     |
| `rotateSuffix` | Keeps one binding while another relation produces multiple answers | Every cut and suffix rotation in order                |
| `twiceTail`    | Makes two recursive calls on the same path and adds their results  | One numeric answer of value `2^n`                     |

[The checker](FirstOrderChecker.v) verifies **termination, absence of
faults, fully bound answers and their declared kinds**. It permits zero
answers. No successful check alone promises that any answer exists, or
that any two modes agree on multiplicities. In particular it does not
infer the last column. The theorems in [FirstOrderResults.v](FirstOrderResults.v)
identify the actual answers. The earlier tuple-specific agreement and
count theorems still apply within their original scope.

## Reading a body

Arguments occupy slots starting at 0. Every other slot is a fresh local
of that invocation. In a library the newest definition is first.
`Earlier 0` names its immediate predecessor. Passing arguments into a
call creates a fresh frame and returning installs the fresh outputs in
the caller. An output cannot occur twice in one call. Previously known
arguments may be shared.

For append, the first three slots are the prefix, suffix and whole.
The shared head is 3, the two tails are 4 and 5.

```coq
Definition appendBody :=
  Either (Then (nilAt 0) (eqAt 1 2))
    (Cons 0 3 4 (Cons 2 3 5 (Call Self [4;1;5]))).
```

The scoped equation `Cons z h t body` means `z = h :: t`.

- If `z` is known, match it before running the body. The empty tuple
  fails this branch. A nonempty tuple supplies its head and tail,
  checking any already known values.
- If `z` is fresh, run the body with it still fresh. For each success
  require a known numeric head and tuple tail, then construct or check
  the whole. No suspended equation is installed.

Thus in a join the outer cons takes apart the prefix, and the inner
one puts the result together. In a split the inner cons takes apart
the whole, and the outer one constructs the prefix. The clause order
and the body are identical. This is an explicit scoped operation.
Arbitrary equations elsewhere are still checked left to right.

[FirstOrderCore.v](FirstOrderCore.v) also supplies equality, literals,
natural addition, a zero or nonzero test, ordinary failure, ordered
choice and sequencing. Choice runs both alternatives from the incoming
bindings. Sequencing runs the continuation separately on each answer.
A mismatch of known values gives no answers. An illegal read gives a
fault, which a later failure cannot erase.

## Why the recursion terminates

A mode lists the kind and direction of every argument. It can designate
one input tuple as the measure. Joining decreases on argument 0,
splitting on argument 2. The checker records whether each known tuple
is the entry size, strictly shorter, or of unknown size. Taking a tail
of the entry tuple or of a shorter tuple gives a shorter tuple. Copying
a value into a fresh variable carries that fact with it.

At each `Self`, the checker finds a declared mode for the current
arguments and requires its designated argument to be strictly shorter
than the caller's measure. The callee may choose a different mode.
Calls to earlier definitions use their interfaces without a size
comparison. This allows a growing accumulator and permits multiple
recursive calls, even in sequence.

The interpreter uses one more than the largest incoming tuple length
as the unfolding budget for each new definition. Recursive calls consume
one level. Earlier definitions start with their own budget. There is
no fixed maximum length. `Limit` is observable on unchecked programs.

- [FirstOrderSound.v](FirstOrderSound.v) proves `body_sound` by following
  each concrete result through the abstract paths. `unfolding_sound`
  proves every declared direction simultaneously by induction on the
  available depth. `program_sound` lifts this to a library.
- [FirstOrderDepth.v](FirstOrderDepth.v) proves that any depth greater
  than the entry measure gives the same ordered answers in a checked
  call. [FirstOrderBindings.v](FirstOrderBindings.v) proves preservation
  of inputs and of unrelated caller slots.
- [FirstOrderChecks.v](FirstOrderChecks.v) proves `request_sound` for
  the executable request check. A selected mode guarantees that every
  result is an answer matching the complete vector of kinds. Neither
  `Limit` nor `Fault` can occur. [FirstOrderChecker.v](FirstOrderChecker.v)
  proves erasure of declarations by construction.

## What keeping a variable buys us

```text
rotateSuffix(z, result) if
    append(prefix, suffix, z),
    rotate(suffix, rotated),
    append(prefix, rotated, result).
```

On `[1,2,3]` the four possible prefix lengths give 4, 3, 2 and 1
answers respectively. With prefix `[1]`, the outputs are `[1,2,3]`,
`[1,3,2]`, `[1,2,3]`. The original prefix survives each call.
The [order and count proofs](FirstOrderResults.v) give
`(n+1)(n+2)/2` answers for every finite length, counting duplicate values.
The empty input gives one answer.

## Boundaries

- An unlisted direction, a non-decreasing self call, an open output or
  an unbound read can prevent certification. Failure to certify supplies
  no runtime counterexample. The inspector tracks kinds and decrease,
  so it can conservatively refuse a branch that only fails in reality.
- Existence and arity of callees are checked throughout the syntax.
  A syntactically valid call after `Fail` needs no reachable mode.
  [Negative tests](FirstOrderChecks.v) distinguish those two cases.
- Construction and calls return tuples of unknown relative size. The
  checker may lose a genuine decrease when a smaller tuple is rebuilt.
  It does not automatically infer structural facts from function results.
- The language supports finite flat tuples and naturals. There are no
  mutually recursive definitions, higher-order arguments, open answers,
  general unification, scheduling or infinite streams.
- This is an independent Coq language. The
  [Machine comparisons](sweeps/RELATIONAL.md#first-order-recursion)
  use nested pairs as lists. They test observations on finite examples.
  There is no parser or translation theorem connecting all Funl programs
  to these terms.
