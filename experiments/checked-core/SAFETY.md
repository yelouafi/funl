# When can the verifier run out of evidence?

[Review 9](REVIEW-9.md) found three surprises without a recursive call.
A case returning zero on both branches, increment followed by predecessor,
and a choice with an empty tuple traversal could all lose a verdict.
The new result covers **every expression without recursive calls** on
numeric inputs, including ones that build and inspect tuples.

## Two questions for a definition

Use [`verify`](Safety.v) for the open safety contract and
[`count`](BinaryCounts.v) for the closed count at a particular numeric
input. Here are two queries about [the same body](RANKED-CALLS.md).

```coq
Eval vm_compute in verify 0 Number signature [] probe.  (* Some false *)
Eval vm_compute in count Any probe 2.                    (* Count 1 *)
```

The first asks whether **every** legal implementation of the calls makes
the body safe. The second asks about the actual recursive definition.
In `probe`, a legal replacement can cause a fault even though the actual
definition gives one answer at input 2.

### What does verify promise?

`verify key domain result fixedShapes body` checks one obligation.
For every matching input and fixed environment, assume the calls meet
the declaration. Does the body meet it too?

| Result       | Meaning                                                                                                                                     |
| ------------ | ------------------------------------------------------------------------------------------------------------------------------------------- |
| `Some true`  | Yes. Every demanded operation is safe, every answer has the promised shape, and the upper count holds. The lower count holds on exhaustion. |
| `Some false` | A legal implementation of the calls and an input violate that contract.                                                                     |
| `None`       | The available proofs leave the question open.                                                                                               |

An ordinary failed search produces no answers. It can meet an optional
contract. A demanded type error produces `Wrong` and violates even that
contract. A recursive search that continually reaches the depth limit
can pass safety. Progress remains a separate question. The semantic
obligation concerns demanded behavior. It leaves whole-body scope and
the validity of internal case annotations to a separate check.

`verify_open`, `verify_counter` and `verify_closed` prove these claims,
including safety at every unfolding depth after closing recursion.
The checker preserves every earlier `acceptsIn` approval for every
interface (`verify_includes`). Extra reasoning applies to numeric inputs
with no fixed arguments. On other interfaces a failed old check gives
`None`.

The key selects one literal for the [shared-call proof](SHARED-CALLS.md)
under the optional, either-kind result contract. Every definite
`openCheck` verdict at that key is preserved (`safety_includes_shared`).
Changing the key can affect whether the checker decides. Two definite
answers must agree (`verify_agreement`).

## Why a finite set of inputs works

Consider two producers, `x + 1` and `x + 0`. If all we keep is “a number”,
they look identical. Now demand exactly one predecessor. The first
producer always succeeds. At zero the second fails the assertion.
`join_alone_insufficient` in [Review9Checks.v](Review9Checks.v) proves
that a consumer restricted to the old producer summary cannot distinguish
the two. Joining the case arms at that point is too late.

[Symbolic.v](Symbolic.v) measures how many predecessor inspections a
computation can make along a dependency path. One numeric case costs
one. Choice takes the larger budget of its arms. Sequencing and binding
add their budgets, since a later test may inspect an earlier answer.

With budget d, keep numbers below d exact. Treat numbers at least d as
one class. For instance, with two predecessor inspections there are
three classes, represented by 0, 1 and 2. The last covers every number
from 2 onward. Increment and addition preserve the relation. A predecessor
consumes one unit of budget. Related tuples have equally many elements
and related entries in the same positions.

The comparison temporarily supplies `Cut` at every call. The theorem
`symbolic` relates the two resulting ordered searches, including faults
and cutoffs. Thus `representatives` justifies testing inputs 0 through d.
This is a finite partition of the input space. The checker evaluates
representatives and can still do expensive work at each one.

### Where uncertainty is possible

For numeric inputs and no fixed arguments, `uncertainty` proves that
`None` requires a representative at or below the computed budget whose
search ends in `Cut`. The body needs information from a call. This is a
necessary condition. Other evidence may still settle the obligation.

If every representative finishes without demanding a call, the safety
answer is definite and exact. That includes a terminal fault and
expressions like `One (Or Input Self)` that discard an unneeded call.
Equal open runs then give equal verdicts (`independent_decided`,
`independent_coherence`). In particular, `free_decided` rules out all
three call-free leaks in the review. The same evidence proves a repeated
guard emits k times its input-specific batch size at depth k
(`swept_repetition`).

## Why keep several proofs inside the judgment?

The old contract inference proves the safety of calling again on any
number that passes a filter. The shared table alone leaves this chain
unknown for **every** finite key list and input (`chain_unknown`). In
the other direction, shared observations can justify incrementing a
second call on the same input where the old check loses the connection.

Proofs can also compose. Take the predecessor of the incremented input,
then use that result in the repeated-call example. None of the old
contract check, the table or the representative sweep proves the whole
expression alone. The sweep proves that the first part always produces
one number. The table proves the continuation safe for any number.
`joint_success` checks acceptance of the composition.

**An open coherence gap remains.** Returning the result of that whole
expression through `Then mixedProof Input` changes acceptance to
`None`. The two bodies have equal ordered summaries and equal closed
runs at every depth (`mixed_boundary`). The composition rule can use a
call-independent singleton on its left. After regrouping, the left
side itself demands a call. This limits the proof search even when
the ordered algebra obeys the right-identity law. The older modules
remain as proof components and comparison baselines.

## Counting without expanding the search

The review's doubling definition has one answer at zero and repeats the
previous search twice on a successor. At input 1000 it has 2^1000
answers. The count needs only 1001 binary digits.

`count` first computes binary counts for supported rows. A choice adds
counts and a smaller call reads its saved count. The fast path also
covers numeric cases, simple producers, failure, first-answer selection
and successful singleton checks. `compact_projection` proves every such
count equals the ordered measurement. `doubling_count` proves the
formula for all inputs and `thousand` computes it in Coq.

General continuations can inspect values and order. Where counts alone
are insufficient, the query retains the ordered computation. If that
loses information, the first-call prefix can still decide, as for the
empty tuple traversal in the review. `count_preserves` keeps every
previously definite row. `count_total` proves a reported count exact
at depths above the input and safe at every depth. `NotBatch` rules
out a completed search of the requested shape at sufficient depth.
`Inconclusive` requires a demanded call (`count_uncertainty`).

The binary optimization does not bound the size of general ordered
searches. It also makes no change to the cost of enumerating call
assignments in the earlier per-input open analysis.
