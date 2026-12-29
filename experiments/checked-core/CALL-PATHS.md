# Can an unknown number still identify a call?

Suppose a function `f` on numbers can give at most one answer. The answer
can be a number or a tuple. Search can also run out of unfolding depth,
including after giving an answer.

Consider three programs.

1. Check that `f(x)` gives a number. If it does, increment `f(x)`.
2. Check that `f(x)` gives a number. If it does, increment `f(0)`.
3. Obtain a number `y` from `f(x)`. Run program 1 on `y`.

The first is safe because both calls have the same argument. The second
can fault. For example, take input 1 and a function that gives a number at
1 and a tuple at 0. The third is safe for the same reason as the first.
We may never learn the magnitude of `y`, yet both uses still refer to it.

Run these queries after the [build](README.md#reproduce).

```coq
Require Import Core Review8Checks CallPaths SharedWorlds Review10Checks.
Eval vm_compute in decideOpen (guardedUse Self).    (* Some true *)
Eval vm_compute in decideOpen (guardedUse atZero).  (* Some false *)
Eval vm_compute in decideOpen dynamic.              (* Some true *)
Eval vm_compute in option_map input
  (witness defaults (program (guardedUse atZero))). (* Some 1 *)
```

## The promise

This experiment keeps the language and evaluator of [Core.v](Core.v).
It checks one open contract, with numeric input, no fixed arguments and
an optional answer of either kind. It assumes one arbitrary legal function
for `Self` throughout a body evaluation. A new unfolding can use a different
function. Local variables retain their ordinary lexical scope.

| Result       | What the proof says                                                                                                                            |
| ------------ | ---------------------------------------------------------------------------------------------------------------------------------------------- |
| `Some true`  | Every legal function and every numeric input give at most one answer and no demanded fault. Closing recursion preserves safety at every depth. |
| `Some false` | A particular legal function and input violate the open contract. The actual recursive definition may still be safe.                            |
| `None`       | The universal proof failed and the witness search found no verified counterexample.                                                            |

Ordinary failure is legal. A type error on a demanded path is a fault.
A cutoff leaves progress open. Neither termination nor productivity follows
from this check. [SharedWorlds.v](SharedWorlds.v) proves `decision_open`,
`decision_closed`, `decision_counter` and `replay`.

## One computation, two ways to ask about it

[CallPaths.v](CallPaths.v) compiles a body to a tree of questions.
A **world** supplies consistent answers to all those questions. A leaf
contains ordered answers, duplicates included, and a terminal observation.
A hole marks an unsupported operation. A cutoff records a real depth limit.
The operations on leaves implement ordered choice, sequencing, local
binding, first answer, collection and the singleton assertion.

[LinearKeys.v](LinearKeys.v) now translates the questions before the
checker explores them. The [feasibility note](FEASIBILITY.md) explains
which worlds this removes and gives the old and new verdicts side by side.
The keys are numeric expressions. They include the entry, constants, sums,
successors, predecessors and the number returned by a call at another key.
Looking up a call uses the same zero or successor decomposition as
`Cases`. This makes literal zero agree with a key known to be zero.
Rebuilding a positive number from its predecessor also recovers its call.
Each call asks whether the search pauses, whether there is an answer, and
if so whether it is a tuple. These questions distinguish six observations.
Two arms of `Or` share the answers to those questions. They can still
produce two copies of a value.

**For approval**, explore both answers to each new question and remember
the choice for the rest of that path. `allPaths_spec` proves that this
finite traversal covers exactly all abstract worlds. Every concrete
input and legal function induce such a world. `compile_sound` relates its
path to the original evaluator, including the numeric payloads. The proof
has no input bound.

**For refutation**, an abstract world alone is insufficient. Two different
keys can denote the same number. `witness` searches concrete worlds, and
`replay` proves the violation against the original evaluator. The default
suite uses inputs and exceptional keys from 0 through 2 independently.
For each pair it tries every combination of the six representative replies
at that key and everywhere else, 324 trials including duplicates. Numeric
replies use 0 and tuple replies use the empty tuple. This small default
bounds witness discovery alone. `decideWith` accepts any list of trials,
each carrying its own proof that the supplied function is legal.

**What remains for a solver?** `covered e` checks whether every path gives
a definite contract observation. When it holds, `encoding_exact` proves
that the open contract is equivalent to the absence of a violating trial
among _all_ legal functions and inputs. This quantification is unbounded.
The executable searches approximate it from opposite sides. No external
solver or solver correctness assumption is used.

## What survives rewriting

[Review 10](REVIEW-10.md) showed that the old checker could prove a case
split safe, then lose the proof when a trailing identity was added.
[PathLaws.v](PathLaws.v) proves the following laws on ordered results
in every world and local environment.

- Both units and associativity for sequencing and for ordered choice.
- An empty producer on the left of sequencing gives no answers.
- Sequencing distributes over a choice of producers.
- Binding a result and returning that variable is an identity.
- Repeated `One` or repeated `AssertOne` collapse. Duplicating an
  alternative inside `One` has no effect.

`verdict_in_context` lifts equality of these results through every
expression constructor, including under binders and repeated uses, to
equality of all three verdicts for any fixed trial suite. The proof
allows two trees to ask different questions in different orders.
It does not claim that any two programs with the same concrete behavior
receive the same verdict. A verdict alone also forgets the kind of answer
that a surrounding operation might demand.

## Where information and time still go

[Review10Checks.v](Review10Checks.v) tests the examples above, the review's
wrappers, regroupings and distribution, and the effect of arithmetic normalization.

| Example                                                                                | Observation                                                                                                                                               |
| -------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `sumGuard` checks a call at `(x+1)+x` and increments the result of a call at `x+(x+1)` | Coq proves universal safety separately. The original plan gave unknown. The normalized questions give the same call address and the checker now approves. |
| `wrongAfterTwo` faults starting at input 2                                             | Trials through 1 give unknown. Through 2 they find the fault.                                                                                             |
| `eachDead` visits an empty tuple                                                       | The new analysis treats tuple contents as opaque. The earlier `verify` proves this program safe.                                                          |

A tuple used as a call argument also yields a hole because the contract
constrains calls on numbers only. The new entry point stays separate from
[verify](SAFETY.md). `agrees_with_verify` proves agreement whenever both
checks give a definite verdict on this interface.

Repeated calls save branching. Twelve ordered calls at the same literal
key explore six leaves. With one, two, three and five distinct literal
keys the counts are 6, 21, 66 and 606. Each fresh key has three replies
that stop the search and three that allow it to continue. These are leaf
counts for full traversal, independent of elapsed time. Long answer lists
can also be expensive inside a single leaf.

The [parity example](FEASIBILITY.md#where-the-approximation-stops) shows
a remaining limit of the arithmetic proof. The
[related work](RELATED-WORK.md) on ordered sequences and
[remembered unknown applications](https://arxiv.org/abs/1507.04817)
informs the experiment. Its proofs apply only to this Coq core.
