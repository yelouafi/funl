# What a clean world can miss at a fork

The [soundness claim](verify.md#what-proved-claims) is false. The smallest
example below needs no suspension, heap, higher-order argument or divergent
run. The problem is which work the Machine reaches.

## A fork the verifier sees

```
empty(r: any)<fails> := fail;
f(x: int)<succeeds>: empty := { (f[x] | 1); x = 0; x = 1 };
all{ f[0] }
```

Both functions are **proved**. The Machine returns `()`, the empty tuple of
answers. The parameter matched and the body gave zero results. In fact every
integer has this outcome.

| At the choice                     | Machine on 0                 | Verify on an unknown integer x                                        |
| --------------------------------- | ---------------------------- | --------------------------------------------------------------------- |
| Try later work on a scratch store | `0 = 0` holds, `0 = 1` fails | Each equality asks for a split. The scratch run leaves both pending.  |
| Decide the fork                   | Skip it and fail the branch  | Fork and start the left alternative                                   |
| Reach the recursive call?         | Never                        | Take `f[x]` as returning one result accepted by `empty`               |
| Finish                            | Collect zero answers         | `empty` rejects the fresh result. Discharge the entire integer world. |

For every other integer the first equality already fails. There is no need
to reason about what an infinite run would mean. Replacing the two equations
with `1 = 0` makes verify see the failure too and report **violated**.

In `src/machine.ts`, `failureAhead` treats an `assume` transition as work to
set aside. That's enough to decide that it hasn't found a failure. It gives
no evidence that a concrete run will enter the fork. In
`src/verify.worlds.ts`, `assumedInto` correctly finds no possible return
value. The invalid inference is from “this call cannot return as declared”
to “no finished execution of the enclosing search is represented here”.
The path to the call was never established.

This separates Lemma W of [the survey](verify-survey.md) from the step that
instantiates a clean world with an argument. Even if a wait-free **concrete**
run agrees with some sequential semantics that includes look-ahead,
instantiation of a clean **symbolic** run can change the decision to fork.
Ordinary left-to-right evaluation without look-ahead would recurse here. Adding
look-ahead to both sides still leaves the instantiation problem.

## A fork the verifier cannot see

Here the fork occurs inside a plain call.

```
empty(r: any)<fails> := fail;
loop(n: int)<succeeds>: empty := (loop[n] | fail);
f(x: int)<succeeds> := { loop[x]; fail };
all{ f[1] }
```

All three are **proved**. An isolated `loop[1]` keeps recursing on its first
alternative. Its partial correctness claim need never supply an answer.
But `all{f[1]}` finishes with `()`. A plain call puts the callee's work
in the caller's branch. At the fork in `loop`, the Machine sees the caller's
literal `fail` and skips the fork. Verify takes `loop[x]` by declaration,
so there is no fork at which to ask. No refinement of the scratch solver
alone could fix this example.

What happens to the rest of the search matters. With the same `loop`, each
of these replacements for `f` is also **proved**.

| Definition                                              | Machine on `all{f[1]}`             |
| ------------------------------------------------------- | ---------------------------------- |
| `f(x: int)<fails> := one{ (loop[x]; fail) \| 1 }`       | `(1,)`                             |
| `f(x: int)<fails> := one{ (loop[x]; fail) \| int(()) }` | stuck on the checked call of `int` |

Failing one branch lets `one` try the next. Discharging a world removes
both. The recursive argument in [verify.md](verify.md#why-taking-a-recursive-call-by-its-own-declaration-is-not-circular)
already mentions the cut case. Its words “and the world too” are the
missing premise. There is no shorter completed run of `loop[1]` to appeal
to here.

Run `npm test -- src/verify.clean.test.ts -t "a concrete fork"`. The
Machine observations are ordinary tests. Four expected failures ask that
verify withhold **proved**. Remove `.fails` as each case is fixed.

## A proof obligation for the next experiment

**Proposal only.** Keep verification by running. Start from a finite
concrete observation and ask which symbolic execution covers it. This is
the useful direction because extra symbolic executions can cost precision,
whereas a missing concrete execution costs soundness.

For each ground instance and each finite terminal observation of the
isolated call, require a surviving symbolic execution with the same
parameter outcome and, per successful match, the same ordered answers up to
instantiation, or the corresponding stuck outcome. Allow an explicit
“unknown” covering the observation, which prevents proof. Retain the
[higher-order proviso](verify.md#what-proved-claims). Keep the remaining
work of the branch (its continuation) and the enclosing searches in the
relation. A partial run discarded by `one` needs only its observed prefix.
Checking just a final count at each subcall loses what the caller can see.

At a visible fork let K be the pending work in that branch. Let S be the
concrete states represented there, and D the states in S where the Machine's
scratch check skips the fork. Two local obligations suffice for this decision.

- The symbolic **skip** case must cover D. Fail the current branch and
  resume its enclosing search.
- The symbolic **enter** case must cover S minus D. Fork into the ordered
  alternatives with K attached as usual.

The cases may overlap. They are alternative predictions about the scheduler,
so check each in its own copy of the whole world. Adding them as program
alternatives would add their answer counts. For the first example, splitting
the original world on `x = 0` and retrying the scratch check suffices.
Scratch-local variables must never escape into the original store. When a
decision cannot be justified, explore both possibilities or give up on
proof. A returned “no failure found” alone cannot certify entry.

At a call taken by declaration the same question arises for **hidden**
forks. A callee summary must cover its interaction with K. One necessary
case, in addition to normal return and ordinary failure, is that a fork
inside the omitted work can fail the branch by inspecting K before the
call returns. Keep that case independent of any result skolem or range
assumption. A search boundary limits what the scratch check can inspect.
A summary of an isolated call can be reused across such a boundary only
after establishing that the demanded observations and store agree there.

A small experiment would record two reasons for withholding proof, without
changing the Machine's scheduler.

1. A scratch decision lacks evidence that it is stable under instantiation.
2. A declaration or skipped ascription hides a possible fork with pending
   work that it hasn't been shown safe to ignore.

Measure these on the existing clean sweep, then recover precision by splitting
on stable questions and certifying simple cases such as a fork-free body.
Run the four examples above as a separate check. Vary the guard, move the
fork into a callee, and put a fallback after the branch. These variations
test different obligations.

This is a necessary part of a proof, not a sufficiency result. In particular
one must still show that the verification's extra check preserves the
relevant continuations, that summaries cover prefixes observed by searches,
and that the remaining primitive and solver steps preserve coverage.
Induction on finite concrete steps can justify a recursive hypothesis for
work actually performed. It cannot justify assuming a return from work
the concrete scheduler skipped.
