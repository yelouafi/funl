# What should the verifier promise about a relation?

[Run this in the Funl debugger][twice]. How many answers should the
two calls give together?

```text
pick(x: any) := (x = 1) | (x = 2);
exists x { pick[x]; pick[x]; x }
```

**1, then 2.** The first call chooses a value for `x`. The second tests
the value it received. [Give the second call its own variable][independent]
and there are four answers. [Replace the 2 with another 1][duplicate]
and even the original program gives four answers, all 1.

Our first milestone is to **check one definition as both a generator
and a test**. The owner accepted [nine recommendations after Review 22](../../docs/departures.md#relational-experiment).
This revision proposes how to apply them and is open for review.
The examples run on today's Machine.
The judgments below are design targets. [SetTyped](ANSWER-SETS.md)
remains the reference for the ground model.

## 1. What a mode promises

A **mode** says how each argument enters a call and what each solution
gives back. A fresh variable has no value. A ground input already has
a complete value, even when the verifier doesn't know which one.

| Mode               | Promise for every permitted call                                                        |
| ------------------ | --------------------------------------------------------------------------------------- |
| `pick(out Number)` | With a fresh variable, give exactly two solutions. Each binds the variable to a number. |
| `pick(in Number)`  | With a ground number, give zero or one solution. Preserve the input.                    |

Keep the public shapes `Number`, `Tuple` and `Any`. Only `Number` is
needed in this first experiment. Give each argument a mode and shape,
and the whole goal a count interval. Count duplicates. The `any` in
the runnable examples is Funl syntax. Try `pick[2]` and `pick[3]`.
The first succeeds once, the second fails normally.

To check the input promise, count both arms under the **same assumption**
about the input. Then take the lowest and highest totals across rows.

| Input            | `x = 1` | `x = 2` | Total | Total if both arms test 1 |
| ---------------- | ------: | ------: | ----: | ------------------------: |
| 1                |       1 |       0 |     1 |                         2 |
| 2                |       0 |       1 |     1 |                         0 |
| Any other number |       0 |       0 |     0 |                         0 |

Both bodies pass the output promise. The duplicate fails the input
promise. The diagnostic is **“With input 1, both alternatives succeed.”**
Its four answers in the opening example come from two choices followed
by two successful tests per choice.

### The guarantee that connects the modes

Consider a generator giving `[1,1]` and a test succeeding once on 1
and never otherwise. Each meets its count promise. They disagree about
how often 1 occurs.

**Mode agreement** is an additional proof obligation. Start from a
checked mode and fix some of its fresh outputs to known inputs. If the
more specific mode is also checked, its answers must be exactly the
original answers matching those inputs, in the same order and with every
duplicate. Compare the complete argument values on each success, hiding
locals. For example, fixing the first argument to 1 must give

```text
(1,2), (2,9), (1,2), (1,1)    →    (1,2), (1,2), (1,1)
```

This is a theorem we want for the fragment, including calls to other
checked relations. A client can use it across a hidden definition only
when both modes are certified together, or when their agreement is an
explicit assumption. Two independent declarations supply no such evidence.

For `pick`, two equal generated values would make the test succeed
twice on that value. **The two numbers must therefore be distinct.**
The proof uses agreement and both rows of the contract.

## 2. What can be checked

Start with finite numeric relations and an acyclic call graph. Build
goals from success, failure, fresh locals, equations, calls, sequencing
and ordered choice. A solution consists of bindings. In the examples
a discarded literal like `99` succeeds once without binding anything.
Pairs display several bindings and `x + 1` tests a numeric read.

- An equation has a variable on one side and a number literal or an
  already bound variable on the other. Either orientation works. Bind a
  fresh variable once. If both sides are known, unequal numbers give no
  solution. Two fresh variables cannot yet be linked.
- Work left to right. Each solution passes its bindings to the next
  goal. Both alternatives start from the same incoming bindings.
  Enumerate all left solutions before the right ones.
- Each successful return must bind every promised output. A read must
  have its value when reached. Failure owes no output. Reject an invalid
  read even if later work would fail.

### A failed branch and a missing binding

[This program][isolation] must check at exactly one number, 2. The
failed left branch gives up its binding of `x`.

```text
exists x { ((x = 1; x = 2) | (x = 2)); x }
```

[This one][missing] gives 2 and then gets stuck on the Machine.

```text
exists x { ((x = 1) | 99); x + 1 }
```

Reject it with **“The right alternative can reach `x + 1` with `x`
still unbound.”** Replacing the final read with `x` still violates a
ground output promise. The Machine returns 1 and an unbound variable.
The body `(x = 1) | 99` itself must fail certification for `out Number`
even without a caller that reads `x`.

### Two outputs must be distinct variables

```text
edge(x: any, y: any) := (x = 1; y = 2) | (x = 2; y = 1);
exists x,y { edge[x,y]; (x,y) }
```

| Mode       | Count for any permitted inputs | Example on the Machine                             |
| ---------- | ------------------------------ | -------------------------------------------------- |
| `out, out` | Exactly 2                      | [Two fresh variables][edge] give (1,2), then (2,1) |
| `in, out`  | 0 to 1                         | `edge[1,y]` binds `y` to 2                         |
| `out, in`  | 0 to 1                         | `edge[x,1]` binds `x` to 2                         |
| `in, in`   | 0 to 1                         | `edge[1,2]` succeeds once and `edge[1,1]` fails    |

[Passing the same fresh variable twice][alias] gives **zero** answers.
`edge[x,x]` asks for a row whose two values coincide. Applying the
two-output count here would be unsound. Require pairwise distinct fresh
variables for output positions. Distinct variables may still receive
the same value. Known inputs can repeat.

Report the shared fresh call as **unsupported**. The programmer can
[generate with two variables and test equality][diagonal]. Require an
exact zero for that program with transparent `edge`. In a
[Machine check](sweeps/RELATIONAL.md) over 81 two-row relations, this
explicit test agreed with sharing in every run. The shared call gave
zero answers for 36 relations, one for 36 and two for nine.

## 3. What crosses a call

**A declared relation exposes only its checked contract** even if its
source is nearby. A transparent relation exposes a summary of its
ordered alternatives and their equality conditions. The programmer
chooses visibility. The verifier cannot switch when a proof fails.

Each row below replaces the last line of the opening program. Require
exact counts for these four transparent examples. For declared calls the
last column gives the bounds the first checker should at least establish.

| Caller                                           | Ordered answers            | Transparent | Declared |
| ------------------------------------------------ | -------------------------- | ----------: | -------: |
| `exists x, y { pick[x]; y = x; x = y; (x,y) }`   | (1,1), (2,2)               |           2 |        2 |
| `exists x, y { pick[x]; pick[y]; (x,y) }`        | (1,1), (1,2), (2,1), (2,2) |           4 |        4 |
| `exists x, y { pick[x]; pick[y]; x = y; (x,y) }` | (1,1), (2,2)               |           2 |   0 to 4 |
| `exists x { pick[x]; pick[x]; x }`               | 1, 2                       |           2 |   0 to 2 |

In the first row a local equality survives both reads. The last two
bounds allow a checker that treats a test as optional per solution.
For a jointly certified `pick`, distinctness implies exactly two in
both rows. Automating that deduction can wait.

### One relation calling another

[Try the intersection][overlap]. Here is the same query inside a
[third relation][meet].

```text
pick(x: any) := (x = 1) | (x = 2);
keep(x: any) := (x = 2) | (x = 3);
meet(x: any) := (pick[x]; keep[x]);
exists x { meet[x]; x }
```

A candidate transparent summary for `pick` is the ordered list
`[x=1, x=2]`. For `keep` it is `[x=2, x=3]`. Supply the same argument
to both. Try each second constraint for each first one, discarding
contradictions. Only `x=2` survives. This example needs the facts of
both definitions. They can travel in summaries without reopening
either body. Preserve repeated entries and rename private names on
each use.

| Numbers offered by `keep` | Ordered answers with transparent callees | Guaranteed count with declared callees |
| ------------------------- | ---------------------------------------- | -------------------------------------- |
| 1 and 2                   | 1, 2                                     | 0 to 2                                 |
| 2 and 3                   | 2                                        | 0 to 2                                 |
| 3 and 4                   | None                                     | 0 to 2                                 |

All three versions of `keep` satisfy the same contracts, including
agreement. Require exact counts for transparent generation in the
table. With declared callees the best uniform interval is **0 to 2**.
For `meet(in)` require an upper bound of one in either setting.
If `meet` itself declares 0 to 2 for generation, a caller must respect
that boundary even in the middle case.

## 4. Where the first checker stops

**Reject** a mode violation or a count refuted by an example. Report
**unsupported** for a feature or calling convention outside this trial.
A count the checker cannot establish or refute is **unproved**.
Keep all three separate from normal failure, which gives zero solutions.
Here `x` starts fresh unless stated otherwise.

| Example                                   | Machine                            | Required report                                                                              |
| ----------------------------------------- | ---------------------------------- | -------------------------------------------------------------------------------------------- |
| `x + 1 = 3`                               | Stuck                              | Unsupported equation. A literal on the right cannot make an expression on the left bind `x`. |
| `y = x; pick[x]; pick[y]` with both fresh | (1,1), (2,2) when both are read    | Unsupported link between two fresh variables.                                                |
| `y := x + 1; x = 2; y`                    | 3                                  | Reject the read before its binding. The Machine can wait.                                    |
| `pick[()]`                                | No answers                         | Unsupported input shape.                                                                     |
| `(() + 1; fail)`                          | No answers                         | Reject the invalid numeric read.                                                             |
| `p(x) := (x < 3; x)`                      | Fresh call stuck, input 1 succeeds | No generating mode. Comparisons are outside the first checker even on inputs.                |
| `pick[x]; y = x + 1; pick[y]; (x,y)`      | (1,2)                              | Unsupported arithmetic feeding another goal. Forgetting the sum would give only 0 to 2.      |

Leave collectors out entirely. The [review's runs](REVIEW-22.md#appendix-runs)
show why scope matters. `exists x { one{ pick[x] }; x }` gets stuck
because the search cannot bind an outer variable. Moving `exists` inside
`one` gives 1. With `all` the corresponding outcomes are stuck and
`(1,2)`. The ground model's policy on faults beyond the first answer
remains a separate open question.

### What we reuse

The [current verifier](../../docs/verify.md#what-verify-does) already
splits an unknown input into cases called worlds. With `x: int` and
`<decides>` it proves the known-input `pick` and reports the duplicate
at 1. The [review's caller on a fresh variable](REVIEW-22.md#1-two-pieces-of-earlier-work-are-not-cited)
is inconclusive. Checking that caller is the new test.

The [survey's Design A](../../docs/verify-survey.md#design-a-a-moded-determinism-judgement-mercury-style-static)
tracks bindings, counts and possible waits. Funl adopted Design B.
For this independent experiment we accept the cost of static, sequential
rules. Some programs that run after waiting are excluded. We add
per-mode promises for fresh arguments, exact finite counts such as two,
equality cases and a proof obligation connecting modes. The Machine is a
comparison point. No proof depends on the survey's conjectured Lemma W
or on reproducing the [scheduler's decisions](../../docs/verify-forks.md).

Keep the [ground model's idea of passing answers to a consumer](REVIEW-20-RESPONSE.md).
Now pass binding environments. The four ground classes merge 1 and 2.
Instead, separate equality patterns among inputs and the literals exposed
by transparent summaries. Two inputs and two distinct literals already
give ten cases. Classifying each input as first literal, second or
other gives nine. When both are other they can still be equal or
unequal, so split that case in two. Cases can multiply quickly. Keep
order **within** each case. An interval alone loses it. The old tables,
laws and interface proofs do not automatically carry over.

## 5. When to stop

1. Check the examples in sections 1–4, including both visibility choices,
   the four modes of `edge` and the negative reports. [Replay the comparisons](sweeps/RELATIONAL.md).
2. Prove safety and the mode and count promises for every permitted
   entry. Every accepted goal finishes, preserves ground inputs, binds
   its outputs and avoids invalid operations and unbound reads. Finiteness
   follows from finite choice and acyclic calls. Prove mode agreement
   under the stated hypotheses.
3. Prove isolation. For any starting environment `s`, the solutions of
   `A | B` are the ordered concatenation of running `A` from `s` and
   running `B` from that same `s`, even if `A` bound variables before
   failing. In a sequence, start the continuation separately from
   each solution. No later branch sees its sibling's changes.
4. Use these seven regressions for the new goals. Compare ordered bindings
   and mode/count verdicts for operands drawn from `skip` (one unchanged
   solution), `fail`, `x = 1`, `x = 2` and the two visibilities of `pick[x]`.
   Start `x` fresh or ground. Check ground runs at 1, 2 and 3.
   Separately rerun the [ground build and sweeps](README.md#reproduce)
   for the 33 laws and Reviews 19–21.
5. Do one adversarial review. Fix soundness failures and missed acceptance
   tests. Record other precision limits and move on.

```text
A | fail          = A                 fail | A          = A
A ; skip          = A                 skip ; A          = A
(A | B) | C       = A | (B | C)
(A ; B) ; C       = A ; (B ; C)
(A | B) ; C       = (A ; C) | (B ; C)
```

## 6. What remains before append

The destination is one relation with these two clauses. `cons` adds a
head to a tuple.

```text
append([], ys, ys)
append(cons(h,xs), ys, cons(h,zs))  if  append(xs, ys, zs)
```

| Mode           | Contract                                                              | Further property                                                           |
| -------------- | --------------------------------------------------------------------- | -------------------------------------------------------------------------- |
| `in, in, out`  | Exactly one solution binding the result tuple                         | The result concatenates the inputs.                                        |
| `out, out, in` | At least one solution binding two distinct output variables to tuples | Every split once, shortest prefix first. Length `n` gives `n+1` solutions. |

For `[1,2]` expect `([], [1,2])`, `([1], [2])`, `([1,2], [])`.
The [documented Machine program](../../docs/language.md#running-backwards)
is a two-argument function on nested pairs. Review 22 also runs a
three-argument relation on that representation. The Machine's
[check ahead of a fork](../../docs/departures.md#the-check-ahead-of-a-fork)
lets even the call-first version finish where leftmost unfolding can
diverge. Flat tuple addition run backwards gets stuck.

In the Coq model two output bindings could hold flat tuples. We still
need patterns for arbitrary lengths, a way to handle partially known
values such as `cons(h,t)` with fresh parts, and separate recursive
contracts. Prove descent on the first tuple going forward and the
third going backward. Exact counts need [length information](README.md#size-indexed-cardinality).
The existing [ordered splits](README.md#ordered-splits) use a separate
program.

[twice]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwpleGlzdHMgeCB7IHBpY2tbeF07IHBpY2tbeF07IHggfQ
[independent]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwpleGlzdHMgeCwgeSB7IHBpY2tbeF07IHBpY2tbeV07ICh4LHkpIH0
[duplicate]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDEpOwpleGlzdHMgeCB7IHBpY2tbeF07IHBpY2tbeF07IHggfQ
[isolation]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZXhpc3RzIHggeyAoKHggPSAxOyB4ID0gMikgfCAoeCA9IDIpKTsgeCB9
[missing]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZXhpc3RzIHggeyAoKHggPSAxKSB8IDk5KTsgeCArIDEgfQ
[overlap]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwprZWVwKHg6IGFueSkgOj0gKHggPSAyKSB8ICh4ID0gMyk7CmV4aXN0cyB4IHsgcGlja1t4XTsga2VlcFt4XTsgeCB9
[edge]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZWRnZSh4OiBhbnksIHk6IGFueSkgOj0gKHggPSAxOyB5ID0gMikgfCAoeCA9IDI7IHkgPSAxKTsKZXhpc3RzIHgseSB7IGVkZ2VbeCx5XTsgKHgseSkgfQ
[alias]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZWRnZSh4OiBhbnksIHk6IGFueSkgOj0gKHggPSAxOyB5ID0gMikgfCAoeCA9IDI7IHkgPSAxKTsKZXhpc3RzIHggeyBlZGdlW3gseF07IHggfQ
[diagonal]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZWRnZSh4OiBhbnksIHk6IGFueSkgOj0gKHggPSAxOyB5ID0gMikgfCAoeCA9IDI7IHkgPSAxKTsKZXhpc3RzIHgsIHkgeyBlZGdlW3gseV07IHggPSB5OyB4IH0
[meet]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwprZWVwKHg6IGFueSkgOj0gKHggPSAyKSB8ICh4ID0gMyk7Cm1lZXQoeDogYW55KSA6PSAocGlja1t4XTsga2VlcFt4XSk7CmV4aXN0cyB4IHsgbWVldFt4XTsgeCB9
