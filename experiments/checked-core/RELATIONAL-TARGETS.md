# What should the verifier promise about a relation?

Try this in the [Funl debugger][twice].
How many answers would you expect from the two calls together?

```text
pick(x: any) := (x = 1) | (x = 2);
exists x { pick[x]; pick[x]; x }
```

The answers are **1, then 2**. The first call chooses a value for `x`.
The second call tests that same value. [Give the second call its own
variable][independent] and there are four answers. [Replace the 2 with
another 1][duplicate] and even the original program gives four answers,
all 1.

**I would make this the first test of a relational verifier.** Can we
check one definition in both directions, explain all three outcomes,
and tell a caller what is safe to assume without seeing the definition?

This is a paper exercise after [Review 21](REVIEW-21.md). The runnable
examples use the existing Funl Machine. The proposed verdicts below are
targets for a new experiment. [SetTyped](ANSWER-SETS.md) remains the
reference for the ground core. No language change is assumed.

## 1. What a caller gets

Start with ordinary choice. For `1 | 2` the existing core can promise
**exactly two numbers**. A caller can rely on the same promise for
`1 | 1`. Counts include duplicates. Neither promise says which number
comes first.

For `pick`, the caller also needs to know what happens to its variable.
A **mode** describes how an argument enters a call and what the caller
knows about it on each success. A fresh variable has no value yet. A
ground argument already has a complete value, even when the verifier
doesn't know which one.

| Entry to the same definition      | Promise to the caller                                         |
| --------------------------------- | ------------------------------------------------------------- |
| `pick(out Number)` with fresh `x` | Exactly two solutions. Each binds `x` to a number.            |
| `pick(in Number)` with ground `x` | Zero or one solution. The original value of `x` is preserved. |

Try replacing the last line with `pick[2]` or `pick[3]`. The former
succeeds once and the latter fails normally. The labels in the table
are proposed contracts, separate from Funl's `any` annotation.
Require every **accepted** goal in this finite experiment to finish safely.
In the recursive ground core, a lower count bound alone only applies when
search finishes normally.

### How to check the second promise

Imagine checking the body once for an arbitrary fixed number `x`.
Both alternatives see the same number. Count the answers **under the
same assumption** before combining the possibilities.

| Assumption       | `x = 1` | `x = 2` | Total | Total if both arms test 1 |
| ---------------- | ------: | ------: | ----: | ------------------------: |
| `x` is 1         |       1 |       0 |     1 |                         2 |
| `x` is 2         |       0 |       1 |     1 |                         0 |
| Any other number |       0 |       0 |     0 |                         0 |

Counting the arms independently gives 0 to 2 in both programs. The
table justifies 0 to 1 for the original and refutes it for the duplicate.
Both definitions still meet the fresh mode. A useful diagnostic for the
duplicate is **“With input 1, both alternatives succeed.”**

There is also a requirement on the language itself. For every number
`n`, testing `pick[n]` must agree with generating the answers and
keeping every occurrence of `n`, in order. Two independently written
implementations could meet both count promises and disagree on which
numbers succeed. Check this agreement for the whole proposed fragment.

## 2. What must happen inside a branch

**[A failed branch][isolation]** must give up its bindings.

```text
exists x { ((x = 1; x = 2) | (x = 2)); x }
```

The left branch fails normally. The right branch starts with a fresh
`x` and gives 2. The verifier should certify **one bound number**.

**[A successful branch][missing]** must supply the bindings its caller needs.

```text
exists x { ((x = 1) | 99); x + 1 }
```

The Machine gives 2 and then gets stuck. The second alternative succeeded
without binding `x`. The proposed verifier should reject the read with
**“The right alternative can reach `x + 1` with `x` still unbound.”**

The same distinction applies to types. A failed numeric equality gives
zero solutions. A demanded increment of a tuple fails the safety check,
even if a later goal would discard the result. A call such as
`pick[()]` lies outside the two proposed modes. The Machine happens to
give no answers there. The proposed contract gives no guarantee for it.

## 3. Where precision should stop

Use the original definition of `pick` above. Each row is a replacement
for its last line. First predict the answers, then compare what a caller
can prove if it sees only the two mode declarations.

| Caller                                           | Actual ordered answers     | Target count using only the indicated modes          |
| ------------------------------------------------ | -------------------------- | ---------------------------------------------------- |
| `exists x, y { pick[x]; y = x; x = y; (x,y) }`   | (1,1), (2,2)               | Exactly 2. An equality just established still holds. |
| `exists x, y { pick[x]; pick[y]; (x,y) }`        | (1,1), (1,2), (2,1), (2,2) | Exactly 4. Each fresh call gives two answers.        |
| `exists x, y { pick[x]; pick[y]; x = y; (x,y) }` | (1,1), (2,2)               | 0 to 4 using the two output calls and a filter.      |
| `exists x { pick[x]; pick[x]; x }`               | 1, 2                       | 0 to 2 using one output call and one input call.     |

With the body visible, require exact counts for all four rows. With
only declarations, the last two bounds are minimum goals for the checker.
There is a stronger argument for the **same** relation. If it generated
the same value twice, testing that value would succeed twice by mode
agreement. This contradicts the input maximum of one. So the two generated
numbers are distinct and each matches exactly once. Both rows give
exactly two answers. A first checker can leave that deduction for later.

Now [try two different relations][overlap]. This time hiding the bodies
really does rule out a stronger promise.

```text
pick(x: any) := (x = 1) | (x = 2);
keep(x: any) := (x = 2) | (x = 3);
exists x { pick[x]; keep[x]; x }
```

| Numbers offered by `keep` | Answers of the whole program |
| ------------------------- | ---------------------------- |
| 1 and 2                   | 1, 2                         |
| 2 and 3                   | 2                            |
| 3 and 4                   | None                         |

Every `keep` in the table meets **both** declarations. A caller seeing
only those declarations cannot promise even one answer here. The best
uniform interval is 0 to 2. A guarantee of exactly one for the middle
row would need more information about which values belong to each relation.

## 4. The destination is one definition of append

Here are the two clauses in mathematical notation. `cons(h,t)` adds
a head to a tuple.

```text
append([], ys, ys)
append(cons(h,xs), ys, cons(h,zs))  if  append(xs, ys, zs)
```

| Call                   | Ordinary contract to aim for                                | Stronger property to check separately                                                     |
| ---------------------- | ----------------------------------------------------------- | ----------------------------------------------------------------------------------------- |
| `append(in, in, out)`  | Exactly one solution binding the output to a tuple          | Its value is the concatenation of the inputs.                                             |
| `append(out, out, in)` | At least one solution, binding both fresh outputs to tuples | Every split occurs once, shortest prefix first. Length `n` gives exactly `n+1` solutions. |

For input `[1,2]` expect `([], [1,2])`, `([1], [2])`, then
`([1,2], [])`. Both modes should terminate on finite inputs. The
recursive call must see a shorter first tuple going forward and a
shorter third tuple going backward. Unfolding before inspecting the
known tuple can search forever.

The [Machine already runs a version backwards](../../docs/language.md#running-backwards).
The Coq [split specification](README.md#ordered-splits) uses a separate
program. Our future test is to **verify one definition in both modes**.
Return bindings for two distinct fresh variables. This example alone
doesn't require adding nested pairs as values.

## What I would build first

**Keep shape and count, add modes, and keep equality facts local.**
Give each argument entry and exit conditions and the whole goal one
count interval. Keep `Number`, `Tuple` and `Any` as public shapes for
now. Even exporting the core's four internal classes would still
group 1 and 2 together. The [loss at an opaque call](REVIEW-19.md)
remains a known cost.

Start with finite, nonrecursive numeric goals. Allow fresh variables,
equations with at least one ground side, ordered choice, sequencing and
reading the results. Give the checker two ways to use a definition,
by inspecting its body or by relying solely on its declared modes.
Treat additions and pairs in the examples as clients that read bound
numbers. No general arithmetic reasoning is needed.

- **Execution** passes a binding environment to the next goal for each
  solution. Each alternative starts from the same incoming environment.
  Keep answer order and duplicates.
- **Verification** tracks which variables are bound and which names
  denote equal values. For visible goals, distinguish the equality
  patterns among inputs and the finitely many literals in the program.
  Two inputs outside that list might be equal or different. Consider
  both cases. This gives the table above without a special rule for
  `pick` or a fixed cutoff for numbers.
- **Composition** sends each possible binding environment to its consumer
  before combining counts. Keep the [ground core's continuation idea](REVIEW-20-RESPONSE.md).
  The old soundness and rewrite proofs do not automatically extend to
  environments.

This is a smaller question than [general Verse equations](VERSE-CONSTRAINTS.md).
Funl can wait for a later binding. A left-to-right mode check would leave
such programs outside its verified fragment. It would report an unsupported
mode, without changing execution or treating suspension as zero answers.
Open answers, recursion, scheduling and the policy under `One` stay open.

### When to stop

1. Use sections 1–3 as acceptance tests, including duplicates, the leaked
   binding test, the unsafe read and the limits at hidden definitions.
2. Prove that checked goals terminate without an invalid operation or
   unbound read, keep their mode and count promises, and isolate alternatives.
   Prove agreement for unary relations checked in both modes.
3. Rerun the [ground laws and sweeps](README.md#reproduce) as regressions.
   Check applicable laws again on the new goals. Record which ones have
   no counterpart yet.
4. Do one adversarial review. Fix unsoundness or a missed acceptance
   criterion. Record other precision limits and move on to tuple patterns.

[twice]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwpleGlzdHMgeCB7IHBpY2tbeF07IHBpY2tbeF07IHggfQ
[independent]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwpleGlzdHMgeCwgeSB7IHBpY2tbeF07IHBpY2tbeV07ICh4LHkpIH0
[duplicate]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDEpOwpleGlzdHMgeCB7IHBpY2tbeF07IHBpY2tbeF07IHggfQ
[isolation]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZXhpc3RzIHggeyAoKHggPSAxOyB4ID0gMikgfCAoeCA9IDIpKTsgeCB9
[missing]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=ZXhpc3RzIHggeyAoKHggPSAxKSB8IDk5KTsgeCArIDEgfQ
[overlap]: https://yelouafi.github.io/funl/debugger.html?example=sharedChoice#program=cGljayh4OiBhbnkpIDo9ICh4ID0gMSkgfCAoeCA9IDIpOwprZWVwKHg6IGFueSkgOj0gKHggPSAyKSB8ICh4ID0gMyk7CmV4aXN0cyB4IHsgcGlja1t4XTsga2VlcFt4XTsgeCB9
