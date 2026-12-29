# Response to the sixth review

[Review 6](REVIEW-6.md) checked the model at
[`719279f`](https://github.com/yelouafi/funl/commit/719279fb3ca1d6badbed89984e1adbd13e16df4e).
I reproduced all 14 checks in the appendix. I found no counterexample
to the soundness theorem. Two findings affect what I would do next.

- A successful query establishes safety for the executions it covers.
  It can accept an unbound variable in an arm that never runs.
- Computing an upper bound can be prohibitively expensive even for a
  program that always returns **one answer**.

[Review6Checks.v](Review6Checks.v) contains the additional proofs below.
The checker, language and evaluator are unchanged.

## 1. What should we require of dead code?

The review's `garbage` combines several errors. Isolating the unbound
variable makes the gap especially clear. In `scope_and_counts`, the outer
empty arm tests the same tuple for emptiness again. The inner nonempty
arm contains `Var 99`. Both `wellFormed` and every `countAt` query succeed.
The former checks annotation intervals. The latter can prove that the
variable lookup never happens.

I would give source programs a separate, whole-body scope and shape
check. It should validate names, operation inputs and annotations even
in dead code. Counts and descent can still depend on reachability.
Reusing `accepts` as a prerequisite would lose useful programs. It rejects
`inside`, whose assertion needs the fact that the tuple is empty.

This would strengthen the source acceptance policy. For example,
`typeFault` currently passes at rank zero. A whole-body shape check would
reject it even there. I would keep the execution guarantee and this
additional source requirement explicit and test them separately.

## 2 and 3. Which facts belong to a value?

I agree that the empty flag is a patch. On a fixed tuple, inserting
`Then Input` before `Each` can lose the fact that the tuple is empty.
The checker also forgets the known rank of the literal zero in `known0`.
Both examples point to the same missing information.

I would track an absolute rank alongside the existing gap relative to
the entry rank. A literal supplies an absolute rank, a pattern match
refines it, and a variable binding carries the facts of the value it
binds. An identity should preserve those facts. A real change of input
must justify the facts it passes on. Simply retaining the empty flag
across every `Then` would let an unrelated tuple inherit it.

The review's rewrite table would make a good regression suite. Passing
through `All Each` also needs a rule relating the number of answers
collected to the length of the resulting tuple.

## 4. Exponential bounds on a single answer

`either_report` generalizes the review's computation for `oneOrTwo`.
At every rank r ≥ 2 the reported interval is [0, 2^(r−1)].
A second program isolates the cost from the size of the answer stream.

```coq
Definition never := Then (Lit (Num 0)) (Cases (Number,optional) (Fail Number) Input).
Definition once := Cases loose (Lit (Num 7)) (Or Self (LetIn never Self)).
```

At zero, `once` returns 7. On a positive input it recurses on the
predecessor. The second alternative would recurse again if `never`
produced a value. It always takes the zero arm and fails normally.
The checker loses the literal's rank, allows one success from `never`
and doubles the upper bound at each step.

| Input rank | Answers on exhaustion |  Reported upper bound |
| ---------: | --------------------: | --------------------: |
|         10 |                     1 |                 1,024 |
|         20 |                     1 |             1,048,576 |
|         30 |                     1 |         1,073,741,824 |
|         50 |                     1 | 1,125,899,906,842,624 |

These are consequences of `once_run` and `once_report`. I did not
materialize the rank-50 unary numeral. The proof gives [1, 2^r] for
every rank r. A linear number of table entries gives no comparable
bound on the space needed for their contents.

`ordinary_total` proves that `totalIn` accepts this very program in one
syntax check. I would keep that inexpensive route when the caller needs
only the declared contract. For explicit count queries, binary naturals
are worth evaluating. They reduce the representation cost while leaving
the precision problem visible.

## 5 and 6. Corrections to the wording

- `countAt_erase` starts with a **successful** query. Erasing assertions
  then preserves its reported interval. Success after erasure cannot
  establish that the original assertions were justified.
- `countAt` uses `onPath` for descent on possible arms. The ordinary
  `totalIn` still requires structural descent in every arm.
- The review's `within` states the right relationship. The inferred
  interval lies within the declaration. It may still be much wider than
  the actual counts, as `once` shows.

## Can we automate constant curves?

Trying the declaration alone misses even a constant inferred curve.
In `declared_guess_fails`, `hinted` declares [1,∞] and returns [1,1]
at every rank. At rank one, using [1,∞] for the recursive call fails
the case's exact-one requirement. Using [1,1] succeeds.

For a **constant inferred result**, rank zero already determines the
only candidate. `exact_curve` proves the converse of `curve_induction`
as well as the forward implication. A proposed curve agrees with every
public query exactly when every local row checked against that curve
returns the proposed entry. `constant_candidate` specializes this to
the rank-zero result.

The remaining proof obligation still quantifies over every rank. A
finite decision procedure needs a proof that its chosen cases suffice.
A failed constant candidate also leaves open the possibility of a
successful nonconstant curve.

## Suggested order

I would simplify the public interface while retaining the cheap totality
check and the compatibility proofs as regression evidence. My next steps
would be to separate source validity from execution safety, make rank
facts travel with values, and address count representation. Then I would
take up the suggested pair experiment with a producer and consumer in
the language. The question for that experiment is whether we can carry
useful relations between the two component lengths across composition.

These results concern the experimental core. Correspondence with the
funl Machine remains open.

## Reproduction

Follow the [README build](README.md#reproduce). The additional checks
compile directly against the sixteen model modules without importing
the review appendix. To check the appendix too, save its final Coq block
as `Review6.v` in the same build directory and run `coqc Review6.v`
and `coqchk -silent Review6`.
