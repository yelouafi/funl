# What must a separately checked expression tell its caller?

This note describes the four-class baseline. The [ordered extension](ORDERED-ANSWERS.md)
reuses its circuits and resolves the opening example. For the reference
judgment, see [which interface differences a source context can observe](ANSWER-SETS.md#can-a-program-observe-every-interface-difference).

Suppose a library returns two answers. The public claim says `Any`, exactly
two. A client keeps only numbers. How many answers can it count on?

| Library expression             | Answers in order | Public claim | After keeping numbers |
| ------------------------------ | ---------------- | ------------ | --------------------- |
| `1 \| ()`                      | `1, ()`          | Any, two     | Exactly one           |
| `one{1 \| ()} \| one{() \| 1}` | `1, ()`          | Any, two     | Zero to two           |

The final column gives the **static** result. The first expression sends
one number and one tuple to the filter. The second sends two answers
whose individual classes are unknown because the rules forget order
inside each choice. Both programs actually give the client one number.

[Review 17, finding 4](REVIEW-17.md#4-the-public-type-still-does-not-determine-the-verdict)
shows that even all the public typings together miss this difference.
The new interface preserves it. A client can obtain the original
whole-program verdict from separately compiled parts.

## Try it

After the [build](README.md#reproduce), run in the proof directory.

```coq
From Coq Require Import List.
Import ListNotations.
Require Import DisciplineChecks Review15Checks InterfaceComposition.

Definition library := interfaceOf oneNum mixedAnswers.
Definition other := interfaceOf oneNum mixedViaFirst.
Definition numbers := interfaceOf oneNum FilterNum.
Definition client m := report (sequence m numbers) [] Number.

Eval vm_compute in certifies (client library) oneNum. (* true *)
Eval vm_compute in certifies (client other) oneNum.   (* false *)
Eval vm_compute in interfaceSame library other.      (* false *)
Eval vm_compute in checkSame oneNum (Or Input (Fail Tuple)) Input. (* true *)
```

Use the **same recursive contract** when compiling the parts. Here
`oneNum` promises one number on normal exhaustion. That assumption is
compiled into the treatment of `Self`. Changing the assumption requires a
new comparison. The [executable examples](InterfaceChecks.v) also cover
open terms, missing locals, multiplication by infinity and order.

## What the data means

A consumer table `k` has four entries. Each says what the client does with
one answer of that class. A library receives `k` and returns a table for
its four possible input classes. Reading that table with the identity
consumer `emit` gives the information used for public claims.

For example, `1 | ()` tells the caller to combine `k(Pos)` with
`k(Empty)` using the operation for ordered choice. This recipe is finite
even if the entries contain arbitrarily large numbers or infinity.
[ClassCircuit.v](ClassCircuit.v) represents recipes with six constructors.

| Circuit      | Meaning                                                    |
| ------------ | ---------------------------------------------------------- |
| `Read x`     | Use the consumer's row at class `x`                        |
| `Stop`       | No answers, possibly a cutoff                              |
| `Reject`     | No guarantee                                               |
| `Both a b`   | Combine both contributions, adding counts                  |
| `Branch a b` | Cover either outcome, taking the hull of the two intervals |
| `Scale n a`  | Multiply the counts by the fixed interval `n`              |

`Then` replaces each read in its producer with the corresponding circuit
of its consumer. `LetIn` keeps the input and uses the read to select a
local binding. Collectors such as `One` first run the argument's interface
at `emit`. Its resulting interval is now fixed. Consequently no circuit
needs to multiply two unknown counts.

Local environments can be arbitrarily long. Only a finite prefix can
matter for any expression. A tree records a table at each prefix, with
four children for the next local. Stopping early handles missing variables.
A leaf ignores further locals. `compile_width` proves that binders and
free indices are accounted for. The interface contains no source expressions.

## Precisely what is proved

| Result                                                   | Guarantee                                                                                                                                                   |
| -------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [`interface_correct`](ClassCircuit.v)                    | Evaluating the data equals `infer` for every environment and consumer.                                                                                      |
| [`compile_context`](InterfaceComposition.v)              | Each language context has an operation on interfaces. It works for any representation of the inserted term, including beneath binders and at multiple uses. |
| [`report_typing`](InterfaceComposition.v)                | Certifying the public report decides the original `Typed` judgment for the represented expression.                                                          |
| [`interfaceSame_iff`, `checkSame_iff`](ClassInterface.v) | Two interfaces agree exactly when they return identical tables on all environments and consumers. For compiled expressions this decides `sameTables q a b`. |
| [`interchangeable`](ClassInterface.v)                    | A positive comparison preserves every internal derivation, public typing and annotation decision in every expression context under that contract.           |

**The equality is static.** Swapping the arms of `Or` preserves the whole
interface and can change the first answer. The opening example goes in
the other direction, with identical executions and distinct interfaces.
A negative comparison says some table distinguishes the two. There is
no proof that every distinguishing table is expressible as a source
context. For rewrites that guarantee both static and operational equality,
use the [23 laws](DISCIPLINE.md#the-rewrite-contract).

## How equality can be decided

First compare the finite trees, following a shorter tree's leaf as far
as necessary. For each pair of circuits, the comparison must still cover
every consumer, including tables that no program generates.

1. Split on the finite choices of effect, answer category and whether the
   upper bound is finite. A row read by neither circuit can be ignored.
   There are at most eight remaining natural numbers, a lower and an
   upper endpoint per row. They are independent, even for raw inconsistent
   intervals.
2. For each such choice, [CircuitDecision.v](CircuitDecision.v) describes
   each endpoint by pieces. On each piece it is a sum of variables with
   fixed natural coefficients, or an infinite upper bound. Minima and
   maxima select a piece by comparing sums. Multiplication by infinity
   tests whether the other factor is zero.
3. [CountObservation.v](CountObservation.v) writes all eight numbers in
   binary, padding with zeroes. One column is eight bits. To compare
   sums, read the most significant column first. If their difference is
   `d`, the next difference is `2*d + contribution`. Each column has a
   bounded contribution. Once the difference exceeds that bound in
   either direction, later columns cannot reverse its sign. Clamping
   the difference there gives a finite machine. `encode` proves that
   every tuple of natural numbers has an encoding.
4. [FiniteObservation.v](FiniteObservation.v) combines the machines
   and explores reachable states until no new state is found.
   `universal_iff` proves that checking all reachable states covers
   words of every length. The product bound is computed lazily.
   Short counterexamples can end the comparison early.

The result is a finite representation with decidable **semantic**
equality. Different circuits can denote the same map. There is no
canonical spelling or efficiency guarantee. A tree can grow exponentially
with the highest free index, substitution can duplicate circuits, fixed
multipliers expand into repeated terms, and products of machines can
be large. Ordinary annotation checking still uses the existing algorithm.

## Why a fixed test suite cannot replace the proof

[`no_fixed_probes`](ConsumerBoundary.v) constructs two closed searches
for **any** finite list of consumers. The searches have the same runs.
Their tables agree on every consumer in the list, yet differ elsewhere.

Call the largest finite upper bound in the positive row of the list
`n`, using zero if there is none. The construction uses a case on
`one{0 | 1}`. Execution always picks zero. The static rules consider
both cases. For finite maxima `x` at zero and `y` at positive, the two
predicted maxima are

```text
A = max((n+1)*x, y)
B = max(A, x+y)
```

When `y <= n`, the added possibility cannot change the maximum. If
`x = 0` the sum is `y`, and otherwise the sum is at most `(n+1)*x`.
The proof covers the other fields, silence, unproved rows and infinite
bounds too. But `x = 1` and `y = n+1` give `n+1` and `n+2`.
The decision procedure can adapt to the particular circuits being
compared. No fixed sample of tables has that power.

## What changes with ordered answers?

The [ordered experiment](ORDERED-ANSWERS.md) adds a second interpretation
to the same circuit data. It distinguishes the first answers of swapped
choices and handles both filtered producers above. For that experiment,
use `orderedSame` to compare compiled interfaces. The original
`interfaceSame` compares only full effects and can equate programs with
different first answers.
