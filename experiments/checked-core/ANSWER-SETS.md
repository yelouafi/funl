# What does a collector tell its caller?

Consider a search `d` that always gives one answer on a number. It gives
zero on inputs 0 and 1, and the empty tuple on larger inputs. A client
discards tuples, passes zero through and faults on a positive number.

| Input to `d` | Answer | Client result  |
| ------------ | ------ | -------------- |
| 0 or 1       | 0      | One zero       |
| 2 or more    | ()     | Normal failure |

The client is safe. Wrapping `d` in `One` changes no run. Yet the
[first ordered checker](ORDERED-ANSWERS.md) rejected the wrapped version.
When it had to name the class of `One d`, the smallest category it could
name was `Any`. That let a positive number reach the client in the analysis.

The new checker can name **zero or empty tuple**. It consults exactly
those two rows of the client. This also works through `AssertOne`, a call
or a local variable. A positive number in the actual set still exposes
the fault.

## Try it

After the [build](README.md#reproduce), run this in the proof directory.
The examples come from [Review 18](REVIEW-18.md).

```coq
Require Import DisciplineChecks Review18Checks SetCore.
From Coq Require Import List.
Import ListNotations Repros.

Eval vm_compute in checkOrdered oneNum [] Number (Then (One d) client) optNum.
(* false *)
Eval vm_compute in checkSets oneNum [] Number (Then (One d) client) optNum.
(* true *)
Eval vm_compute in checkSets oneNum [] Number (Then (One (Or n1 d)) client) optNum.
(* false *)
Eval vm_compute in atRow (analyzeSets oneNum (One d) [] (pack identityView)) Pos.
(* (Out (Mixed Low Low) single, Found (Mixed Low Low) true) *)
```

The public contract still says `Any` for the answer of `One d`. The
[interface](SetInterface.v) retains the information a client needs.
A separate call given only that public contract must still allow every
class in it.

## The rules

[OrderedRules.v](OrderedRules.v) defines the judgment independently of
the checker. Each row has the form

```text
Judge reading q locals input expression consumer result
```

The locals and input are individual classes. A consumer has one row per
class. The result pairs a guarantee about the whole search with a
guarantee about the first answer **after applying that consumer**.

| Construct               | How to derive its row                                                                                                  |
| ----------------------- | ---------------------------------------------------------------------------------------------------------------------- |
| `Input`, literal, local | Use the consumer row for the value's class. A missing local gives no guarantee.                                        |
| `Or a b`                | Add counts for the whole search. For the first answer, consult the right result only when the left might finish empty. |
| `Then a b`              | Derive a row for `b` at each input class. Use those rows as the consumer of `a`.                                       |
| `LetIn a b`             | Derive the rows for `b` with each possible new local, keeping the original input. Use that table for `a`.              |
| Numeric and tuple cases | Select a branch by the input class. Join the possibilities for the predecessor or head and tail.                       |
| `Self`, `Each`          | Repeat the relevant consumer rows according to the call contract or the bounds on a nonempty tuple.                    |
| `One a`                 | Derive `a` with the identity consumer. Pass its first result to the outer consumer.                                    |
| `AssertOne a`, `All a`  | Require evidence about the entire argument. Check the count or collect the numbers into a tuple.                       |

A row can have no guarantee for the full search and still have a safe
first answer. For instance, on an empty tuple, `One (Or 0 Inc)` returns
zero even though incrementing that input would fault. [SetChecks.v](SetChecks.v)
derives this example by the rules alone. Moving a filter that discards
the zero **inside** the collector can make the fault reachable.

Each internal judgment has one principal result. Weakening happens at
the public claim. For every matching assignment of input and local
classes, there must be a derivation whose whole result satisfies the
claim. For valid contracts, rejection means there is no such derivation.
A rejected program can still run safely.

The same rules have two interpretations.

- [OrderedDerivation.v](OrderedDerivation.v) uses the seven previous
  categories. `ordered_decision` relates these rules to the unchanged
  `checkOrdered`.
- [SetAnswers.v](SetAnswers.v) uses all 15 nonempty subsets of the four
  classes. Silence is separate. `set_decision` proves that `checkSets`
  decides `SetTyped` together with validity of the two contracts.

Union is exact **for the classes being joined**. Either argument may
already describe more answers than its program can produce. Both
interpretations share the same bounds, priority and evaluation rules.

## What the proofs guarantee

[SetMeaning.v](SetMeaning.v) gives both components a meaning for an
arbitrary consumer. For an accepted public claim, every demanded
operation avoids `Wrong`, every answer has the claimed shape, and every
observed prefix respects the upper bound. The lower bound applies on
normal exhaustion. A cutoff can occur before any answer. [SetSound.v](SetSound.v)
covers legal recursive calls and every finite observation depth.
Termination and productivity require separate evidence.

| Result                                   | Scope                                                                                                                                                          |
| ---------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [Retention](SetRefinement.v)             | Every earlier four-class and ordered typing carries over. The comparison works at arbitrary consumers.                                                         |
| [Composition](SetInterface.v)            | Every source context acts on finite interfaces, including under binders. Equality agrees with equality at all exact-set consumers.                             |
| [Substitution](SetSubstitution.v)        | Typed value substitution and one unfolding of a closed body checked at its own contract preserve typing.                                                       |
| [26 laws](SetLaws.v)                     | The earlier 23 and three from Review 18 preserve runs and both ordered observations in all contexts. The new judgment and checker agree across those rewrites. |
| [Demand and collectors](SetCollectors.v) | A guaranteed first answer after the consumer makes a later alternative irrelevant to `One`. Two further equations below hold for the set version.              |

The three added laws are

```text
One (Then a (One b))  = One (Then a b)
One (Or (One a) b)    = One (Or a b)
One (Or a (One b))    = One (Or a b)
```

The review's failing call and binder examples also have a general answer.
Once the producer supplies at most one answer by construction, the
outer `One` can move to the consumer.

```text
One (Then  (One a) b) = Then  (One a) (One b)
One (LetIn (One a) b) = LetIn (One a) (One b)
```

[push_first](SetCollectors.v) covers arbitrary `a`, `b` and contracts.
The key is that delivering the union of two sets to a client agrees
with consulting the client separately on the two exclusive branches.
This argument would fail if the union introduced a third class.

## What still costs or loses information

A set can be observed one class at a time by relabelling the answers.
Mark members of the class being tested with zero and all others with
one. This preserves count, order and demand. [AnswerSets.v](AnswerSets.v)
and [SetObservations.v](SetObservations.v) prove that such observations
distinguish the sets. This lets the new version reuse the old equality
procedure. The checker itself computes sets directly.

`setEqual` is a decision procedure with the same practical limitation
as `orderedEqual`. Even small examples with calls can take too long.
Ordinary annotation checking never runs it. [OrderedProbes.v](OrderedProbes.v)
and [SetProbes.v](SetProbes.v) rule out one shortcut. For **any fixed
finite list** of full consumers there are two programs with identical
runs that agree on the list and on every first demand, yet a source
client separates their public typings. This leaves open faster methods
that choose observations using the programs.

For the first observation there is a positive result. Each row has 32
possible first results, including absence and risk. [SetDemands.v](SetDemands.v)
constructs a closed source client for **any** assignment of those results
to the four input classes. If an abstract first demand distinguishes two
producers, this client inside `One` reproduces the distinction in the
internal first result. A coarse public contract may still hide it. The
corresponding question for arbitrary full consumers remains open.

The [regressions](SetChecks.v) keep the known limits visible. An
unknown positive predecessor still loses depth, two calls need not
agree, and `Each` forgets individual tuple elements. The older batteries
still accept 444 of 868 and 870 of 1,925. The collector examples exercise
a distinction those batteries miss.

[SetBattery.v](SetBattery.v) repeats the comparison on Review 18's 1,742
expressions. For 79 expressions, at least one sampled internal result
changes when we compare exact sets to the sets represented by the old
categories. No sampled public summary changes. Among pairs with matching
run fingerprints, no pair switches from equal to unequal sampled
observations or vice versa. These are tests on the listed consumers and
runs. The deeper collector examples above are outside that family.

This is a provisional static discipline for the Coq evaluator. It leaves
the baseline, the previous ordered checker and the funl Machine in place.
