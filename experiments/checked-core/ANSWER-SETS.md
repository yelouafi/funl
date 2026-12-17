# What does a collector tell its caller?

**`SetTyped` is the reference typing judgment for the Coq experiment.**
[SetCore.v](SetCore.v) exports the rules, their soundness proof and
`checkSets`, which decides the judgment for valid contracts. The earlier
checkers serve as comparisons. The Coq evaluator defines execution.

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

The reference judgment can name **zero or empty tuple**. It consults
exactly those two rows of the client. This works through `AssertOne`
and a local variable too. A positive number in the set still exposes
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

The [internal interface](SetInterface.v) keeps the two classes. A
public contract can say only `Any` here. A call to `Self` checked at
`(Any,single)` can supply a positive number, so `Then Self client` is
rejected even when `d` meets that contract. Inlining `d` lets the checker
see the smaller set. [Review19Checks.v](Review19Checks.v) checks this
example and shows how `All` can lose the class of a tuple element.

## The rules

The definition consists of the [rules](OrderedRules.v) with the
[operations of `setReading`](SetAnswers.v). The operations are ordinary
mathematical functions on the two observations. For example, `addFirst`
defines which answer can come first when both alternatives may run.
The soundness laws constrain those functions. The chosen functions
determine the exact precision of the reference judgment.

Each row has the form

```text
Judge reading q locals input expression consumer result
```

The locals and input are individual classes. The abstract continuation
is a table with **four entries**, one summary for each possible class
of the next answer. The producer can use that table without inspecting
the consumer's source. Each entry describes the whole search and the
first answer **after applying that consumer**. The table has a fixed
size even though its count bounds can be arbitrarily large or unbounded.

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
the zero **inside** the collector can make the fault reachable. This
policy for code beyond the demand of `One` remains provisional.

`intrinsic_principal` proves directly that every internal judgment
has exactly one result. For `Then` and `LetIn`, four derivations of
the body give the intermediate consumer. Two derivations must agree
at each entry, so they determine the same table. This proof precedes
the definition of `solveRows`. The solver constructs a derivation
(`solved`), and the same uniqueness lemma (`row_unique`) proves it
found the required row. The decision and interface proofs can then
use `judge_exact` to compute that result.

Weakening happens at the public claim. For every matching assignment of input and local
classes, there must be a derivation whose whole result satisfies the
claim. For valid contracts, rejection means there is no such derivation.
A rejected program can still run safely.

The reference interpretation is `setReading`. To see what changed, the
same rules can also be read using the older categories.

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

The input and locals must have their declared shapes, and calls to
`Self` must respect their contract. Under those assumptions an accepted
claim guarantees that every demanded operation avoids `Wrong`, every
answer has the claimed shape, and every observed prefix respects the
upper bound. The lower bound applies on normal exhaustion. A cutoff can
occur before any answer. Termination and productivity require separate
evidence.

**Why trust the rules?** A row always exists, even for incrementing a
tuple. The question is what that row guarantees. [Review 19](REVIEW-19.md)
gave a dummy interpretation with a single row that promises one number
for every expression. A solver can compute that row perfectly and still
certify an expression that faults.

[ReadingSound.v](ReadingSound.v) states ten obligations in `SoundReading`.
Each connects a row operation to what the evaluator actually does. For
example, appending two searches must describe their ordered concatenation.
Joining exclusive cases must cover either case. The designated `badRow`
must allow every trace, including `Wrong`, so its public promise cannot
guarantee safety. This rules out the dummy interpretation
([`junk_fails_laws`](Review19Checks.v)). Assigning every row the
meaning “all traces” would force every public result to be
`Unproved` and make every public typing impossible
([`vacuous_types_nothing`](ReadingSound.v)).

1. `judge_sound` proves the guarantee by induction on a derivation.
   At `Then a b`, the proof for `b` supplies precisely the consumer
   required by the proof for `a`. At `LetIn`, each answer extends the
   local assignment separately.
2. [SetRuleSound.v](SetRuleSound.v) proves all ten obligations for
   [the two observations](SetMeaning.v) of the reference rules and also
   for the earlier seven categories. `set_judge_direct` covers arbitrary
   consumers. `set_typing_direct` covers every legal implementation of
   `Self`. `set_recursion_direct` covers every finite unfolding depth,
   including fixed arguments.
3. The separate `set_decision` theorem connects the rules to `checkSets`.
   The direct soundness proofs use neither the solver nor the circuit
   representation. [SetSound.v](SetSound.v) retains the earlier proof
   through circuits.

| Result                                   | Scope                                                                                                                                                             |
| ---------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [Retention](SetRefinement.v)             | Every earlier four-class and ordered typing carries over. The comparison works at arbitrary consumers.                                                            |
| [Composition](SetInterface.v)            | Every source context acts on finite interfaces, including under binders. Equality agrees with equality at all exact-set consumers.                                |
| [Substitution](SetSubstitution.v)        | Typed value substitution and one unfolding of a closed body checked at its own contract preserve typing.                                                          |
| [33 laws](SetCases.v)                    | The [26 earlier laws](SetLaws.v), six collector laws and sequencing through numeric cases preserve runs, both observations, typing and verdicts in every context. |
| [Sharing](SHARING.md)                    | Sharing across alternatives and sharing across consecutive bindings preserve approvals under different sufficient conditions.                                     |
| [Comparing approvals](SetClaims.v)       | At fixed input and local shapes and a fixed call contract, a lost output claim can be found by testing at most three claims.                                      |
| [Demand and collectors](SetCollectors.v) | A guaranteed first answer after the consumer makes a later alternative irrelevant to `One`. Two further equations below hold for the set version.                 |

## Which rewrites hold in both directions?

The three laws added in Review 18 concern the first answer.

```text
One (Then a (One b))  = One (Then a b)
One (Or (One a) b)    = One (Or a b)
One (Or a (One b))    = One (Or a b)
```

[Review 20](REVIEW-20.md) proposed moving `One` through a numeric case
split. [SetCases.v](SetCases.v) proves the whole family. For each of
`One`, `AssertOne` and `All`, write `K` for that collector.

```text
K (Cases t z s)       = Cases t (K z) (K s)
K (TupleCases t z s)  = TupleCases t (K z) (K s)
```

Exactly one branch runs on a matching input. The static operation for
each collector respects the join of those possibilities. `coherence32`
closes the six laws and the earlier 26 under source contexts, symmetry
and transitivity. [Review 21](REVIEW-21.md) proved one more law.

```text
Then (Cases t a b) c = Cases t (Then a c) (Then b c)
```

The consumer `c` gets each branch's answer in the original local scope.
`coherence33` includes this law and the previous 32 for the reference
judgment. A tuple split introduces a local for the head. Moving `c`
under that binder without adjusting its free variables can change the
result ([`schema20_capture`](Review20Checks.v)).

The failing call and binder examples from Review 18 also have a general answer.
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

## If the checker proves exactly one answer

[SingleAnswer.v](SingleAnswer.v) incorporates the proof from Review 19.
Suppose `SetTyped q G x e (t,single)` holds at a valid call contract.
On every input and local assignment covered by that typing, **every
consumer gets the same row** from `e`, `One e` and `AssertOne e`.
This is `typed_single_collectors`. It covers both the full and first
observations. It says nothing about rows outside the declared domain.

There is a precise limit to this law at execution time. With the same
legal implementation of `Self`, a search meeting that contract has only
three possible traces. Here `v` has the promised shape.

| Search               | `One`               | `AssertOne`         |
| -------------------- | ------------------- | ------------------- |
| Cut before an answer | Cut                 | Cut                 |
| Give `v` and finish  | Give `v` and finish | Give `v` and finish |
| Give `v` and cut     | Give `v` and finish | Cut                 |

`single_trace` proves the classification. `typed_single_runs` proves the
last row is the only way the three can disagree. `One` can stop after
the answer. `AssertOne` needs to see the end to rule out a second answer.

The last row really occurs. [CollectorCut.v](CollectorCut.v) uses this body.

```text
loop = Then (Lit (Num 0)) (Or Input (Then Self (Fail Number)))
```

It returns zero, then recurses and discards anything the call produces.
Use each of `loop`, `One loop` and `AssertOne loop` as its own recursive
definition. All three check at `(Number,single)` and agree in every
public typing test below. On input zero at every positive unfolding depth,
their executions follow the last row. This is why the collector result
is a typing law and cannot be added to the 33 run-preserving laws.

## Can a program observe every interface difference?

Yes, through **typing**. Fix a valid call contract `q`. The following
statements are equivalent by [PublicContexts.v](PublicContexts.v).

- The two expressions have equal interfaces (`sameSet`).
- They have the same `SetTyped` judgments in every source context at
  numeric input, no initial locals and every valid public claim.
- `setEqual q a b` returns true.
- In every such context `checkSets` returns the same verdict for either
  expression, for every claim.

`raw_typing_characterization` proves the first equivalence **even if
the call contract is inconsistent**. The public claims used to probe
the typing relation are always valid. For instance, to observe the
endpoints of a raw interval `[3,2]`, we can ask separately about
`[3,∞]` and `[0,2]`. Each question uses a consistent interval.

The executable version, `public_characterization`, needs a valid call
contract. `checkSets` rejects every expression at an invalid contract,
so even `Input` and `Fail Number` then give identical verdicts.
`all_public_verdicts` gives the exact condition for agreement of
verdicts in every context. Either the call contract is invalid or the
interfaces agree.

Here a context means [PathLaws.context](PathLaws.v). It can use binders,
repeat the expression, ignore it or leave local slots missing. There is
no separate well-scopedness or safety check on the surrounding program.
The theorem concerns this particular set of contexts.

Why does such a small public test suffice? A surrounding program can
supply a specific input and locals using literals and binders. It can
turn one selected output class into an empty tuple and the others into
zero. A numeric claim then detects the selected class. Claims on `Any`
test count bounds. Wrapping the search in `One` exposes the first result
to the same tests.

The remaining question was whether a difference might exist only at a
consumer no source program could express.

- [SetDemands.v](SetDemands.v) builds a client with no free locals for
  any four first-answer rows.
- [FullConsumers.v](FullConsumers.v) builds a client for every admissible
  table of full results. A row can be unknown, silent or a nonempty
  class set with consistent bounds and a positive or unbounded maximum.
  The client realizes a **static** description. For example, `Each` on
  `[0]` gives the checker an unbounded upper count even though that
  execution produces only one answer.
- Even inconsistent intervals in the abstract domain add no distinctions.
  One test keeps the set and lower bound with an unbounded maximum.
  A second keeps the upper bound, using silence for a maximum of zero.
  Together they determine the original result. `abstract_source` proves
  agreement on all source clients suffices. Different clients can test
  the two observations.

## What this means for coherence

The internal interface remembers exactly the distinctions the typing
rules can expose. Whether we want all those distinctions is a separate
language design question. Coq proves that the two notions of agreement
can differ in both directions.

- **Same typings, different executions.** Give `Self` the same legal
  implementation that immediately cuts off in both programs. The
  [loop example](CollectorCut.v) and its `One` wrapper still disagree
  on execution (`same_typings_different_runs`).
- **Same executions, different typings.** In the opening example,
  replace the inner zero of `d` with the only element of `[0]`.
  Every execution is identical, even with arbitrary locals and calls.
  But `Each` forgets which number it produced, so the same client now
  fails the check ([`same_runs_different_typings`](Review19Checks.v)).

[Review20Checks.v](Review20Checks.v) also shows that literals 1 and 2
have equal interfaces, as do their two possible orderings in a choice.
The cutoff result above concerns a search compared with its own
collectors under a single-answer typing.

[Sharing an answer](SHARING.md) can preserve every existing typing
and allow new ones. For alternatives the premise is `shareable`.
For two consecutive bindings, [`second_binding`](SetBinding.v)
uses the stronger premise that taking just the first answer changes
neither execution nor the interface. With the weaker premise alone,
the inferred intervals can be incomparable even when every run is
identical ([BindingBoundary.v](BindingBoundary.v)).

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

The [regressions](SetChecks.v) keep the known limits visible. An
unknown positive predecessor still loses depth, separate occurrences
are analyzed independently, and `Each` forgets individual tuple elements. The older batteries
still accept 444 of 868 and 870 of 1,925. The collector examples exercise
a distinction those batteries miss.

[SetBattery.v](SetBattery.v) repeats the comparison on Review 18's 1,742
expressions. For 79 expressions, at least one sampled internal result
changes when we compare exact sets to the sets represented by the old
categories. No sampled public summary changes. Among pairs with matching
run fingerprints, no pair switches from equal to unequal sampled
observations or vice versa. These are tests on the listed consumers and
runs. The deeper collector examples above are outside that family.

The reference choice applies only to this Coq model. The funl Machine
and the public contract language are unchanged.
