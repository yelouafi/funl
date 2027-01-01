# How much search can we keep with a static safety guarantee?

This experiment on `explore/checked-core` starts with the distinction between
**finding no answer** and **doing something invalid**. [Core.v](Core.v)
defines a small language, its evaluator, a decidable checker and proofs in Coq.
It has no dependency on the browser demo. The proofs apply to this language
alone. In particular there is no translation theorem about funl or Verse.

**[Checking whole programs](WORLDS.md)** is the newest layer and the one to
try. It takes funl source with nothing added, and proves that each function
ends, never gets stuck and has as many answers as it declares, or looks for a
call that goes wrong. `npm run prove -- FILE`. [How to write programs for it](AUTHORS.md)
is a short guide, with [whole programs](examples) that are proved.

**[Rules whose equations wait](RULES.md)** was the first layer to start
from funl source. Equations run when their values
are known, so append, reverse and permutations pass with their equations
in the usual order. A direction declares how many answers it gives, and one theorem
covers termination, faults, counts, kinds and sizes.
[Try it](RULES.md#try-it).

**[First-order recursion with explicit modes](FIRST-ORDER.md)** lets
an author choose where a recursive call goes in a body. See it for
reverse, filtering, length, sum, a changing accumulator and one append
run in both directions. The checker proves termination and fully bound,
well-typed answers. Separate theorems prove what each example returns.
[Try the checker](FIRST-ORDER.md#try-it).

**[Relations with explicit modes](RELATIONAL-TARGETS.md)** use a separate
Coq language. [ModeErasure.v](ModeErasure.v) proves the safety, count and
ordered agreement guarantees for an evaluator that cannot see modes.
[ModeEvidence.v](ModeEvidence.v) proves that a rejected query against a
certified library has a real fault. [Try the examples](RELATIONAL-TARGETS.md#try-the-checker)
or [replay the comparisons](sweeps/RELATIONAL.md).

**[Tuple patterns](TUPLE-PATTERNS.md)** use these numeric relations to
relate two arbitrary-length tuples, in either direction. The first
examples add or remove a tag and swap the first two elements.
[TuplePatternChecks.v](TuplePatternChecks.v) includes proofs for every
input length. [TuplePrecision.v](TuplePrecision.v) proves exact acceptance
of count promises for supported directions in transparent libraries.

**[Recursive tuples](RECURSIVE-TUPLES.md)** use one three-place relation to
join or split tuples. A mode can promise fully bound answers and no
faults on its own. Optional count bounds are checked by induction.
For append, joining has one answer and splitting a tuple of length `n`
has exactly `n+1`, shortest prefix first. [Try it](RECURSIVE-TUPLES.md#try-it).

**[Composing tuple calls](TUPLE-COMPOSITION.md)** lets a query pass
each pair to the next call. Rotate splits, exchanges the pieces and
joins them. The public contracts prove that every input of length `n`
has `n+1` answers of length `n`. A separate proof gives the order,
including the repeated original tuple for nonempty inputs.

**[SetTyped](ANSWER-SETS.md) is the reference typing judgment for the ground model.**
Import [SetCore.v](SetCore.v). The [rules](OrderedRules.v) together with
[the operations of `setReading`](SetAnswers.v) define which programs
type-check. The rules determine one result for each input and consumer
before any solver is defined. For valid contracts, `checkSets` decides
whether a typing exists. The checker can keep “zero or the empty
tuple” across a collector. The earlier checkers remain available for
comparison and their four-class typings carry over.

Following [Review 19](REVIEW-19.md), [soundness](ReadingSound.v) follows
by induction on the rules. [SetRuleSound.v](SetRuleSound.v) proves the
operations satisfy the required laws. [PublicContexts.v](PublicContexts.v)
shows that interface equality captures exactly what surrounding
programs can distinguish by typing at a fixed valid call contract.
[CollectorCut.v](CollectorCut.v) shows why programs with the same
typings can still have different runs.

The [33 laws](SetCases.v) preserve runs and typings in both directions.
[Review 21](REVIEW-21.md) adds sequencing through a numeric case split.
[Sharing an answer](SHARING.md) has a one-way guarantee. Two alternatives
can share a result under [`shareable`](SetSharing.v). Two consecutive
bindings can share it when [`One` leaves the producer unchanged](SetBinding.v)
in both execution and typing. The [counterexample](BindingBoundary.v)
shows why the first condition alone can lose a count guarantee in the
second setting.

[SetClaims.v](SetClaims.v) finds a concrete output claim lost by a
rewrite, or proves that every approval carries over for the given
input, locals and call contract. [Review21Checks.v](Review21Checks.v)
exercises this comparison, the sharing laws and the safety guarantee.
The [response to Review 20](REVIEW-20-RESPONSE.md) summarizes how the
verifier works, what it guarantees and where it loses precision.

The [first ordered checker](ORDERED-ANSWERS.md) remains available as
`checkOrdered` in [OrderedCore.v](OrderedCore.v). It distinguishes
`one{1 | ()}` from `one{() | 1}`, even after a filter. Both ordered
experiments describe the first answer a consumer can see. Full ordered
sequences remain open.

**For the four-class baseline, start with [the typing rules and language laws](DISCIPLINE.md).**
Import [CheckedCore.v](CheckedCore.v) to use `Typed`, `checkAnnotation`
and the proofs. Following [Review 16](REVIEW-16.md), the checker considers
zero, positive numbers, empty tuples and nonempty tuples separately. The
[decision procedure](ClassPrincipal.v) shares a four-entry table between
stages. The [extended coherence theorem](ClassEquations.v) covers 23
rewrites. [Examples](Review16Checks.v) show both the gains and the remaining limits.

Following [Review 17](REVIEW-17.md), [one-step unfolding](ClassUnfold.v)
preserves typing for bodies checked without fixed locals. The
[finite interface](INTERFACE.md) can be composed and compared without
reopening the source. Its equality is decidable for a fixed call contract,
including consumers with unbounded counts. This is a theorem about
the four-class baseline. The language and evaluator are unchanged.
[Review regressions](Review17Checks.v) and [interface tests](InterfaceChecks.v)
exercise the distinction between public claims, interfaces and ordered runs.
Import `InterfaceComposition` to use the interface. Import `ClassEquations`
and `ClassUnfold` for the extended laws and unfolding theorem.

The [response to Review 16](REVIEW-16-RESPONSE.md) also gives two
reproducible checks for the ordered word prototype.

The [comparison with Essential Verse](VERSE-CONSTRAINTS.md) records the
questions that motivated the review. Full sequence types and equations
between calls remain open. [The original typing rules](Discipline.v)
remain available for comparison. The Coq evaluator defines the behavior
under study. The Machine examples provide comparison points.

**For the first phase, start with [the checker specification](SPEC.md).**
It gives the six guarantees and six known precision limits from
[Review 14](REVIEW-14.md). [`explainUnknown`](Unknown.v) reports why the
checker couldn't decide. The [paired probes](MachineProbes.v) compare
Coq with the funl Machine. Run `npm run test:checked-core` from the
repository root with `coqc` on the path. The [response to Review 14](REVIEW-14-RESPONSE.md)
explains the new proofs and the four observed differences.

[One safety contract and its rewrite laws](CONTRACTS.md) explains the design.
For numeric inputs and no fixed arguments, use `checkContract q body`.
It takes the output shape and count bounds, and returns proved, refuted
or unknown. [Review 12](REVIEW-12.md) prompted this combination of exact
input representatives and shared symbolic calls. The
[response](REVIEW-12-RESPONSE.md) covers each finding.

Following [Review 13](REVIEW-13.md), the [stream analysis](StreamBounds.v)
checks unbounded replies without enumerating them. The
[main theorem](ContractLaws.v), `contract_guarantees`, now includes
all `accepts` approvals at this interface and preserves all definite
verdicts of the previous checker. The [examples](Review13Checks.v)
also show where equally behaving programs still get proved versus unknown.
The [response to Review 13](REVIEW-13-RESPONSE.md) explains the proofs
and the remaining limits.

Use [`verify`](SAFETY.md) for other input shapes or fixed arguments and
`count` for the actual definition at a numeric input. The older checks
remain available for progress proofs and comparison.

[What must a verifier remember about choice?](FILTER-COHERENCE.md)
takes up [Review 7](REVIEW-7.md). It proves a limitation of a single output
shape and total count, then checks a small alternative that preserves
distribution over choice. The experiment uses the same evaluator.

[What must a verifier remember about repeated calls?](SHARED-CALLS.md)
takes up [Review 8](REVIEW-8.md). It tests a shared call contract, recovers
the earlier counts and proves exact progress for a repeating stream.
The [examples](Review8Checks.v) also show where the analysis loses precision.

[What changes when two calls agree only at one size?](RANKED-CALLS.md)
follows the same analysis through numeric case splits and recursion.
It proves where the count can become inconclusive and gives two definitions
with identical runs on opposite sides of that boundary.

[Can an unknown number still identify a call?](CALL-PATHS.md) takes up
[Review 10](REVIEW-10.md) and its [response](REVIEW-10-RESPONSE.md).
The experimental `decideOpen` checks the optional result contract on
every numeric input. It keeps symbolic call
arguments and proves that a family of rewrites preserves all three verdicts
inside larger programs. It runs alongside `verify` for comparison.

[Which symbolic paths can a real program take?](FEASIBILITY.md) follows
[Review 11](REVIEW-11.md) and its [response](REVIEW-11-RESPONSE.md).
It states exactly when a path is feasible,
explains an unknown verdict and proves that arithmetic normalization
preserves all definite answers. The same `decideOpen` now uses these
normalized questions. The `verify` and `count` interfaces are unchanged.

## Three questions about one definition

The three basic checks inspect the syntax without unfolding recursion. Each is a
Coq function returning a boolean. Each has a theorem explaining a positive
answer for every input in the declared domain.

| Judgment     | Guarantee                                                                                                  | Proof                                     |
| ------------ | ---------------------------------------------------------------------------------------------------------- | ----------------------------------------- |
| `accepts`    | No demanded fault. Output shapes and upper count hold at every depth. The lower count holds on exhaustion. | [sound](Core.v)                           |
| `productive` | Also, for every k, some depth gives k or more answers or exhausts the search.                              | [productivity](Productivity.v)            |
| `total`      | Also, at any depth greater than the input rank the search has exhausted and both count bounds hold.        | [termination, total_count](Termination.v) |

For a total definition, `inferCounts` also returns a function from the input
rank to an interval of answer counts. [Size-indexed cardinality](#size-indexed-cardinality)
shows how the same body can have exactly one answer on the empty tuple
and exactly 101 answers on every tuple of length 100.

There is also a [refined check](#when-can-a-count-justify-an-assertion)
for definitions whose safety needs size information. It can use a
count proof to justify a declaration or an assertion. A certificate
for all input sizes requires a proof in Coq when the basic checks fail.

For example, take numbers as input and output. Use [0,∞] for the first four rows and [1,1] for the last.

| Body                       | accepts | productive | total | What a consumer sees                           |
| -------------------------- | ------- | ---------- | ----- | ---------------------------------------------- |
| `Self`                     | yes     | no         | no    | No answers, no exhaustion                      |
| `Or Self Input`            | yes     | no         | no    | The left recursion never reaches the right arm |
| `Or Input (Then Inc Self)` | yes     | yes        | no    | Starting at 4 gives 4, 5, 6, …                 |
| `One (Or Input Self)`      | yes     | yes        | no    | Just the input, then exhaustion                |
| `sumTo`                    | yes     | yes        | yes   | Starting at 4 gives 10, then exhaustion        |

The fourth row shows the limits of a syntactic test. The decreasing-argument
check fails. With [1,1], ask for two answers. Productivity promises two
answers or exhaustion at some depth. The upper bound excludes two answers.
This works for every finite upper bound (`bounded_productive_ends`).
The stronger `bounded_depth` guarantees exhaustion at every depth greater
than both the upper bound and the input rank. With or without an upper
bound, `productive_lower` guarantees that some depth reaches the declared
lower bound.

[Checks.v](Checks.v) contains the examples and regression proofs.
[REVIEW.md](REVIEW.md) reviews the earlier model at `69a79c4`. Its appendix
has been adapted to the current language in [Erasure.v](Erasure.v).
[REVIEW-2.md](REVIEW-2.md) reviews the progress checks at `915a71d`,
before the addition of structural tuple recursion in [Tuples.v](Tuples.v).
[REVIEW-3.md](REVIEW-3.md) reviews the tuple step at `fb82d20`. Its
appendix records the old rejection of `twoDown` and `one_tail`. Both
now pass in [SizeChecks.v](SizeChecks.v).
[REVIEW-4.md](REVIEW-4.md) reviews the size analysis at `185773f`.
The [response to review 4](REVIEW-4-RESPONSE.md) explains what changed
in `40a2dd1` and which questions remain open.
[RefinementChecks.v](RefinementChecks.v) revisits its assertion and
performance examples.
[REVIEW-5.md](REVIEW-5.md) reviews the first refinement pass at
`a27d851`. [BranchChecks.v](BranchChecks.v) compares the two passes
and checks the new guarantees against its examples.
The [response to review 5](REVIEW-5-RESPONSE.md) explains the proofs in
`20114eb` and gives a remaining counterexample involving a fixed tuple.
[REVIEW-6.md](REVIEW-6.md) examines the guarantees at `719279f`.
The [response to review 6](REVIEW-6-RESPONSE.md) and its
[Coq checks](Review6Checks.v) show how the reported upper bound can grow
exponentially even when the program always returns one answer.
[REVIEW-7.md](REVIEW-7.md) tests whether evaluator laws preserve verdicts.
The [response to review 7](REVIEW-7-RESPONSE.md) connects the filtering
experiment to those laws. [Review7Checks.v](Review7Checks.v) also checks
a restricted productivity rule and its limits.
[REVIEW-8.md](REVIEW-8.md) asks when a recursive call contract explains a
verdict. The [response to review 8](REVIEW-8-RESPONSE.md) compares that
guarantee with checking the actual recursive definition and identifies
where the numeric analysis loses precision.
[REVIEW-9.md](REVIEW-9.md) examines precision without recursive calls and
the cost of ordered rows. The [response to review 9](REVIEW-9-RESPONSE.md)
explains the new guarantees and [looks back at the design lessons](REVIEW-9-RESPONSE.md#looking-back-from-the-first-verifier).
[Review9Checks.v](Review9Checks.v) includes a remaining counterexample
involving the way safety proofs compose.

## One example that decides the design

Each expression receives one ground input. `Then p q` feeds each answer of
`p` to `q` in order. Imagine giving these expressions a tuple.

| Expression                                 | Result        | Static judgment on arbitrary input |
| ------------------------------------------ | ------------- | ---------------------------------- |
| `FilterNum`                                | No answer     | Zero or one number                 |
| `One (Or FilterNum (Lit (Num 0)))`         | One answer, 0 | Exactly one number                 |
| `AssertOne FilterNum`                      | Wrong         | Rejected                           |
| `Then (AssertOne FilterNum) (Fail Number)` | Wrong         | Rejected                           |

The filter deliberately rejects tuples. The assertion promises that its
operand yields exactly one answer. Breaking that promise is observable even
when later work would fail. The same assertion passes on a statically numeric
input. A caller can also establish the precondition by filtering first.

The boundary is **demand**. In `One (Or (Lit (Num 3)) bad)`, the right arm
is never demanded. This expression returns 3 even when `bad` is the last
row above. The checker conservatively checks both arms and rejects it.
That lost precision is an example in the proof file.

## When can a count justify an assertion?

Consider a function that returns 7 on the empty tuple and the first
element otherwise. To expose a gap in the ordinary checker, the empty
arm also enumerates the input. That enumeration always yields nothing.

```text
firstOrSeven []       = 7 | each []
firstOrSeven (h : xs) = h
```

The ordinary interval for `Each` is [0,∞]. Adding the literal gives
[1,∞], which leaves open the possibility of a second answer. The size
analysis knows that the empty arm runs at length zero. It proves
exactly one answer there. The other arm simply returns the head.

The empty arm can now carry an assertion of its own. In
[BranchChecks.v](BranchChecks.v), `inside` checks that `7 | each(xs)`
produces exactly one answer on the empty path. `tight` instead places
an exact count on the entire case. Both verify for every length.

```coq
Require Import Core Checks Branching BranchChecks.
From Coq Require Import List.
Import ListNotations.
Eval vm_compute in countAt Tuple oneNumber [] inside 3.
(* Some [1,1] *)
Eval vm_compute in countAt Number oneNumber [] (AssertOne (Fail Number)) 0.
(* None *)
Eval vm_compute in countAt Number (Number,many) [] twice 3.
(* Some [2,2] *)
```

**Which arms can run?** At entry rank r, an exact gap d means that the
current input has rank r−d. If r equals d, only the zero or empty arm
can run. If r exceeds d, the successor arm receives the predecessor or
tail, with gap d+1. A lower bound on the gap can also force rank zero.
When both arms remain possible, each must check. The empty arm gets
the fact that its input has rank zero even for a fixed argument of
unknown length. A change of input in `Then` uses the left expression's
output gap and drops the local empty fact.

[Termination.v](Termination.v) uses the same arm selection for structural
descent and annotation validity as [Branching.v](Branching.v) uses for
shape and count checking. For example, `loopAboveZero` returns 9 at zero
and recurses on its unchanged input otherwise. The query at zero succeeds.
The query at one rejects the loop. The analogous `typeFault` example
shows a reachable type error still rejects the program.

**What count reaches the caller?** Each possible arm must satisfy the
annotation. The case retains the declared output shape and the inferred
count of the selected arm, or the smallest interval covering both arm
counts. `AssertOne` checks its operand before returning the operand's own
interval. In `twice`, a numeric input always passes `FilterNum` and then
produces two answers. The checker reports [2,2] even with a declaration
of [0,∞].

**Where do recursive assumptions come from?** The checker builds one table
from rank zero upwards. A row enters the table only after the body meets
its declaration. `Self` uses the checked counts at the possible smaller
ranks. If a row fails, later ranks cannot rely on it. This rejects
`badBase` even though its recursive arm looks safe in isolation.

| Entry point                       | Meaning                                                                                            |
| --------------------------------- | -------------------------------------------------------------------------------------------------- |
| `countAt d q ctx body r = Some b` | Verification through rank r for every well-shaped fixed environment. Interval b applies at rank r. |
| `AllRanks d q ctx body`           | Every rank has a successful query. Each rank can have a different interval.                        |
| `checkRank d q ctx body r f`      | One local obligation under assumed smaller counts f. Insufficient on its own to certify a program. |

A finite check makes no promise about larger inputs. Rank means the value
of a natural number or the length of a tuple. A single positive tuple
length covers infinitely many tuples. Streams still use `accepts` and
`productive`.

### What the branch-sensitive proofs establish

| Guarantee                                                                                                                                                                            | Proof                                                                                                              |
| ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------ |
| At every depth the declaration holds, with no demanded fault and the reported upper bound. Lower bounds apply on exhaustion, guaranteed at depths greater than the rank.             | `countAt_sound`, `allRanks_sound`                                                                                  |
| A successful query implies success at all smaller ranks.                                                                                                                             | `countAt_through`                                                                                                  |
| Every previously successful query still succeeds with an equal or tighter interval. Ordinary totality and earlier universal proofs still suffice.                                    | [BranchCompatibility.v](BranchCompatibility.v) — `checkedCount_preserved`, `total_allRanks`, `certified_preserved` |
| Removing all assertions preserves the exact reported interval and universal verification. Traces can extend at small depths and agree above the rank.                                | `countAt_erase`, `allRanks_erase`, `countAt_observation`                                                           |
| Every successful public interval is inhabited. At an internal node the same holds given a concrete input and environment satisfying the local facts and valid recursive assumptions. | `countAt_consistent`, `reachable_consistent`                                                                       |

`checkRank_local` proves that only table entries below the current rank
can affect a row. Hence `curve_induction` lets us prove a proposed formula
by using that formula for smaller calls. The proof for `later` now covers
every length, including the continuation that reads the original input
after a recursive call. `split_count` proves exactly n+1 answers at length n.
Choosing a formula and proving it for all ranks still requires a proof in
Coq. There is no general automatic all-ranks decision procedure here.

The analysis remains conservative. It can lose size information at joins
and across changes of input. It checks both sides of `Or` even under
`One`. A rejection means the proof failed. The theorem about inhabited
internal intervals requires realizable assumptions. It says nothing
about inconsistent hypothetical inputs.

### Earlier refinement interface

[Refinement.v](Refinement.v) retains `verifyThrough`, `checkedCount` and
`Certified` as the comparison baseline. Its case rule checks both arms
and its reported interval intersects the declaration with a separate
size-only calculation. This explains the old [0,2] answer for `twice`.
The earlier `verified_erasure` proves an observation guarantee even when
the erased syntax fails to recheck. Use `countAt` for the stronger result.

## What is proved

The signature specifies an input shape, an output shape and an interval
of answer counts. Shapes are natural numbers, finite tuples of natural
numbers of arbitrary length, and their union. Bounds can be unbounded above.

```text
accepts domain (range, bounds) body = true
  implies for every unfolding depth d and every input x in domain
    good range bounds (run d body x)
```

An observation is an ordered sequence of answers with duplicates, ending
in one of three ways. `Done` means exhausted, `Cut` means the next recursive
call needs more unfolding depth, and `Wrong` means a demanded operation
violated its precondition. Depth limits recursion along a path. They don't
limit tuple length or number of answers.

The theorem `sound` gives three properties for every depth.

1. **Safety.** No observation ends in `Wrong`.
2. **Range.** Every answer already produced has the declared shape.
3. **Count.** Every prefix respects the upper bound. Exhausted searches
   also meet the lower bound.

The theorem `more_fuel_le` says increasing depth can only fill in a
`Cut`. An answer cannot disappear, an exhausted search cannot gain answers,
and a fault cannot be repaired by more unfolding. These finite observations
define the semantics here. There is no separate scheduler or notion of
suspension. The basic `accepts` judgment alone gives no progress guarantee.

Consider two recursive bodies.

- `Self` can have count [1,1]. Every observation is `Cut`. A user interface
  should describe this contract as “exactly one on completion”.
- `Or Input Self` produces the input forever. At depth two we already have
  two answers followed by `Cut`. The checker refuses [1,1] even though the
  search never exhausts. It accepts [0,∞].

This distinction is stronger than checking counts only on completed runs.
A consumer may have observed too many results before a search finishes.

## Where the proof comes from

An expression is a search from a ground input and lexical environment to a sequence of answers. The
checker computes an output shape and count interval compositionally.

| Construct          | Static rule                                              | Reason                                                                       |
| ------------------ | -------------------------------------------------------- | ---------------------------------------------------------------------------- |
| `Or p q`           | Join shapes, add bounds                                  | Exhausting both searches concatenates their answers.                         |
| `Then p q`         | Check q on p's output shape, multiply bounds             | Each answer of p starts one search of q.                                     |
| `One p`            | Cap the bounds at one                                    | Only the first answer is demanded.                                           |
| `AssertOne p`      | Require the interval to lie inside [1,1]                 | Passing needs one answer and exhaustion. A second answer faults immediately. |
| `Each`             | Tuple → number, [0,∞]                                    | Enumerate in index order.                                                    |
| `All p`            | Require numeric answers, produce one tuple on completion | Collection includes duplicates and the empty tuple.                          |
| `Cases q z p`      | Require numeric input and check both arms against q      | Both branches preserve the common annotation.                                |
| `TupleCases q z p` | Require a tuple and check both arms against q            | The nonempty arm receives the tail and binds the numeric head.               |
| `ConsVar i`        | Require a tuple and a numeric binder                     | Prepend binder i to the input tuple, yielding one tuple.                     |
| `Var i`            | Use the shape of binder i                                | Lookup has exactly one answer in scope.                                      |
| `AddVar i`         | Require two numbers                                      | Add the current input and binder i.                                          |
| `LetIn p q`        | Check q with a fresh local, multiply bounds              | Each result of p supplies a binding for q.                                   |
| `Self`             | Check input compatibility, use the declaration           | The recursive assumption applies one depth lower.                            |

`infer_sound` proves that if the supplied interpretation of recursive calls
honours the declaration, one evaluation of the body honours the inferred
specification. `sound` then inducts on depth. At zero, `Cut` meets every
partial contract. The step uses the preceding depth as the interpretation
of calls. The checker runs once, with no unfolding budget.

This proof depends on the meaning of composition. With `Then p q`, q
can only consume answers from p. It cannot inspect or suppress a pending
choice inside p. For instance, in `Then Self (Fail Number)` the
failure is reachable only when the recursive call yields an answer. The
Machine can also keep unfolding that example. A difference appears when
there is a fork. In `Then (Or Self Input) (Fail Number)`, the model never
reaches the failure. The Machine can try the later failure before entering
the fork. This look-ahead is a funl departure from the Verse rewriter.

For tuples the check of `All (Then Each Inc)` works for every length.
A separate theorem `map_exact` proves the actual answer is the elementwise
increment of the input. This implies length and order preservation. The
ordinary shape checker itself does not infer that relation. Likewise
`count_all` gives the precise answer at every sufficient depth. The general
termination checker establishes exhaustion without computing that answer.

## Variables and termination

Variables are immutable and lexically scoped. Indices count outwards from
zero, the nearest binder. `LetIn p q` runs q on the original input, once
per answer of p, with that answer as local 0. A recursive call gets a fresh
environment containing only the fixed arguments of the definition. Its
caller retains the old environment when it resumes.

```coq
LetIn (Or (Lit (Num 1)) (Lit (Num 2))) (Then (Var 0) (AddVar 0))
```

This chooses x once and computes x + x, giving 2 then 4. Independent choices
for the two occurrences would also produce 3. Unbound variables are rejected
statically. There are no unbound cells waiting for another goal to fill them.

Here is `sumTo` from the examples, with the input saved across a recursive call.

```coq
LetIn Input (Cases (Number,single) (Lit (Num 0)) (Then Self (AddVar 0)))
```

On 4, `Cases` gives the predecessor arm 3. The recursive call on 3 yields 6. The addition reads 4 from the saved local and gives 10. The proof
`sum_all` calculates the result on n at depth n+1 and `sum_above` extends
it to every greater depth.

The rank of a number is its value and the rank of a tuple is its length.
[Sizes.v](Sizes.v) tracks how much smaller the current input and each
local are than the input at function entry. Write n for that entry rank
and r for the rank of a value.

| Fact        | Meaning             | Enough to call `Self` |
| ----------- | ------------------- | --------------------- |
| `Exact d`   | r + d = n           | Yes if d > 0          |
| `AtLeast d` | r + d ≤ n           | Yes if d > 0          |
| `Untracked` | No size information | No                    |

The input starts at `Exact 0`. Taking a predecessor or a tail increases
the gap by one. Incrementing or prepending uses up one unit of the gap.
In `twoDown`, taking two tails then putting the second head back leaves
`Exact 1`. Recursing on that tuple passes. Restoring the only element
removed leaves `Exact 0` and fails. The numeric analogue `reset` loops on 1.

A local keeps the fact for the answer it holds. `One`, `FilterNum` and
`AssertOne` preserve the fact about answers they pass through. Choice
keeps an exact gap when both alternatives agree. Gaps of one and two
give `AtLeast 1`. An untracked arm loses the gap, even when it is
a `Fail` that cannot return an answer. A recursive call can return an arbitrarily large
value, so its answers start with `Untracked`.

## Structural recursion on tuples

A useful example of position-dependent recursion is reversing a tuple.

```text
reverse []       = []
reverse (h : xs) = reverse xs ++ [h]
```

```coq
TupleCases oneTuple Input (All (Or (Then Self Each) (Var 0)))
```

The recursive call receives the tail. `Each` enumerates its answer,
`Var 0` gives the saved head last, and `All` collects the result.
`reverse_exact` proves the output for all finite tuples. The program
has one changing argument. An accumulator that changes on each call
would require a richer calling convention.

Here is `forwardAppend` from [Tuples.v](Tuples.v), first as equations
and then as the checked body.

```text
append []       ys = ys
append (h : xs) ys = h : append xs ys
```

```coq
TupleCases (Tuple, single) (Var 0) (Then Self (ConsVar 0))
```

The changing input is the first tuple. The suffix `ys` is a fixed argument
supplied at runtime. In the empty arm, `Var 0` reads the suffix. In the
nonempty arm, local 0 holds h and the current input is xs. `Self` calls
the same definition on xs with the same suffix. When the call returns,
`ConsVar 0` puts h back in front of its answer.

```coq
totalIn Tuple (Tuple, single) [Tuple] forwardAppend = true
runIn [Tup [7;8]] 3 forwardAppend (Tup [2;2]) = ret (Tup [2;2;7;8])
```

The caller supplies both tuples. Only the first can change on recursion.
Each call starts with the original suffix in its environment.
`soundIn`, `terminationIn` and `productivityIn` quantify over every list
of fixed values matching the
declared shapes. The original judgments use an empty list. The suffix
and the head receive no size guarantee. For example, the head of [9] is
larger than the whole tuple's rank of 1.

The general termination theorem gives a completed, well-shaped result
with the declared count. Separate proofs identify the answer and the
precise depth needed. For all xs and ys, `forwardAppend_exact` gives
exactly xs ++ ys at depth length(xs)+1 or greater. `forwardAppend_cut`
gives `Cut` at every smaller depth, independently of ys.

Concatenation also works at depth one using
`All (Or Each (Then (Var 0) Each))`. The proof is `flat_exact`.
Incrementing each element, filtering zeros and enumerating the tuple
also have nonrecursive versions. The recursive examples test how size
facts survive binding and how the caller resumes after recursion.
The recursive filter saves the tail in a local while it tests the head.
This retains the evidence needed to recurse on that tail.
Rebuilding the original tuple before calling `Self` loses the evidence.
On [9], `rebuild` runs forever. Emitting the tuple first makes
`repeatNonempty` productive.

## Size-indexed cardinality

Consider enumerating the prefixes of [2,3]. The answers are [], [2] and
[2,3]. The signature [1,∞] covers every tuple length. To get a more
precise count, emit [] and then prepend the head to each prefix of the
tail. The empty input emits only [].

```text
C(0)     = 1
C(n + 1) = 1 + C(n)
```

The original `inferCounts domain declaration fixedShapes body` interface
requires `totalIn` to pass. It returns just the indexed contribution,
`Some f` where `f : nat -> bounds`, or `None` on rejection. Use
`countAt` for the branch-sensitive result at a particular rank. The checker builds the recurrence
from the syntax. It needs no input values, sample lengths or recursion
budget. Here are examples after importing [SizeChecks.v](SizeChecks.v).

```coq
Eval compute in prefixIndex 3.  (* B 4 (Some 4) *)
Eval compute in evenIndex 3.    (* B 0 (Some 0) *)
Eval compute in eitherIndex 2.  (* B 0 (Some 2) *)
```

`Each` gives exactly r answers on a tuple whose length r is known
relative to the entry rank. Literal tuples and fixed arguments have
no such offset, even when their lengths are obvious to a reader. Choice adds
counts. Sequencing multiplies by the bounds that hold for every input
to the continuation. The same arithmetic proves both the ordinary
and the indexed judgments in [Core.v](Core.v). For example,
`LetIn Each Each` enumerates the original tuple once per element, so
`grid_formula` gives exactly n² answers, including zero on [].

A recursive call with `Exact d` consults the curve at n − d.
`evenLength` drops two elements per call and succeeds once on an empty
tuple, failing on a singleton. Its counts start 1, 0, 1, 0. At length
two, using the length-one bound would wrongly promise zero answers.
With `AtLeast d`, the checker takes the smallest interval covering
**every** rank from 0 through n − d. In `oneOrTwo` the two alternatives
recurse on different lengths. At length two the inferred interval is
[0,2] and the actual count is one.

Three results separate the analysis from the particular examples.

- `step_local` in [Sizes.v](Sizes.v) proves that a checked recurrence
  at rank n only consults smaller ranks. `index_equation` and
  `index_unique` prove that the inferred function is its unique solution.
  To certify a formula for all n, it suffices to check the equations.
- `indexed_sound` in [Termination.v](Termination.v) proves safety, answer
  shape and the indexed upper bound at every depth, and the indexed lower
  bound on exhaustion. At any depth above the input rank exhaustion is
  guaranteed. This includes every well-shaped choice of fixed arguments.
- `indexed_exact` turns equal endpoints into an equality for the actual
  number of answers at sufficient depth. `prefix_formula`, `suffix_formula`
  and `split_formula` prove both endpoints are n+1 for all lengths.

The executable analysis produces a recurrence. Its closed forms are
separate Coq proofs. The two contributions can differ. For example, the
curve for `FilterNum` gives [0,1], but a checked declaration on numeric
input can justify [1,1]. Their intersection gives [1,1].

### Computing a bound

The reference evaluator iterates the recurrence r+1 times for rank r.
Two calls to the same smaller rank can duplicate work exponentially,
even with no answers. The executable `indexCounts` now builds a table
from rank zero upwards. Call-by-value evaluation shares the earlier
entries. `index_correct` proves agreement with the reference evaluator
for every structurally decreasing body and every rank.

This is a cost improvement for evaluating one curve. A lookup can still
walk a linear chain, `through` can inspect several ranks and `countAt`
checks the body at each rank up to the requested one. The earlier
`verifyThrough` can rebuild a table at each separate rank obligation. Neither the
proof nor the evaluator imposes a limit on the number of answers.

### Ordered splits

[Splits.v](Splits.v) tests the count theorem against a separate
specification of tuple concatenation. Its program emits an empty prefix
paired with the entire input, then extends each split of the tail.
A flat tuple encodes a pair by adding one to each prefix element,
writing a zero separator, then copying the suffix unchanged.

| Answer on [2,3] | Decoded pair |
| --------------- | ------------ |
| [0,2,3]         | ([], [2,3])  |
| [3,0,3]         | ([2], [3])   |
| [3,4,0]         | ([2,3], [])  |

`roundtrip` proves the representation works even with zeros and
duplicates. `decoded_splits` and `split_order` prove that the program
returns one split per prefix length in increasing order.
`split_reappend` proves a pair occurs exactly when forward concatenation
returns the input. `split_count` follows independently from the inferred
bounds. Decoding happens in Coq. The core still has separate forward and
split programs and no output variables.

## Productivity and demand

The second progress test tracks whether an answer has reached the consumer
before recursion. At `Or Input (Then Inc Self)`, observing k+1 answers
requires one immediate answer followed by at most k more from the recursive
call. Induction on k proves that depth k suffices for k answers or
exhaustion in this guarded fragment. The other route to productivity uses
the termination theorem and the rank bound.

An immediate output requires the entire left arm of `Or` to be a single
`Input`, `Lit`, `Var`, `Inc`, `AddVar` or `ConsVar`. The shape checker
ensures it succeeds.
`Then` and `LetIn` consume answers from their first operand internally.
The guard test requires that operand to be free of recursive calls.
`AssertOne` and `All` need exhaustion and the guard test also excludes
recursive calls underneath them. A structurally decreasing definition
can still pass the separate termination test, even under `All`. The
analyses are conservative. For example, the guard test rejects
`Or Input (Then Self Inc)` even under `One`, which needs only the input.

The two checks apply to the whole body. [Checks.v](Checks.v) proves why
combining them requires care. The rejected `mixed` descends from x to
zero and then streams zeros. Depth x + 2k gives exactly k zeros followed by
`Cut`. A tempting rule would let each call either decrease or follow an
output. Consider `trap` in the same file.

```text
trap 0       = Or Input (Then Inc Self)
trap (n + 1) = Then (trap n) (Fail Number)
```

The call from 0 to 1 follows an answer. The call from 1 to 0 decreases.
Yet on 1 every answer is discarded, and the search never exhausts.
`trap_not_productive` proves that even a request for one answer cannot
be met. A combined check must account for what the caller consumes.

The fixed-argument theorems `productive_lowerIn` and
`bounded_productive_endsIn` cover the same contracts as the closed
versions. For a guarded definition with finite upper bound h,
`guarded_cap` guarantees exhaustion at depth h+1 regardless of input rank.

## What the reviews changed

- The ordinary checker rejects inverted intervals at the declaration and
  every case annotation. `countAt` checks the declaration and each case
  annotation on a potentially reachable path. The lower bound alone still cannot force an answer.
- A zero upper bound annihilates an unbounded factor in sequencing.
  `One` preserves a zero upper bound. The shape of an impossible arm can
  still widen a join and discard a size fact.
- [Compatibility.v](Compatibility.v) proves that replacing the older
  descent test with the size pass preserves every positive `totalIn`
  and `productiveIn` result under the shared shape rules.
- `safe_erasure` proves the observation guarantee from safety alone.
  `verified_erasure` applies it to refined checks, including definitions
  that fail the original interval test. This proves equality at sufficient
  depth. `countAt_erase` also proves that rechecking the erased syntax
  succeeds with the same count in the branch-sensitive pass.
- Removing every `AssertOne` preserves acceptance and extends the trace
  at the same depth (`erase_accepts`, `erasure`). Completed observations
  are equal (`completed_erasure`). For a total definition equality holds
  at every depth above the rank bound (`total_erasure`).
- [ProgressErasure.v](ProgressErasure.v) proves that erasing assertions
  preserves positive termination and productivity checks, including for
  bodies with fixed arguments (`total_erase`, `productive_erase`).
- Erasure can change termination. The accepted `delayed` example in
  [Checks.v](Checks.v) always gives `Cut`. Erasing its assertion lets
  `One` return immediately. The model retains assertions during evaluation.
- `check (run 2 (Or Input Self) x)` sees two answers and faults.
  `run 2 (AssertOne (Or Input Self)) x` gives `Cut`. In the latter
  definition `Self` calls the whole assertion and cannot release its first
  answer.

## What to try next

[Review 25](REVIEW-25.md) led to [shared input cases](TUPLE-PATTERNS.md)
and [structural recursion](RECURSIVE-TUPLES.md).
[TupleBridge.v](TupleBridge.v) connects both append modes to the earlier
ground specifications. The [Review 26 examples](Review26Checks.v) cover
safety without an upper count, shared input cases in recursive steps and
[concrete counterexamples](RECURSIVE-TUPLES.md#when-a-proof-fails).
The [Review 27 checks](Review27Checks.v) exercise
[private induction hypotheses](RECURSIVE-TUPLES.md#private-induction-hypotheses)
and a shared list of diagnostic inputs. Both the proof result and the
first reported witness agree for the two spellings of append.
[Rotate](TUPLE-COMPOSITION.md) composes split and join with isolated
bindings. [Review 28](REVIEW-28.md) led to
[additional base cases](RECURSIVE-TUPLES.md#starting-induction-later)
and structural query checks. In the [first-order language](FIRST-ORDER.md),
`rotateSuffix` keeps a prefix across calls, rotates the suffix and joins
the two. The following questions remain open.

1. **Contracts for general bodies.** Which count and length facts can
   we check from the calls in a first-order body? Which conditions
   guarantee that two declared modes agree on answer multiplicity?
   [Rules](RULES.md) check exactly one, at most one or any number, and
   that a result is shorter than the measure. Counts that depend on the
   length still exist only in the specialized syntax.
2. **Refinements.** Track length changes such as adding a single tag
   and retain information about the individual parts of a split.
   Explore automatic proofs of
   all-rank obligations for a decidable subset of recurrences. Keep
   arbitrary executable predicates as filters. Using one as an assertion requires evidence that
   it succeeds exactly once on the inputs reaching it.
3. **Out-of-order equations.** [Rules](RULES.md) let an equation wait
   for its values and never move a call. For the numeric fragment, try scheduling a dependency-respecting
   sequence within a pure deterministic block. Prove the transformation
   preserves the observations. Moving work across choice, a possible fault,
   divergence or `One` needs a separate argument. Reject unsupported modes.
4. **Open answers and suspension.** Allow an answer to share a live variable
   with its caller. At this point an answer stream of ground values cannot
   express the interaction. Compare a store-transforming semantics with a
   semantics that exposes requests for bindings. Require a new composition
   proof before reusing the count rules.

The ground model has one recursive definition. Both tuple pipelines
and first-order bodies can use several separately checked definitions.
The latter may call themselves and earlier definitions. None of these
models has higher-order values, a shared heap, general unification or
arbitrary type calculations. Failure to establish a contract need not
indicate a failing execution.

## Reproduce

Use Coq 8.16.1 or 8.18.0 with its standard library. Run these commands
from this directory. They build in a temporary directory to keep
generated files out of the repository.

```sh
proofdir=$(mktemp -d)
cp *.v "$proofdir/"
(
  set -e
  cd "$proofdir"
  coqc Core.v
  coqc Erasure.v
  coqc Sizes.v
  coqc Termination.v
  coqc Productivity.v
  coqc ProgressErasure.v
  coqc Checks.v
  coqc Tuples.v
  coqc SizeChecks.v
  coqc Splits.v
  coqc Refinement.v
  coqc RefinementChecks.v
  coqc Compatibility.v
  coqc Branching.v
  coqc BranchCompatibility.v
  coqc BranchChecks.v
  coqc Review6Checks.v
  coqc ShapeCounts.v
  coqc FilterCoherence.v
  coqc FilterChecks.v
  coqc Review7Checks.v
  coqc Relational.v
  coqc Batches.v
  coqc Projections.v
  coqc Review8Checks.v
  coqc RankedCalls.v
  coqc RankBoundary.v
  coqc RankedChecks.v
  coqc Symbolic.v
  coqc Safety.v
  coqc BinaryCounts.v
  coqc Review9Checks.v
  coqc CallPaths.v
  coqc LinearKeys.v
  coqc SharedWorlds.v
  coqc PathLaws.v
  coqc Review10Checks.v
  coqc Feasibility.v
  coqc Review11Checks.v
  coqc ContractPaths.v
  coqc StreamBounds.v
  coqc StreamInclusion.v
  coqc ContractCheck.v
  coqc ContractLaws.v
  coqc Review12Checks.v
  coqc PrefixCoverage.v
  coqc Review13Checks.v
  coqc Review14Checks.v
  coqc Unknown.v
  coqc MachineProbes.v
  coqc UnknownChecks.v
  coqc Discipline.v
  coqc ValueSubstitution.v
  coqc EffectOrder.v
  coqc Principal.v
  coqc Composition.v
  coqc DisciplineLaws.v
  coqc DisciplineChecks.v
  coqc Review15Checks.v
  coqc Review15Further.v
  coqc Balanced.v
  coqc Classes.v
  coqc ClassOrder.v
  coqc ClassTyping.v
  coqc ClassSound.v
  coqc ClassPrincipal.v
  coqc ClassSubstitution.v
  coqc ClassComposition.v
  coqc ClassZero.v
  coqc ClassLaws.v
  coqc ClassInclusion.v
  coqc CheckedCore.v
  coqc Review16Checks.v
  coqc Review17Checks.v
  coqc ClassUnfold.v
  coqc ClassEquations.v
  coqc ClassCircuit.v
  coqc FiniteObservation.v
  coqc CountObservation.v
  coqc CircuitDecision.v
  coqc ClassInterface.v
  coqc InterfaceComposition.v
  coqc ConsumerBoundary.v
  coqc InterfaceChecks.v
  coqc FirstAnswer.v
  coqc OrderedAnswers.v
  coqc OrderedSound.v
  coqc OrderedLaws.v
  coqc OrderedInclusion.v
  coqc OrderedRefinement.v
  coqc OrderedDemand.v
  coqc OrderedInterface.v
  coqc OrderedCheck.v
  coqc OrderedCore.v
  coqc OrderedExamples.v
  coqc Review18Checks.v
  coqc OrderedProbes.v
  coqc OrderedRules.v
  coqc OrderedDerivation.v
  coqc AnswerSets.v
  coqc SetObservations.v
  coqc SetAnswers.v
  coqc SetSound.v
  coqc SetRefinement.v
  coqc SetSubstitution.v
  coqc SetLaws.v
  coqc SetInterface.v
  coqc SetMeaning.v
  coqc SetCollectors.v
  coqc SetProbes.v
  coqc ReadingSound.v
  coqc SetRuleSound.v
  coqc SingleAnswer.v
  coqc SetDemands.v
  coqc FullConsumers.v
  coqc PublicContexts.v
  coqc SetCases.v
  coqc SetSharing.v
  coqc SetBinding.v
  coqc SetClaims.v
  coqc SetCore.v
  coqc CollectorCut.v
  coqc Review19Checks.v
  coqc SharingBoundary.v
  coqc Review20Checks.v
  coqc BindingBoundary.v
  coqc Review21Checks.v
  coqc SetChecks.v
  coqc SetBattery.v
  coqc ModeCore.v
  coqc ModeCounts.v
  coqc ModeFrames.v
  coqc ModeCases.v
  coqc ModeChecker.v
  coqc ModeSound.v
  coqc ModeOverlay.v
  coqc ModeAgreement.v
  coqc ModeErasure.v
  coqc ModeEvidence.v
  coqc ModeChecks.v
  coqc Review24Checks.v
  coqc ModeSpecialise.v
  coqc TupleSamples.v
  coqc TuplePatterns.v
  coqc TuplePrecision.v
  coqc TuplePatternAgreement.v
  coqc TuplePatternChecks.v
  coqc Review25Checks.v
  coqc TupleTraversal.v
  coqc TupleLines.v
  coqc TupleInduction.v
  coqc TupleRecursion.v
  coqc TupleWitness.v
  coqc TupleCertificates.v
  coqc TupleRecursiveAgreement.v
  coqc TupleRecursiveChecks.v
  coqc Review26Checks.v
  coqc Review27Checks.v
  coqc TupleLengths.v
  coqc TupleComposition.v
  coqc TupleCompositionSound.v
  coqc TupleRotate.v
  coqc TupleCompositionChecks.v
  coqc TupleStarts.v
  coqc TupleQueryShape.v
  coqc TupleStartQueries.v
  coqc Review28Checks.v
  coqc FirstOrderCore.v
  coqc FirstOrderChecker.v
  coqc FirstOrderFrames.v
  coqc FirstOrderSound.v
  coqc FirstOrderDepth.v
  coqc FirstOrderBindings.v
  coqc FirstOrderExamples.v
  coqc FirstOrderResults.v
  coqc FirstOrderChecks.v
  coqc FirstOrderBridge.v
  coqc RuleCore.v
  coqc RuleChecker.v
  coqc RuleSound.v
  coqc RuleRuns.v
  coqc RuleExamples.v
  coqc TupleBridge.v
  coqchk -bytecode-compiler yes -silent Compatibility ProgressErasure Review6Checks FilterChecks Review8Checks RankBoundary RankedChecks Review9Checks Review10Checks Review11Checks Review12Checks Review13Checks UnknownChecks DisciplineChecks Review15Further Balanced Review16Checks Review17Checks ClassUnfold ClassEquations ConsumerBoundary InterfaceChecks OrderedCore OrderedExamples SetCore SetProbes SetChecks SetBattery CollectorCut Review19Checks SharingBoundary Review20Checks BindingBoundary Review21Checks Review24Checks TuplePatternChecks Review25Checks TuplePrecision TupleRecursiveChecks Review26Checks Review27Checks TupleCompositionChecks Review28Checks FirstOrderBridge RuleRuns RuleExamples TupleBridge
)
```

All `Print Assumptions` commands should report `Closed under the global context`.
The example proofs are checked alongside the general theorems.

To repeat the optional 1,614-producer collector test from
[Review 19](REVIEW-19.md), use the same proof directory. The test
takes several minutes. [SingleAnswer.v](SingleAnswer.v) contains
the general proof and is part of the normal build.

```sh
sed -n '280,283p;899,950p' REVIEW-19.md > "$proofdir/Sweep19.v"
(cd "$proofdir" && coqc Sweep19.v && coqchk -bytecode-compiler yes -silent Sweep19)
```

The optional [Review 20](REVIEW-20.md) sweep compares 28 proposed rewrites
on a finite set of operands. It uses sampled runs and consumers. The
general laws and counterexamples are in the normal build.

````sh
sed -n '/^```coq$/,/^```$/p' REVIEW-20.md | sed '1d;$d' > "$proofdir/Appendix20.v"
(cd "$proofdir" && coqc Appendix20.v && coqchk -bytecode-compiler yes -silent Appendix20)
````

The optional [sharing sweep](sweeps/SharingSweep.v) reuses the 27
schemas, sampled runs and 45 public settings of [Review 21](REVIEW-21.md).
It compares **every output claim** at each setting. Extract the review's
helper modules and operand pool, stopping before its fixed list of claims.
Run from this directory after the build. This takes several minutes.

```sh
sed -n '/^Require Core Safety/,/^From Coq Require List Bool Arith Lia\./p; /^Module H\.$/,/^Definition claims :/p' REVIEW-21.md |
  sed '$d' > "$proofdir/Pool21.v"
echo 'End Sharing.' >> "$proofdir/Pool21.v"
cp sweeps/SharingSweep.v "$proofdir/"
(cd "$proofdir" && coqc Pool21.v && coqc SharingSweep.v)
```

Each row reports the schema number and four counts of pairs. The first
counts matching run samples. Among those pairs, the next three count
losses from sharing, from copying, and in both directions. Across the
original schemas 26,457 pairs match on sampled runs, 215 lose an
approval from copying and none lose one from sharing. The additional
row `(201, (1, 1, 1, 1))` is the example in [BindingBoundary.v](BindingBoundary.v).
It loses a different approval in each direction. Its runs are proved
equal for all inputs in the normal build.
