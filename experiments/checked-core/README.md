# How much search can we keep with a static safety guarantee?

This experiment on `explore/checked-core` starts with the distinction between
**finding no answer** and **doing something invalid**. [Core.v](Core.v)
defines a small language, its evaluator, a decidable checker and proofs in Coq.
It has no dependency on the browser demo. The proofs apply to this language
alone. In particular there is no translation theorem about funl or Verse.

## Three questions about one definition

The model checks a body once, with no unfolding budget. Each judgment is a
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
give `AtLeast 1`. A recursive call can return an arbitrarily large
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

`inferCounts domain declaration fixedShapes body` returns `None` if the
safety or structural termination check fails. Otherwise it returns
`Some f` where `f : nat -> bounds`. The checker builds the recurrence
from the syntax. It needs no input values, sample lengths or recursion
budget. Here are examples after importing [SizeChecks.v](SizeChecks.v).

```coq
Eval compute in prefixIndex 3.  (* B 4 (Some 4) *)
Eval compute in evenIndex 3.    (* B 0 (Some 0) *)
Eval compute in eitherIndex 2.  (* B 0 (Some 2) *)
```

`Each` gives exactly r answers on a tuple of known rank r. Choice adds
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
separate Coq proofs. Querying a large rank can be costly because
`through` may revisit smaller ranks. The original declaration still
governs `accepts` and `AssertOne`. Both contracts apply, and each can
be more precise on different expressions. For example, the size pass
alone gives `FilterNum` [0,1] even on a statically numeric input.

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

- An inverted interval is rejected at the declaration and every
  `Cases` or `TupleCases` annotation. The lower bound alone still cannot force an answer.
- A zero upper bound annihilates an unbounded factor in sequencing.
  `One` preserves a zero upper bound. The shape of an impossible arm can
  still widen a join. The size pass can recover the rank of some tuples.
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

The central open question is how much **bidirectional information flow**
we can regain. A useful experiment should accept something genuinely
relational, while keeping the existing obligations explicit.

1. **Patterns and modes.** Introduce a store and a judgment tracking which
   variables are ground before and after a goal. Permit a goal to bind
   fresh outputs in each alternative. Use `forwardAppend_exact` as the
   specification of `append(in,in,out)` and try to run the same equations
   in mode `append(out,out,in)`. A known tuple of length n
   admits n+1 ordered splits in the second mode. Prove each answer satisfies
   the same concatenation relation and no bindings leak between alternatives.
   This tests backwards execution without a general suspension scheduler.
2. **Refinements.** Track the lengths of both components of a split and
   prove their sum is the input length. Investigate how indexed counts
   can discharge assertions. Keep arbitrary executable
   predicates as filters. Using one as an assertion requires evidence that
   it succeeds exactly once on the inputs reaching it.
3. **Out-of-order equations.** Try scheduling a dependency-respecting
   sequence within a pure deterministic block. Prove the transformation
   preserves the observations. Moving work across choice, a possible fault,
   divergence or `One` needs a separate argument. Reject unsupported modes.
4. **Open answers and suspension.** Allow an answer to share a live variable
   with its caller. At this point an answer stream of ground values cannot
   express the interaction. Compare a store-transforming semantics with a
   semantics that exposes requests for bindings. Require a new composition
   proof before reusing the count rules.

These are research questions. The model has one first-order recursive
definition, no higher-order values, no shared heap, no general unification,
and no arbitrary type calculations. A rejected term means the checker
could not establish its contract. It need not have a failing execution.

## Reproduce

With Coq 8.16.1 and its standard library, from this directory, run in a
temporary directory to keep generated files out of the repository.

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
  coqchk -silent ProgressErasure Checks Tuples SizeChecks Splits
)
```

All `Print Assumptions` commands should report `Closed under the global context`.
The example proofs are checked alongside the general theorems.
