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

For example, take numbers as input and output. Use [0,∞] for the first four rows and [1,1] for the last.

| Body                       | accepts | productive | total | What a consumer sees                           |
| -------------------------- | ------- | ---------- | ----- | ---------------------------------------------- |
| `Self`                     | yes     | no         | no    | No answers, no exhaustion                      |
| `Or Self Input`            | yes     | no         | no    | The left recursion never reaches the right arm |
| `Or Input (Then Inc Self)` | yes     | yes        | no    | Starting at 4 gives 4, 5, 6, …                 |
| `One (Or Input Self)`      | yes     | yes        | no    | Just the input, then exhaustion                |
| `sumTo`                    | yes     | yes        | yes   | Starting at 4 gives 10, then exhaustion        |

The fourth row shows the limits of a syntactic test. The decreasing-argument
check fails. Still, at the tighter signature [1,1], `bounded_productive_ends`
proves termination. Ask for two answers. Productivity promises two answers or
exhaustion at some depth. The upper bound excludes two answers.

[Checks.v](Checks.v) contains the examples and regression proofs.
[REVIEW.md](REVIEW.md) reviews the earlier model at `69a79c4`. Its appendix
has been adapted to the current language in [Erasure.v](Erasure.v).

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

| Construct     | Static rule                                              | Reason                                                                       |
| ------------- | -------------------------------------------------------- | ---------------------------------------------------------------------------- |
| `Or p q`      | Join shapes, add bounds                                  | Exhausting both searches concatenates their answers.                         |
| `Then p q`    | Check q on p's output shape, multiply bounds             | Each answer of p starts one search of q.                                     |
| `One p`       | Cap the bounds at one                                    | Only the first answer is demanded.                                           |
| `AssertOne p` | Require the interval to lie inside [1,1]                 | Passing needs one answer and exhaustion. A second answer faults immediately. |
| `Each`        | Tuple → number, [0,∞]                                    | Enumerate in index order.                                                    |
| `All p`       | Require numeric answers, produce one tuple on completion | Collection includes duplicates and the empty tuple.                          |
| `Cases q z p` | Require numeric input and check both arms against q      | Both branches preserve the common annotation.                                |
| `Var i`       | Use the shape of binder i                                | Lookup has exactly one answer in scope.                                      |
| `AddVar i`    | Require two numbers                                      | Add the current input and binder i.                                          |
| `LetIn p q`   | Check q with a fresh local, multiply bounds              | Each result of p supplies a binding for q.                                   |
| `Self`        | Check input compatibility, use the declaration           | The recursive assumption applies one depth lower.                            |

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
environment. Its caller retains the old environment when it resumes.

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
`sum_all` calculates the exact result for every natural number.

The rank of a number is its value and the rank of a tuple is its length.
The checker tracks three facts relative to the current invocation's initial
rank, namely strictly smaller, no larger, or unknown. Taking a predecessor
of a no-larger number yields a smaller one. Direct reads preserve the fact
through a local or a `Then`. Arithmetic forgets it. Every `Self` must receive
a strictly smaller input. Thus the predecessor arm `Then Inc Self` fails the
test because the increment can restore the original input. The proof of
`reset_cut` confirms that it loops on 1. Saving the predecessor and calling
on that saved value passes, as `throughLocal` demonstrates.

## Productivity and demand

The second progress test tracks whether an answer has reached the consumer
before recursion. At `Or Input (Then Inc Self)`, observing k+1 answers
requires one immediate answer followed by at most k more from the recursive
call. Induction on k proves that depth k suffices for k answers or
exhaustion in this guarded fragment. The other route to productivity uses
the termination theorem and the rank bound.

Only input, a literal, a local read, increment or addition in the left arm
count as immediate outputs. The shape checker ensures they succeed.
`Then` and `LetIn` consume answers from their first operand internally.
The guard test requires that operand to be free of recursive calls.
`AssertOne` and `All` need exhaustion and the guard test also excludes
recursive calls underneath them. A structurally decreasing definition
can still pass the separate termination test, even under `All`. The
analyses are sufficient and conservative. They do not combine a decreasing
phase and a streaming phase within the same definition.

## What the review changed

- An inverted interval is rejected at the declaration and every `Cases`
  annotation. The lower bound alone still cannot force an answer.
- A zero upper bound annihilates an unbounded factor in sequencing.
  `One` preserves a zero upper bound. The shape of an impossible arm can
  still widen a join, and the checker does not infer tuple lengths.
- Removing every `AssertOne` preserves acceptance and extends the trace
  at the same depth (`erase_accepts`, `erasure`). Completed observations
  are equal (`completed_erasure`). For a total definition equality holds
  at every depth above the rank bound (`total_erasure`).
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
   fresh outputs in each alternative. For tuple concatenation, try both
   `append(in,in,out)` and `append(out,out,in)`. A known tuple of length n
   admits n+1 ordered splits in the second mode. Prove each answer satisfies
   the same concatenation relation and no bindings leak between alternatives.
   This tests backwards execution without a general suspension scheduler.
2. **Refinements.** Express the split count and length equation statically.
   Start with decidable length constraints. Keep arbitrary executable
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
  coqc Termination.v
  coqc Productivity.v
  coqc Checks.v
  coqchk -silent Checks
)
```

All `Print Assumptions` commands should report `Closed under the global context`.
The examples are checked with the rest of the file.
