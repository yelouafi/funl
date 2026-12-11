# How much search can we keep with a static safety guarantee?

This experiment on `explore/checked-core` starts with the distinction between
**finding no answer** and **doing something invalid**. [Core.v](Core.v)
defines a small language, its evaluator, a decidable checker and proofs in Coq.
It has no dependency on the browser demo. The proofs apply to this language
alone. In particular there is no translation theorem about funl or Verse.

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

The second theorem, `more_fuel`, says increasing depth can only fill in a
`Cut`. An answer cannot disappear, an exhausted search cannot gain answers,
and a fault cannot be repaired by more unfolding. These finite observations
define the semantics here. There is no separate scheduler or notion of
suspension. No theorem promises termination or eventual production of an
answer.

Consider two recursive bodies.

- `Self` can have count [1,1]. Every observation is `Cut`. A user interface
  should describe this contract as “exactly one on completion”.
- `Or Input Self` produces the input forever. At depth two we already have
  two answers followed by `Cut`. The checker refuses [1,1] even though the
  search never exhausts. It accepts [0,∞].

This distinction is stronger than checking counts only on completed runs.
A consumer may have observed too many results before a search finishes.

## Where the proof comes from

An expression is a search from an input to a sequence of answers. The
checker computes an output shape and count interval compositionally.

| Construct     | Static rule                                              | Reason                                               |
| ------------- | -------------------------------------------------------- | ---------------------------------------------------- |
| `Or p q`      | Join shapes, add bounds                                  | Exhausting both searches concatenates their answers. |
| `Then p q`    | Check q on p's output shape, multiply bounds             | Each answer of p starts one search of q.             |
| `One p`       | Cap the bounds at one                                    | Only the first answer is demanded.                   |
| `AssertOne p` | Require the interval to lie inside [1,1]                 | The check needs exactly one answer and exhaustion.   |
| `Each`        | Tuple → number, [0,∞]                                    | Enumerate in index order.                            |
| `All p`       | Require numeric answers, produce one tuple on completion | Collection includes duplicates and the empty tuple.  |
| `Cases q z p` | Check zero and predecessor arms against q                | Both branches preserve the common annotation.        |
| `Self`        | Check input compatibility, use the declaration           | The recursive assumption applies one depth lower.    |

`infer_sound` proves that if the supplied interpretation of recursive calls
honours the declaration, one evaluation of the body honours the inferred
specification. `sound` then inducts on depth. At zero, `Cut` meets every
partial contract. The step uses the preceding depth as the interpretation
of calls. The checker runs once, with no unfolding budget.

This proof depends on the meaning of composition. With `Then p q`, q
can only consume answers from p. It cannot inspect or suppress a pending
choice inside p. For instance, in `Then Self (Fail Number)` the
failure is reachable only when the recursive call yields an answer. The
Machine's check ahead of a fork can instead see a caller's failure before
a callee has yielded anything.

For tuples the check of `All (Then Each Inc)` works for every length.
A separate theorem `map_exact` proves the actual answer is the elementwise
increment of the input. This implies length and order preservation. The
ordinary shape checker itself does not infer that relation. Likewise
`count_exact` proves a particular recursive example terminates at sufficient
depth, beyond the guarantee of the general checker.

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
cp Core.v "$proofdir/"
(cd "$proofdir" && coqc Core.v && coqchk -silent Core)
```

Both `Print Assumptions` commands should report `Closed under the global context`.
The examples are checked with the rest of the file.
