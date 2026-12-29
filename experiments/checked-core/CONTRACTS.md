# What does the checker prove?

Suppose a recursive call promises exactly two numbers. Is it safe to
increment every answer? Yes. Is it safe to keep just the first? That can
break the promise of two answers, even though the value has the right type.

```coq
Require Import Core ContractCheck.
Definition two := (Number, B 2 (Some 2)).
Eval vm_compute in checkContract two (Then Self Inc).   (* Some true *)
Eval vm_compute in checkContract two (One Self).        (* Some false *)
Eval vm_compute in checkContract (Number, many) Self.   (* Some true *)
```

[`checkContract q e`](ContractCheck.v) checks a body with **a numeric input
and no fixed arguments**. Local variables are allowed. The contract `q`
pairs an output shape (`Number`, `Tuple` or `Any`) with an interval
`B minimum maximum`. The maximum can be `None` for no upper bound.

Assume one function implements `Self` and meets `q` on every numeric
input. Does the body meet `q` on every numeric input, for **every** such
function? This is [the open obligation](Safety.v).

| Verdict      | Guarantee                                                                                                                                                                                                                   |
| ------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Some true`  | Every demanded operation avoids `Wrong`. Each answer has the promised shape. Every prefix respects the maximum. Exhausted searches also meet the minimum. This holds for the recursive definition at every unfolding depth. |
| `Some false` | `explainContract q e` gives an input and a legal implementation of `Self` that violate the obligation. The actual recursive definition might behave differently.                                                            |
| `None`       | The input sweep and stream proof were inconclusive, at least one symbolic path failed or lacked information, and every concrete trial passed.                                                                               |

Ordinary failure ends a search with zero answers. It satisfies an optional
contract. A demanded type error is `Wrong` and violates even `(Any, many)`.
A depth cutoff (`Cut`) leaves exhaustion open. In particular `Self` can
pass a contract promising exactly one answer on exhaustion even if the
closed definition never produces one. Progress and termination remain
separate judgments.

## Why combine these checks?

1. **Run the body with every call stopped.** [The representative input
   theorem](Symbolic.v) reduces all natural numbers to inputs from zero
   through `budget e` for this observation. One terminal violation suffices
   to refute. If every representative finishes safely and meets the count,
   the body is proved. Otherwise continue. This decides every body whose
   stopped runs all finish, including every call-free body.
2. **Check the entire reply by shape and count.** The
   [stream analysis](StreamBounds.v) computes what the rest of the
   program does with each answer. A successful proof covers every
   legal reply length, including those with no declared maximum.
3. **Check the ordered symbolic paths.** [The contract reader](ContractPaths.v)
   represents a call by its argument and the positions in its reply.
   Repeating the call shares every position and the end marker. Different
   positions may contain different shapes and numbers. All paths must
   pass to prove the obligation.
4. **Look for a concrete violation.** The checker evaluates the body with
   legal functions. An abstract failing path alone could be impossible.
   Concrete evaluation can also inspect tuples that the symbolic plan
   treats as opaque. The default suite reuses the optional trials and
   adds constant replies at the count bounds, using two above the minimum
   when unbounded. Invalid numeric replies are replaced by `Cut` before
   testing. The evidence records the function actually used.

The first step runs even if the syntax contains `Self`. Merely adding
`Or e (Then (Fail Number) Self)` around a call-free body would otherwise
switch off the exact check. The new proof (`sweep_extensional`) uses
equality of stopped runs, even when the budgets differ.

## How can a finite proof cover an unbounded reply?

Consider `Then Self Inc` under `(Number, many)`. Each answer is a number
and incrementing it produces one number. The checker multiplies the
call's interval by one. The result still allows any number of numeric
answers. Under `(Any, many)`, the same reasoning fails because a tuple
cannot be incremented. A concrete tuple reply refutes the obligation.

The [transfer function](StreamBounds.v) takes a consumer, a description
of what happens to one answer of a given shape. For `Then a b`, it
passes the consumer for `b` into `a`. When `a` is a choice, each arm sees
the same consumer before their results are combined. For example,
filtering a choice between a number and a tuple yields exactly one number.
Merging the two shapes into `Any` before filtering would lose that fact.

The three possible summaries are `Stream t b`, `Silent` and `Unproved`.
A stream carries a shape and count interval for the entire search.
`Silent` promises no answers and no fault, with a possible cutoff.
`Unproved` makes no promise. Only the first two can justify approval.
`One`, `All` and `AssertOne` first analyze their argument on its own
and then pass the result to the surrounding consumer.

The separate position-based reader remains useful for repeated calls.
For a finite maximum it can inspect every allowed position. Without a
maximum it exposes up to `minimum + 1` answers and checks for a further
answer. A further answer leaves a `Hole`. That still means missing
information. In the third query above, the stream proof succeeds before
the reader is needed. A successful stream proof never converts a hole
into exhaustion.

## What survives a rewrite?

[`contract_guarantees`](ContractLaws.v) collects the guarantees for this
entry point. The 13 equations in `law` preserve all three verdicts in
every expression context, even when it uses the rewritten body multiple
times. They include the units, associativity, distribution over a choice
of producers, returning a local binding and the laws for `One` and
`AssertOne`. The proof checks the stream transformations, ordered
symbolic paths and concrete runs of each equation.

For arbitrary expressions with equal open runs, **refutations transfer**
with the same suite, including when tuple inspection is opaque. Different
suites can never give opposite definite results. A proof on one side
and unknown on the other remain possible. On a covered body every
symbolic observation is definite. If that body is safe yet unknown,
`impossible_path` exhibits a failing path no legal run can follow. If
a concrete violation exists, `missed_test` shows it escaped the suite.

## What changed after Review 13?

[Review 13](REVIEW-13.md) found that the old checker, now called
`prefixContract`, left even `Self` unknown under unbounded contracts.
[PrefixCoverage.v](PrefixCoverage.v) proves this for every shape and
minimum. It also pinpoints every lost approval of `accepts` in that
checker. Exactly two conditions had to coincide. The sweep could not
decide, and at least one symbolic path lacked a definite observation.

The new checker has two inclusion proofs for numeric inputs with no
fixed arguments.

- [`stream_includes`](StreamInclusion.v) derives a stream proof from
  any `accepts` approval by induction over the body, allowing arbitrary
  consumers and narrower local shapes. [`includes_accepts`](ContractCheck.v)
  carries this to the public verdict, with no coverage premise.
- [`preserves_prefix`](ContractCheck.v) preserves every old definite
  result, including every refutation, for the same suite.

The [regressions](Review13Checks.v) explain why simply trying `accepts`
first would break a law. Take `e = Then firstElement Self`, where
`firstElement` packs the input into a singleton tuple and takes its
first element. Under `(Number, optional)` the interval checker accepts
`e` and rejects `Or e (Fail Tuple)`. The old symbolic checker returns
unknown for both. The new checker proves both.

There is a limit to the stronger result. In `new_boundary`, the two
bodies below have identical concrete runs and identical old symbolic
observations. Both used to get unknown.

```coq
Require Import Core ContractCheck.
Definition q := (Number, optional).
Eval vm_compute in checkContract q (Then (Then (All Input) (One Each)) Self). (* Some true *)
Eval vm_compute in checkContract q (Then (Then (All Input) Each) Self).       (* None *)
```

The stream analysis sees the bound of one from `One`. It loses the
length of a tuple constructed by `All`, so `Each` alone may appear to
produce many answers. This explains the extra premise in
`equivalentFor`. The 13 laws still hold in every context. Equality of
the old observations alone no longer suffices. The arithmetic example
`stage_boundary` also remains open when a subsequent call prevents
the sweep from deciding.

### How much search does this avoid?

The symbolic plan for `One (Then Self (Then Inc Self))` has 36, 304,
3,044 and 37,964 leaves at caps 1 through 4 under a numeric contract
with minimum zero. [`one_does_not_prune`](Review13Checks.v) proves
that wrapping **any** body in `One` leaves the full plan's leaf count
unchanged. These are counts of possible paths, independent of timing.

`dependent_fast` proves that the stream proof handles this family for
every upper bound, including no bound. The checker can therefore skip
the tree entirely. The cap-50 example runs the public checker. Cases
that still require the symbolic plan can remain expensive.

## What changed after Review 12?

[The regression proofs](Review12Checks.v) preserve the review's original
examples and test the new entry point alongside them.

| Body under the optional contract                                                           | `decideOpen` | `checkContract` |
| ------------------------------------------------------------------------------------------ | ------------ | --------------- |
| Unreachable error at `2x = 3`, at `3x = 4`, or after learning `x = 1` and testing `2x = 2` | Unknown      | Proved          |
| `firstElement` and `unpack []`                                                             | Unknown      | Proved          |
| `hidden` and `unpack [1;2]`                                                                | Unknown      | Refuted         |
| On `x = 1`, use `f(1)` after checking `f(x)`                                               | Unknown      | Unknown         |
| On `x = y = 1`, use `f(y)` after checking `f(x)`                                           | Unknown      | Unknown         |

In the last two rows rebuilding the call with the original variable
still works. The plan does not substitute every learned equation into
later call arguments. No parity or divisibility rules were added.

`preserves_decideOpen` proves that every definite result of the original
optional checker survives. [`verify`](SAFETY.md) remains available for
other input domains and fixed arguments. Where both checkers decide, they
agree. `verify` still proves `parityCross` where the combined checker returns
unknown. The earlier `no_fallback` result concerns selectors that retain
certain approvals and stay unknown when both checks do. It leaves open
stronger reasoning inside the plan.

The [question counts](Review12Checks.v) on one all-successor path grow
from 50 raw reads to 1,275 after normalization at depth 50. These are
observations of repeated reads. They establish neither an asymptotic
bound nor a timing explanation. The cost of repeated normalization remains open.
