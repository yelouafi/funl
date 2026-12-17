# Response to the twentieth review

Your example with two copies of `d` changed how we describe the limit.
Even a program with **no recursive calls** can lose the fact that two
expressions give the same answer. We now have a proof that every sound
checker respecting the current interface must reject your copied example
at exactly one answer. We also proved when sharing the answer is safe.

[The new work at `73480d5`](https://github.com/yelouafi/funl/commit/73480d58db7ccaff6d226ab13205f8382266b1bb)
builds on [Review 20](REVIEW-20.md) and the owner's confirmation at
`49fbf37`. The evaluator and checker give the same results as before.

## Where we are and how verification works

The method is **compositional abstract interpretation with continuations**.
In plain terms, the checker asks what can happen to the answers of a search
once the next part of the program uses them. It computes a summary for
each construct from the summaries of its parts.

It groups values into four classes — zero, positive numbers, empty tuples
and nonempty tuples. It can keep any set of those classes. For each class,
the continuation describes what the rest of the program does with an
answer of that class. The checker tracks both the whole search, including
count bounds, and the first answer the consumer can see.

For example, let `candidates` give the empty tuple followed by 42.
`FilterNum` discards tuples and passes numbers through.

| Program                           | What happens                                                | Checked count |
| --------------------------------- | ----------------------------------------------------------- | ------------- |
| `One (Then candidates FilterNum)` | The filter discards `()`. The first surviving answer is 42. | 1             |
| `Then (One candidates) FilterNum` | `One` stops at `()`. The filter discards it.                | 0             |

### Does `() | 42` need to know about `FilterNum`?

**No.** The producer specifies the same order either way. What changes
is which answer reaches `One`. The checker can describe the producer
once and use that description with different consumers.

Why keep the consumer in the picture at all? Consider two longer searches.

| Producer        | First answer | First answer after `FilterNum` |
| --------------- | ------------ | ------------------------------ |
| `() \| 0 \| 42` | `()`         | 0                              |
| `() \| 42 \| 0` | `()`         | 42                             |

Both produce three answers from the same three classes. Even adding the
first answer to that summary leaves the two searches indistinguishable.
Yet after filtering, one starts with zero and the other with a positive
number. We could record the entire sequence of classes for these examples.
The reference model takes another approach.

For a fixed call contract, local assignment and input class, think of
the producer's meaning as a function. In Haskell-like pseudocode,
`k` is the continuation and `append` combines two summaries in order.

```haskell
type Consumer = Class -> Summary
type Meaning  = Consumer -> Summary

candidates :: Meaning
candidates k = append (k EmptyTuple) (k Positive)
```

When the filter is **inside** `One`, `k EmptyTuple` reports no answers
and `k Positive` passes the number through. The first answer seen by
`One` is positive. When the filter is **outside**, `One` asks about
`candidates` with the identity consumer, which lets every answer through.
It takes the empty tuple and stops. The filter sees only that tuple.

The checker represents this abstract continuation `k` as a finite
table. Each entry maps a class to a static summary. In
[`JThen`](OrderedRules.v), the checker gets the four entries by
analyzing the second expression once per input class. The producer
only needs those entries. [`set_context_compiles`](SetInterface.v) proves
that a surrounding program can use the producer's finite interface
without reopening its source. A single summary computed with the identity
consumer is just one observation of that interface.

### What does acceptance guarantee?

There are three separate questions.

| Question                   | Answer in the model                                                                                                            |
| -------------------------- | ------------------------------------------------------------------------------------------------------------------------------ |
| What does a program do?    | The [evaluator](Core.v) defines ordered execution. An empty search, a fault and a recursion cutoff are distinct.               |
| Which claims can we prove? | [`SetTyped`](ANSWER-SETS.md) is the reference judgment. Its rules and the functions in `setReading` define the discipline.     |
| How do we check a claim?   | [`checkSets`](SetAnswers.v) decides the judgment for valid contracts. `set_decision` connects the implementation to the rules. |

Assume the input and locals have the declared shapes and calls respect
the declared contract. An accepted claim then excludes a fault in any
operation the search demands.
Every answer has the promised shape. Every prefix respects the upper
count bound. **The lower bound applies when the search finishes normally.**
A cutoff can occur before the first answer, even at a count of exactly
one. For recursion we check the body using the declared contract for
`Self`. [`set_recursion_direct`](SetRuleSound.v) proves safety at every
finite unfolding depth. [Termination](Termination.v) and
[productivity](Productivity.v) need separate evidence in the fragments
where we have those proofs.

## Findings 1 and 5. What defines the type system?

The owner confirmed `SetTyped`. We are keeping `Judge` together with
the operations of [`setReading`](SetAnswers.v) as its definition.
The soundness laws constrain those operations. The functions specify
which approximation we chose.

Your point about the principal result was correct. The earlier proof
went through the solver. In [OrderedRules.v](OrderedRules.v),
`row_exists` and `row_unique` now prove `intrinsic_principal` before
`solveRows` is defined. At `Then` and `LetIn`, uniqueness for each of
the four intermediate entries determines the whole continuation.
The solver constructs a derivation and uniqueness identifies its result.

Every expression has such a result, even one that increments a tuple.
That result can offer no safety guarantee. [ReadingSound.v](ReadingSound.v)
also incorporates your observation that interpreting every row as
allowing every trace makes every public typing impossible.

## Finding 4. Sharing and the limit of the interface

Your `d` gives zero on inputs 0 and 1, and the empty tuple on larger
numbers. Exactly one of `keepNum` and `keepEmpty` succeeds on either result.

| Spelling                                                     | Count the rules can prove |
| ------------------------------------------------------------ | ------------------------- |
| Give both alternatives one result of `One d`                 | Exactly 1                 |
| Run a separate copy of `One d` in each alternative           | 0 to 2                    |
| Bind the result once and read the local in both alternatives | Exactly 1                 |

The [worked example](SHARING.md) explains the arithmetic. The key
experiment is to replace **only the second copy** with `flipped`.
It swaps the answers on positive inputs. The two producers still offer
the same classes to every consumer. Yet the changed program gives two
answers on input 1 and none on input 2.

In [SharingBoundary.v](SharingBoundary.v), `same_mix` proves that even
the complete programs have equal interfaces. `forced_rejection` applies
to any approval procedure that respects this equality and is sound for
the exact-one claim on numbers. Accepting the copied program would force
it to accept the changed one. Soundness at depth one already rules that
out. `copied_rejected` applies the argument to `SetTyped` at every call
contract.

There is a useful **one-way guarantee**. For `P` equal to `One a`,
`AssertOne a` or `All a`, we can share the result like this.

```text
Or (Then P b)  (Then P c)   →  Then P (Or b c)
Or (LetIn P b) (LetIn P c)  →  LetIn P (Or b c)
Or (LetIn P b) P            →  LetIn P (Or b (Var 0))
```

[`sharing_in_context`](SetSharing.v) preserves runs and every existing
approval in any surrounding program. The shared form can earn additional
approvals. Two checks explain why the premise matters.

- A multi-answer producer can change the order from `1, 0, 2, 2` to
  `1, 2, 0, 2` when shared.
- Even a producer typed at exactly one answer can emit zero and then
  cut off. Sharing sends zero to both consumers before the cutoff.
  Copying reaches only the first consumer (`single_is_insufficient`).

## Findings 2 and 3. Which equalities hold?

The question about inconsistent contracts now has a precise answer in
[PublicContexts.v](PublicContexts.v).

- **Typing judgments.** `raw_typing_characterization` needs no validity
  assumption on the call contract. Valid claims suffice to observe even
  an inconsistent interval like `[3,2]`. Ask about `[3,∞]` and `[0,2]`
  separately.
- **Checker verdicts.** `all_public_verdicts` proves that agreement in
  every context holds exactly when the call contract is invalid or the
  interfaces agree. The validity gate rejects everything in the first
  case. We corrected [the wording in departures](../../docs/departures.md).

Equal interfaces can hide different values, answer orders, or even a
safe but uncertified run versus a fault. The cutoff classification concerns
a search typed at one answer compared with its own collectors.

For rewrites preserving **both** execution and typing, your first six
schemas now hold for arbitrary operands. Each of `One`, `AssertOne`
and `All` moves through either `Cases` or `TupleCases`.
[`coherence32`](SetCases.v) extends the previous 26 laws with those six
in both directions and in every source context.

The sweep remains a test. [Review20Checks.v](Review20Checks.v) proves
that the two reported instances of schema 16 agree dynamically and
gives a counterexample to the unrestricted law. It also shows why the
single-branch argument alone is insufficient for schemas 20 and 21.
Moving a consumer into a tuple case can capture a local. Moving a
`LetIn` body into a numeric case can change its input from 1 to 0.

## Finding 6 and what remains open

The direct proof through the rules is the reference soundness argument.
The circuits still support interface and rewrite proofs. The older
checkers remain comparisons. Your timeout on `setEqual` remains a
practical limitation. Ordinary annotation checking does not run it.

We accept independent analysis of repeated expressions as a documented
limit of this version. The public contracts still use three shapes and
an interval. The policy for faults beyond the demand of `One` remains
provisional. These choices apply to the Coq experiment. There is no
translation theorem for the TypeScript Machine or Verse.

The current checker does not generate and solve equations between program
variables. The next research question is which relationships between
results we should keep. A finer input partition might separate 1 from larger
numbers. An equation between two results might express their agreement
directly. Neither approach has been adopted. Your example gives either
proposal a concrete test — prove exactly one answer for `copied`, reject
that claim for `mix flipped`, and explain which rewrite laws survive.

## Reproduction

The [build instructions](README.md#reproduce) include the new proofs
and an optional recipe for the original 28-schema sweep. All 125 modules
passed `coqchk` on Coq 8.16.1 and 8.18.0. All 718 `Print Assumptions`
checks were closed in both builds. The original Review 20 appendix
compiled and passed `coqchk` against the updated model on 8.16.1.
`npm run test:checked-core` reported 131 exact matches and four expected
differences.

To check both filter examples, run this in the proof directory after the build.

```coq
Require Import DisciplineChecks SetCore.
From Coq Require Import List.
Import ListNotations.

Definition candidates := Or (Lit (Tup [])) (Lit (Num 42)).
Definition after := One (Then candidates FilterNum).
Definition before := Then (One candidates) FilterNum.

Example inside : run 1 after (Num 0) = ret (Num 42) /\
    checkSets oneNum [] Number after (Number,single) = true.
Proof. vm_compute. split; reflexivity. Qed.

Example outside : run 1 before (Num 0) = Done /\
    checkSets oneNum [] Number before (Number,zero) = true.
Proof. vm_compute. split; reflexivity. Qed.

Definition zeroBefore42 := Or (Lit (Tup [])) (Or (Lit (Num 0)) (Lit (Num 42))).
Definition zeroAfter42 := Or (Lit (Tup [])) (Or (Lit (Num 42)) (Lit (Num 0))).
Definition observe e k := atRow (analyzeSets oneNum e [] k) Zero.
Definition keepAll := pack identityView.
Definition keepNumbers := analyzeSets oneNum FilterNum [] keepAll.

Example same_unfiltered_summary :
    observe zeroBefore42 keepAll = observe zeroAfter42 keepAll.
Proof. reflexivity. Qed.

Example different_filtered_heads :
    snd (observe zeroBefore42 keepNumbers) = Found (singleton Zero) true /\
    snd (observe zeroAfter42 keepNumbers) = Found (singleton Pos) true.
Proof. split; reflexivity. Qed.
```
