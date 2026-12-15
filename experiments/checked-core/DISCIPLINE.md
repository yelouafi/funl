# Which rewrites can a programmer rely on?

This page describes the four-class baseline. The [reference judgment](ANSWER-SETS.md)
keeps sets of classes and a second observation for `One`. It preserves the
laws below. The baseline stays available for comparison.

Consider two searches on the same natural number. The first returns 5
if the input is zero. The second returns 5 if it is positive. Run both,
in order, with `Or`. How many answers do we get?

```text
Or (Cases tag five fail) (Cases tag fail five)
```

Each search can succeed or fail. Adding two independent intervals gives
zero to two answers. But each input takes exactly one of these paths.

| Input    | First search | Second search | Total |
| -------- | ------------ | ------------- | ----- |
| Zero     | 1            | 0             | 1     |
| Positive | 0            | 1             | 1     |

The [baseline rules](ClassTyping.v) add **within a row** before combining
rows. This is the key idea from [Review 16](REVIEW-16.md). It also works
for empty and nonempty tuples, including tuples of unknown length.
[ClassLaws.v](ClassLaws.v) proves the disjoint case identity for arbitrary
arms. [Review16Checks.v](Review16Checks.v) checks the example and its limits.

Import [CheckedCore.v](CheckedCore.v) for the baseline judgment. The
[original discipline](Discipline.v) remains available for comparison.
[Core.v](Core.v) defines the semantics under study. The [Machine comparisons](SPEC.md#what-carries-over-to-the-funl-machine)
help identify choices about demand and failure. No runtime rule changes here.

### Status of the design

[Review 17](REVIEW-17.md) asks which choices the owner has confirmed.
These five choices describe the **provisional experiment**. The proofs
establish their consequences. They remain open for language design.

- Case analysis is part of the typing rules.
- Classes distinguish one step, fixed independently of the program.
- The evaluator observes order. The baseline static interface forgets it.
- Separate calls share no inferred equality of their replies.
- A producer proved to have zero answers exempts its continuation.
  Both arms of `Or` and the entire argument of a collector are checked.

## Reading a judgment

```text
Typed q G x e (t,b)
```

Assume that recursive calls on numbers satisfy result contract `q`. The
nearest local has the first shape in `G`. Give expression `e` a current
input of shape `x`. Its answers have shape `t` and counts in interval `b`.

- A shape is `Number` (natural numbers), `Tuple` (flat lists of numbers)
  or `Any`. Inputs and local variables can use any of the three. The
  recursive interface for `Self` has a numeric input.
- `B lo hi` has an inclusive lower bound and an optional inclusive maximum.
  `None` means unbounded. `zero`, `single`, `optional` and `many` stand
  for 0, 1, 0–1 and 0–∞.
- Every demanded operation avoids `Wrong`. Every observed prefix respects
  the upper bound. The lower bound applies when the search ends with
  `Done`. A depth cutoff `Cut` leaves exhaustion open. Duplicate answers
  count and their order is observable.
- Ordinary failure is `Done` with no answers. It is safe under `optional`.
  A demanded increment of a tuple reaches `Wrong`, even when followed by
  failure.

[`typing_sound`](ClassSound.v) covers every environment matching `G`, every
matching input and every implementation of `Self` satisfying its assumption.
When the body establishes its own assumed contract at numeric inputs,
`typed_recursion` gives the guarantee at every finite unfolding depth with
the same fixed arguments. Recursive calls start with those fixed arguments
and don't inherit the caller's local bindings.

`Self` alone can have an exactly-one contract and cut off at every depth.
Typing alone gives neither termination nor productivity.

[One-step unfolding](ClassUnfold.v) also preserves every typing of a
client when the inlined body has its own assumed contract at numeric
inputs with **no fixed locals**. This is a one-way result under the same
contract. Copying a body that reads a fixed variable beneath a binder
can change its meaning. In `fixed_capture`, the original call returns the
fixed number 9 and the inlined code returns a locally bound empty tuple.

## How the rules compose

The public judgment requires a derivation for each matching input and
assignment of the locals. A number admits `Zero` and `Pos`, a tuple admits
`Empty` and `Cons`, and `Any` admits all four. Each internal judgment
`Derive q D x e k p` uses one such assignment `D` and input class `x`.
These four disjoint classes are called atoms in the Coq files.

The table `k` describes what the consumer does with **one** answer of each
class. The effect `p` describes the entire search followed by that consumer.
For example, `FilterNum` returns a zero unchanged, returns a positive number
unchanged and is silent on either kind of tuple.

| Effect       | Meaning                                              |
| ------------ | ---------------------------------------------------- |
| `Stream c b` | Safe with answer category `c` and count interval `b` |
| `Silent`     | Safe with no answers, possibly cut off               |
| `Unproved`   | No guarantee, including about safety                 |

An answer category can be one atom (`Exact Pos`) or a whole shape
(`Group Number`). A table has no separate slot for `Number`. Asking how
it handles a number combines the zero and positive entries, so those
answers cannot disagree with a separately chosen summary for numbers.
This is what restores the two input identities from Review 16.

The public consumer `emit` returns its answer unchanged. `DForget` permits
`Unproved` for any expression. For example, increment has no guarantee at
either tuple entry. `DSub` allows weakening an effect, including forgetting
a distinction between two classes. It cannot turn `Unproved` into safety.

Here are the main rules with the call assumption fixed.

```text
D, x ⊢ a ▷ k ⇒ p      D, x ⊢ b ▷ k ⇒ r
------------------------------------------ DOr
D, x ⊢ Or a b ▷ k ⇒ together p r

D, x ⊢ a ▷ h ⇒ p      for every atom y, D, y ⊢ b ▷ k ⇒ h(y)
----------------------------------------------------------- DThen
D, x ⊢ Then a b ▷ k ⇒ p

D, x ⊢ a ▷ h ⇒ p      for every atom y, y::D, x ⊢ b ▷ k ⇒ h(y)
-------------------------------------------------------------- DLet
D, x ⊢ LetIn a b ▷ k ⇒ p
```

`Then` changes the current input to each answer. `LetIn` keeps the original
input and binds one answer at a time. Both allow an intermediate table
`h`. For example, a number followed by a tuple, fed through `FilterNum`,
gives one answer. The two alternatives consult different entries.

`Cases` selects its arm from the input atom. On a positive input the
predecessor can be zero or positive, so the same guarantee must hold for
both. Similarly, the nonempty arm of `TupleCases` must handle both numeric
head classes and both tuple tail classes. The checker combines those
exclusive possibilities using the smallest covering interval and category.
`Inc` produces a positive number. `Each` is silent on empty tuples and
gives at least one number on nonempty tuples. `One` caps counts at one,
`All` uses silence or a positive minimum to learn whether the result
tuple is empty, and `AssertOne` requires an exactly-one guarantee.

### Zero answers and unreachable code

An external call with maximum zero supplies no answer to its consumer.
The checker normalizes that reply to `Silent` at its source.
[`canonical_infer`](ClassZero.v) proves that inference starting with
canonical table entries never creates a stream with maximum zero.
`zero_then` and `zero_let` cover **every** producer typed at zero, including
composites. The continuation may lack any safety guarantee.

This does not allow skipping the other arm of `Or`. If `Self` promises
zero answers, `Then Self fault` is safe. For `Or Self fault`, a cutoff
stops the search, but ordinary exhaustion reaches the fault. Both outcomes
of `Self` are allowed. This is a static policy about demanded operations.
The checker may still compute unused table entries.

### When ordinary interfaces are enough

[`then_cut` and `let_cut`](ClassComposition.v) prove that separately typed
components can be composed. For example, given a producer of shape `u`
with interval `d` and a consumer from `u` to `t` with interval `c`, the
composition has shape `t` with interval `times d c`. No reinspection of
either body is needed. `postcompose` proves the more general rule by
induction on derivations. A single intermediate contract can lose
information. For the mixed number and tuple example, it says only that
there are two answers of shape `Any`. Both could be tuples under that
contract. The more precise rule `DThen` remains available.

For separate checking at the full precision of `DThen`, the
[finite interface](INTERFACE.md) retains what the producer does with any
consumer. [`compile_context`](InterfaceComposition.v) handles all expression
contexts, including binders. [`checkSame_iff`](ClassInterface.v) decides
equality for a fixed recursive contract and **all** local assignments
and consumer tables. This equality guarantees the same typing verdicts.
Swapping alternatives shows why it cannot guarantee the same executions.

### Why substituting a value is safe

Suppose `x` is bound once to the answers of `1 | 2` and the body returns
`x | x`. The answer order is `1,1,2,2`. Copying the original search at
both occurrences would give `1,2,1,2`. This is an observable difference
even though the shape and count agree.

[`substitution_run`](ValueSubstitution.v) proves execution agrees when
locals are simultaneously replaced by values or renamed into a matching
environment. Index zero refers to the nearest binder. The substitution
lifts under both `LetIn` and the nonempty arm of `TupleCases`. Since
`AddVar` and `ConsVar` take an index, replacing their operand with a
constant introduces a local binding of the literal.

[`substitution`, `substitute_value` and `weakening`](ClassSubstitution.v) prove
preservation of typing, including replacement by a more specific value.
Replacing an `Any` local by a number can enable an additional proof.
Inserting a fresh local shifts references to older locals. For an actual
literal binding, `letLiteral` below gives equivalence in both directions.

## The rewrite contract

[`coherence23`](ClassEquations.v) covers the original
[sixteen equations](ClassLaws.v) and seven more from Reviews 15 and 17 in
either direction, chained together, and inside any
[expression context](PathLaws.v). Contexts may bind locals or use a hole
multiple times. Both sides have identical ordered traces for every open
call method, environment and input. They also agree as recursive bodies
at every depth and have the **same derivable types and counts**.
The theorem also gives equality of annotation decisions. The internal
judgments agree for every four-entry consumer table, including partial
ones. No separate monotonicity condition on the
consumer is required.

| Law                   | Left                       | Right                           |
| --------------------- | -------------------------- | ------------------------------- |
| Left input            | `Then Input a`             | `a`                             |
| Right input           | `Then a Input`             | `a`                             |
| Left failure          | `Or (Fail t) a`            | `a`                             |
| Right failure         | `Or a (Fail t)`            | `a`                             |
| Return local          | `LetIn a (Var 0)`          | `a`                             |
| Empty producer        | `Then (Fail t) a`          | `Fail t`                        |
| Choice grouping       | `Or (Or a b) c`            | `Or a (Or b c)`                 |
| Sequence grouping     | `Then (Then a b) c`        | `Then a (Then b c)`             |
| Producer distribution | `Then (Or a b) c`          | `Or (Then a c) (Then b c)`      |
| Nested first          | `One (One a)`              | `One a`                         |
| Duplicate under first | `One (Or a a)`             | `One a`                         |
| Nested assertion      | `AssertOne (AssertOne a)`  | `AssertOne a`                   |
| First after assertion | `One (AssertOne a)`        | `AssertOne a`                   |
| Literal binding       | `LetIn (Lit v) a`          | `substValues (replace v) a`     |
| Distribute binding    | `LetIn (Or a b) c`         | `Or (LetIn a c) (LetIn b c)`    |
| Empty binding         | `LetIn (Fail t) a`         | `Fail t`                        |
| First input           | `One Input`                | `Input`                         |
| First literal         | `One (Lit v)`              | `Lit v`                         |
| Assert literal        | `AssertOne (Lit v)`        | `Lit v`                         |
| Sequence after cases  | `Then (Cases t a b) c`     | `Cases t (Then a c) (Then b c)` |
| Filter increment      | `Then Inc FilterNum`       | `Inc`                           |
| Filter twice          | `Then FilterNum FilterNum` | `FilterNum`                     |
| First failure         | `One (Fail t)`             | `Fail t`                        |

The operational proofs reuse [the original equations](DisciplineLaws.v)
and check the seven additions directly. The static proof establishes
equality of whole tables, then lifts that equality through every context.
Arbitrary equality of executions does not imply equal typings.

### Where stronger equations fail

- **Discarding answers.** `right_zero_iff` proves that `Then e (Fail t)`
  behaves like `Fail t` on every open run exactly when `e` exhausts normally
  on every such run. A fault survives, and so does a cutoff. Statically,
  `discard_effect` proves that any typed producer followed by failure
  yields `Silent` ([proof](ClassZero.v)). That effect permits both `Cut` and `Done`.
- **Undemanded code.** `One (Or Input fault)` always returns the input.
  The rules still require evidence about both alternatives. The body lacks
  the exactly-one numeric typing that `Input` has at numeric inputs.
  [The tests](Review16Checks.v) keep this limit visible.
- **Order.** Choice and sequencing are not commutative. Distributing over
  a choice of consumers changes the order too. For inputs 1 and 2, applying
  `Or Input (Lit (Num 0))` to each gives `1,0,2,0`. Running the two
  consumers separately over the whole producer gives `1,2,0,0`.
- **Repeated tests.** A single split on the input works in the opening
  example. Two separate splits on its predecessor can still lose agreement.
  `nested_gap` exhibits identical runs with different typings. The classes
  are fixed independently of source syntax.
- **Repeated calls.** The checker makes no inference that two calls give
  the same answer. Under a zero-or-one contract, `bind_once_runs` proves
  equivalence for the review's example of reusing a tested answer.
  `bind_many` shows the limit. With two answers, calling again gives four
  results and using each tested answer once gives two.
- **Length and order.** `Then (All Input) Each` on numbers has a positive
  minimum but no inferred finite upper bound. Swapping alternatives
  preserves every static table (`order_erased`) even though it can change
  the result of `One`. The ordered experiment changes this last result.

## Checking a claim

The [soundness proof](ClassSound.v) is an induction on derivations and
uses the evaluator directly. Separately, [`principal`](ClassPrincipal.v)
shows that the inferred entry is derivable and below every derivable effect.
`public_principal` combines all matching input and local rows.
`decide_typing` proves that the algorithm accepts exactly the public
judgments with derivations. Rejection does not imply a bad execution.

For `Then a b`, the checker computes one table for `b` and passes that
table to `a`. A chain of 200 calls is a regression test. `LetIn` shares
the body's four tables across the original inputs. Enumerating assignments
can still cost exponentially much in the number of locals. No time or
depth budget is part of typing.

Use `checkAnnotation` to validate an explicit call contract and result
claim. It checks both intervals for consistency. The lower-level
`checkClaim` decides the raw logical judgment. A partial trace can satisfy
even contradictory bounds, for example when it cuts off immediately. Legacy
shape and count tags on `Fail`, `Cases` and `TupleCases` are inert here.
The claim is supplied separately. No syntax or runtime behavior changed.

After the [build](README.md#reproduce), try these examples in the directory
containing the compiled modules.

```coq
From Coq Require Import List.
Import ListNotations.
Require Import DisciplineChecks CheckedCore.

Eval vm_compute in checkAnnotation oneNum [] Number
  (Then mixedAnswers FilterNum) oneNum.                  (* true *)
Eval vm_compute in checkThen oneNum [] Number
  pairOfAnswers Inc twoNums oneNum.                      (* true *)
Eval vm_compute in checkThen oneNum [] Number
  pairOfAnswers Inc oneNum oneNum.                       (* false *)
Eval vm_compute in checkAnnotation oneNum [] Number
  hiddenFault oneNum.                                    (* false *)
```

`checkThen` checks the proposed intermediate contract and the per-answer
contract separately. A false result rejects that proposed split. Even a
false result for the whole expression only rules out this typing.

## What changed relative to the earlier checkers?

[`retains_typings` and `retains_annotations`](ClassInclusion.v) prove
that every old declarative typing with a valid call contract and every
old accepted annotation carry over, including open expressions. Validity
matters for raw claims. A contradictory call interval with a positive
minimum and zero maximum can only cut off. Normalizing it to `Silent`
forgets the impossible minimum. Both annotation checkers reject that
contract.

The [frozen first-phase checker](SPEC.md) is a different comparison.
On the 868 pairs from Review 15, the previous discipline accepted 361.
The baseline accepts 438, including 414 of the frozen checker's
440 approvals and 24 cases it leaves unknown. Both directions of inclusion
fail, as `beyond_frozen` demonstrates. [`frozen_compatible`](ClassInclusion.v)
proves that a frozen refutation rules out a derivation at that interface. On the wider 1,925 pairs the count
rises from 651 to 834. These are [computed examples](Review16Checks.v).

The scope here is ordinary variables and the existing search core.
Suspension, logic variables, unification and a choice of scheduling
semantics remain open.
