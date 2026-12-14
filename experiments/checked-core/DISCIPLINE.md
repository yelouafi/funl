# Which rewrites can a programmer rely on?

Take a search that returns a number and then a tuple. Keep only numbers.
How many answers are left?

```text
(1 | ()) followed by FilterNum
```

Exactly one. But if the only thing we tell the filter is that its input
search produces two answers of type `Any`, both could be tuples. We have
lost the justification for even **one** success.

[The new rules](Discipline.v) let us reason about how the filter treats
each alternative before adding their counts. [Two proofs](DisciplineChecks.v)
show the difference. `filter_direct` derives exactly one number.
`no_positive_split` proves that **every** split into a single intermediate
shape and interval followed by a per-answer contract gives a minimum of
zero by multiplication on this example. The tuple must satisfy the
intermediate shape, and the filter can exhaust with no answers on it.

This is a language design experiment. We take [Core.v](Core.v) as the
semantics under study. The [Machine comparisons](SPEC.md#what-carries-over-to-the-funl-machine)
help identify choices about demand and failure. Agreement with the current
TypeScript implementation is not a design requirement.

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

[`typing_sound`](Discipline.v) covers every environment matching `G`, every
matching input and every implementation of `Self` satisfying its assumption.
When the body establishes its own assumed contract at numeric inputs,
`typed_recursion` gives the guarantee at every finite unfolding depth with
the same fixed arguments. Recursive calls start with those fixed arguments
and don't inherit the caller's local bindings.

`Self` alone can have an exactly-one contract and cut off at every depth.
Typing alone gives neither termination nor productivity.

## How the rules compose

The internal judgment is `Derive q G x e k p`. It reasons about running
`e` and processing **each** answer with a consumer `k`. The result of the
whole computation has effect `p`. A consumer is a table with one entry
per possible input shape.

| Effect       | Meaning                                     |
| ------------ | ------------------------------------------- |
| `Stream t b` | Safe with answer shape `t` and interval `b` |
| `Silent`     | Safe with no answers, possibly cut off      |
| `Unproved`   | No guarantee, including about safety        |

The public judgment uses the consumer `emit`, which returns each answer
unchanged. Only a derivation of `Stream t b` establishes the requested
contract. `DForget` permits `Unproved` for any expression. This lets us
describe a consumer such as increment whose tuple entry has no guarantee.
`DSub` can weaken evidence. It cannot turn `Unproved` into a safety proof.

For example, here is the table used in `filter_direct`.

| Shape received | Effect of filtering      |
| -------------- | ------------------------ |
| `Number`       | `Stream Number single`   |
| `Tuple`        | `Silent`                 |
| `Any`          | `Stream Number optional` |

The essential rules are the following. The call assumption is fixed in
each rule. We write `G, x ⊢ e ▷ k ⇒ p` for the internal judgment.

```text
G, x ⊢ a ▷ k ⇒ p      G, x ⊢ b ▷ k ⇒ r
------------------------------------------ DOr
G, x ⊢ Or a b ▷ k ⇒ together p r

G, x ⊢ a ▷ h ⇒ p      for every y, G, y ⊢ b ▷ k ⇒ h(y)
-------------------------------------------------------- DThen
G, x ⊢ Then a b ▷ k ⇒ p

G, x ⊢ a ▷ h ⇒ p      for every y, y::G, x ⊢ b ▷ k ⇒ h(y)
----------------------------------------------------------- DLet
G, x ⊢ LetIn a b ▷ k ⇒ p
```

`Then` changes the current input to each answer. `LetIn` keeps the original
input and binds one answer at a time. Both rules allow a choice of
intermediate table `h`. For the opening example, the two alternatives use
different entries of that table. Adding a single number and silence gives
a single number.

`Cases` and `TupleCases` take the interval hull of mutually exclusive
arms. `One`, `All` and `AssertOne` inspect their own search before passing
results to the consumer. `One` caps the count at one. `All` collects numbers
into a tuple. `AssertOne` needs an exactly-one guarantee. The other rules
cover literals, variables, numeric and tuple operations, failure and calls.

### When ordinary interfaces are enough

[`then_cut` and `let_cut`](Composition.v) prove that separately typed
components can be composed. For example, given a producer of shape `u`
with interval `d` and a consumer from `u` to `t` with interval `c`, the
composition has shape `t` with interval `times d c`. No reinspection of
either body is needed. `postcompose` proves the more general rule by
induction on derivations. This is a sufficient route to a proof.
`no_positive_split` explains why we also keep `DThen`.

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

[`substitution`, `substitute_value` and `weakening`](Principal.v) prove
preservation of typing, including replacement by a more specific value.
Replacing an `Any` local by a number can enable an additional proof.
Inserting a fresh local shifts references to older locals. For an actual
literal binding, `letLiteral` below gives equivalence in both directions.

## The rewrite contract

[`coherence`](DisciplineLaws.v) covers all sixteen equations below in
either direction, chained together, and inside any
[expression context](PathLaws.v). Contexts may bind locals or use a hole
multiple times. Both sides have identical ordered traces for every open
call method, environment and input. They also agree as recursive bodies
at every depth and have the **same derivable types and counts**.
[`annotation_coherence`](DisciplineLaws.v) gives equality of annotation
decisions. The internal judgments agree for monotone consumers, meaning
that narrowing an incoming shape never weakens their guarantee.

| Law                   | Left                      | Right                        |
| --------------------- | ------------------------- | ---------------------------- |
| Left input            | `Then Input a`            | `a`                          |
| Right input           | `Then a Input`            | `a`                          |
| Left failure          | `Or (Fail t) a`           | `a`                          |
| Right failure         | `Or a (Fail t)`           | `a`                          |
| Return local          | `LetIn a (Var 0)`         | `a`                          |
| Empty producer        | `Then (Fail t) a`         | `Fail t`                     |
| Choice grouping       | `Or (Or a b) c`           | `Or a (Or b c)`              |
| Sequence grouping     | `Then (Then a b) c`       | `Then a (Then b c)`          |
| Producer distribution | `Then (Or a b) c`         | `Or (Then a c) (Then b c)`   |
| Nested first          | `One (One a)`             | `One a`                      |
| Duplicate under first | `One (Or a a)`            | `One a`                      |
| Nested assertion      | `AssertOne (AssertOne a)` | `AssertOne a`                |
| First after assertion | `One (AssertOne a)`       | `AssertOne a`                |
| Literal binding       | `LetIn (Lit v) a`         | `substValues (replace v) a`  |
| Distribute binding    | `LetIn (Or a b) c`        | `Or (LetIn a c) (LetIn b c)` |
| Empty binding         | `LetIn (Fail t) a`        | `Fail t`                     |

The first thirteen reuse the existing [operational and stream laws](ContractLaws.v).
The last three are new. This is a specified family of rewrites. Arbitrary
equality of executions does not imply equal typings.

### Where stronger equations fail

- **Discarding answers.** `right_zero_iff` proves that `Then e (Fail t)`
  behaves like `Fail t` on every open run exactly when `e` exhausts normally
  on every such run. A fault survives, and so does a cutoff. Statically,
  `discard_effect` proves that any typed producer followed by failure
  yields `Silent`. That effect permits both `Cut` and `Done`.
- **Undemanded code.** `One (Or Input fault)` always returns the input.
  The rules still require evidence about both alternatives. The body lacks
  the exactly-one numeric typing that `Input` has at numeric inputs.
  `complete_but_untypable` shows why even the operational side condition
  for discarding answers by itself cannot guarantee static coherence.
- **Order.** Choice and sequencing are not commutative. Distributing over
  a choice of consumers changes the order too. For inputs 1 and 2, applying
  `Or Input (Lit (Num 0))` to each gives `1,0,2,0`. Running the two
  consumers separately over the whole producer gives `1,2,0,0`.

## Checking a claim

The judgment is inductive. Its soundness proof uses induction on derivations
and the sound operations of the [stream algebra](StreamBounds.v).
Separately, [`principal` and `decide_typing`](Principal.v) establish that
the existing stream transformer finds the most precise derivable effect
for a monotone consumer and decides the public judgment exactly. This is
completeness **for the rules**. A safe program may lack a derivation.

The monotonicity condition is necessary for arbitrary internal tables.
`monotonicity_needed` constructs a table that promises a number at `Any`
but offers no guarantee at `Number`. A derivation can then gain information
by forgetting that an input is numeric. `inferred_monotone` proves that
a table computed for a continuation from a monotone consumer cannot
behave that way. The public consumer `emit` is monotone.

Use `checkAnnotation` to validate an explicit call contract and result
claim. It checks both intervals for consistency. The lower-level
`checkClaim` decides the raw logical judgment. A partial trace can satisfy
even contradictory bounds, as `invalid_annotation` demonstrates. Legacy
shape and count tags on `Fail`, `Cases` and `TupleCases` are inert here.
The claim is supplied separately. No syntax or runtime behavior changed.

After the [build](README.md#reproduce), try these examples in the directory
containing the compiled modules.

```coq
From Coq Require Import List.
Import ListNotations.
Require Import Core Principal Composition DisciplineChecks.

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

For the common numeric interface, [`frozen_includes`](DisciplineChecks.v)
proves that every body typed at its own assumed contract passes the
[first-phase checker](SPEC.md). The converse fails. Its input sweep can
prove `hiddenFault`. The older three-way verdict and the new derivability
decision answer different questions.

The scope here is ordinary variables and the existing search core.
Suspension, logic variables, unification and a choice of scheduling
semantics remain open.
