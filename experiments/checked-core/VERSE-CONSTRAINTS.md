# Which facts belong in a type, and which belong in the assumptions?

A design question for the reviewer after [Review 15](REVIEW-15.md).

Suppose we know that a function gives exactly one number. Can we prove
that its result is greater than its argument? Knowing the entire sequence
of answer **shapes** still leaves that question open. The equation
`result = argument + 1` settles it immediately.

Conversely, knowing the equations for two answers needn't tell us which
one a search returns first. We need to account for both kinds of
information. **Could we give a compositional typing judgment that keeps
ordered search results and lets us reason under local assumptions about
values?**

This is a proposal for the Coq language experiment. The current evaluator
and typing rules are unchanged. The TypeScript Machine is a useful source
of comparisons. Agreement with it is not a goal.

## What the Verse authors do

The reference here is Essential Verse as presented in
[OPLSS 2026, lecture 4](https://simon.peytonjones.org/oplss-26/)
([verification slides](https://www.cs.uoregon.edu/research/summerschool/summer26/_lectures/SPJ_Verse_verification.pptx)).
The authors describe work in progress. This account concerns that design,
separate from the original Verse Calculus paper and shipped Verse.

Consider this schematic example. The comparison succeeds when true and
fails otherwise. The declaration promises exactly one answer.

```text
f(x:int)<succeeds> :=
    y := x + 1
    y > x
```

The verifier runs the ordinary rewrite rules on an arbitrary fixed unknown
argument `u`. It checks the body for arguments that pass the domain test.
When a primitive needs information about an unknown, verification can
split into paths with different assumptions. For addition it can introduce
a fresh symbol `r` and record `r = u + 1`. Here is the reasoning for the
comparison, assuming integer arithmetic.

| Path    | Assumptions                      | Consequence                                  |
| ------- | -------------------------------- | -------------------------------------------- |
| Success | `isInt(u)`, `r = u + 1`, `r > u` | One answer                                   |
| Failure | `isInt(u)`, `r = u + 1`, `r ≤ u` | Contradiction, so no input follows this path |

There are two distinct uses of equations. A program can use equations to
bind logic variables. During verification, an equation between unknowns
can also record a fact that must hold on a path. The solver checks whether
the assumptions can hold together. Finding some satisfying assignment
wouldn't prove a guarantee for every argument.

This separation matters when a type itself is an expression. A transparent
`nat` test can execute `x >= 0` and leave that fact available to the body.
The rewrite engine handles the expression. Only a small language of
assumptions needs a solver. Slides 9–23 explain this division of work.
The [repository's account of the authors' rewriter](../../docs/feature-map.md#verification-in-the-authors-implementation)
describes a more limited solver than the general SMT interface discussed
in the lecture.

**Opacity determines what a caller may rely on.** In slides 4–6 and 28–31,
a transparent increment exposes the equation relating input and output.
An opaque result declared only as `int` lets the caller use the integer
guarantee. The claim that the result is greater than the input no longer
follows from that interface. This is a useful precedent for making loss
of information predictable. A programmer can see where the guarantee ends.

Slide 34 explicitly leaves the soundness theorem open. The example above
illustrates the proposed reasoning. It makes no claim about a particular
release accepting that program.

## How our approaches compare

| Approach                                           | What it remembers                                                               | What its answer means                                                                     |
| -------------------------------------------------- | ------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------- |
| [funl's TypeScript verifier](../../docs/verify.md) | Symbolic Machine runs, assumptions, splits and declarations                     | Checks declared effects subject to [known coverage problems](../../docs/verify-forks.md). |
| [First-phase Coq checker](SPEC.md)                 | Stopped calls, stream bounds, shared symbolic paths and concrete trials         | Proves or refutes an open safety obligation, or returns unknown.                          |
| [Current declarative discipline](DISCIPLINE.md)    | How each expression processes a table of effects, one per incoming answer shape | Decides derivability exactly. Soundness follows by induction on derivations.              |
| Proposed experiment                                | Ordered traces indexed by input facts, with named values shared where required  | The judgment, its decision procedure and their relationship remain to be established.     |

We have already tried reasoning about equalities in Coq. The
[first-phase symbolic paths](CALL-PATHS.md) share answers to repeated
questions. The difficulty is deciding which questions are related and
which paths are impossible. The stream discipline deliberately gives up
some of those proofs. In the review's sample it recovers 361 of the 440
body/contract pairs proved by the first-phase checker. That measures this
sample only.

## Three tests that separate the problems

### 1. Order

`one { 1 | () }` returns a number. Reversing the alternatives returns a
tuple. [`order_erased` and `order_required`](Review15Further.v) show that
the current stream analysis forgets the order of **every** choice, in
every context, and why that precludes the desired numeric typing. A count
per shape would still give one number and one tuple in both orders.

[Regular expression types](RELATED-WORK.md#which-answers-in-which-order)
are a good candidate here. A sequence `N T` differs from `T N`. We also
need endings. `N Done`, `N Cut` and `N Wrong` give the same first answer.
`One` can stop there, while `All` must inspect the rest. In ordered choice
the right search is reached only when the left exhausts normally.
Ordinary concatenation of words with end markers would get this wrong.

### 2. Correlation between tests

Imagine two searches on the **same** number. The first gives 5 only at
zero. The second gives 5 only at a successor. Together they give exactly
one answer. Two copies of the first search give either zero or two.
[`correlation_clash`](Review15Further.v) proves that the current discipline
assigns both combinations the same claims.

An ordered language for each arm in isolation still allows either silence
or a number. We need the common input fact when composing the arms.
Splitting the input into zero and positive cases may suffice here. That
is a useful baseline to test before introducing a general solver.

### 3. Identity across calls

Assume `f` gives zero or one answer of either shape. Compare these bodies.

```text
A(x)                                  B(x)
  require a number from f(x)            require a number from f(x)
  return f(x) + 1                       return f(0) + 1
```

In the Coq model the same call gives the same ordered trace. If the first
test succeeds, A can safely increment that answer. B may instead increment
a tuple. At input 1, let `f(1)` give 1 and `f(0)` give the empty tuple.

[`independent_observations_insufficient`](Review8Checks.v) rules out a
whole class of solutions. Even the full set of possible traces at each
call **considered independently** loses the relationship needed to decide
both cases exactly. A candidate that combines constraints and traces must
preserve the shared call identity across the two uses. Merely storing two
independent summaries beside a solver would miss the point.

## A candidate judgment for review

```text
Γ ; Φ ⊢ e : R
```

- `Γ` supplies the current input, local bindings and call contracts.
- `Φ` gives assumptions about named values on the current path.
- `R` describes possible ordered answers and endings under those assumptions.

The intended soundness statement would quantify over every assignment
satisfying `Γ` and `Φ` and every legal call implementation. Its observed
trace must be represented by `R`. A safety claim would exclude `Wrong`,
enforce the upper bound on prefixes and require the minimum on exhaustion.

The hard part is the interface between expressions. If the next operation
needs to know that an answer equals `x + 1`, the producer must expose a name
for that answer and the relation it guarantees. A plain word of shapes
cannot do this. One candidate is a finite collection of guarded trace
descriptions. A guard is a condition under which a description applies.
The rules would have to specify which names escape a binding, which facts
belong to one alternative, and what an opaque call may hide.

Decidability of ordinary regular-language inclusion does **not** establish
decidability of inclusion for such descriptions. Even without guards,
exact inference for recursive bodies needs care. [Balanced.v](Balanced.v)
proves the completed and cutoff runs of this example.

```text
f(0)     = fail
f(n + 1) = 0 | f(n) | ()
```

At sufficient depth input `n` gives `n` numbers followed by `n` tuples.
Across inputs that is the standard non-regular language `Nⁿ Tⁿ`. For
example, every pair of distinct prefixes `Nⁱ` and `Nʲ` can be distinguished
by appending `Tⁱ`, so no finite automaton suffices. The run equations are
checked in Coq. This automata argument is on paper. A regular approximation
such as `N* T*` is possible if we document the equality it loses.

## What I would like the reviewer to challenge

1. **What should cross a boundary?** Can a small, finite interface expose
   enough information for the three tests above? In particular, can we
   state and prove that equal interfaces are interchangeable in all
   contexts without requiring clients to inspect the producer's body?
2. **How little logic is enough?** Compare finite input partitions with a
   small language of equalities and order constraints. Include the
   `LetIn FilterNum Inc` example from [finding 3](REVIEW-15.md). A successful
   filter must tell us something about the original input retained by
   `LetIn`. Which examples really need arithmetic?
3. **How should we handle unreachable code?** Can we give a uniform rule
   for exempting a continuation once its input is proved impossible?
   A guaranteed empty stream may still end in `Cut`. That does not license
   running the next alternative. Treat the choice of policy as open.
4. **What can we promise about decisions?** Require soundness, substitution,
   composition, the existing sixteen equations, and decidable inclusion
   for the proposed fragment. The logical rule should state an entailment.
   If a solver times out, it has supplied no proof. How do we keep resource
   limits separate from the definition of a well-typed program?

I would keep `Typed` as the reference for this comparison and test these
questions before changing a rule. Useful precedents to compare include
Liquid Types for restricted refinements, XDuce and CDuce for sequence
types, and the two works the Verse authors cite on slide 33, _Higher-order
symbolic execution for contract verification and refutation_ and _HALO_.
The [earlier survey](../../docs/verify-survey.md) gives background.

## Reproducible checks from the discussion

The [build instructions](README.md#reproduce) now include the
[Review 15 appendix](Review15Checks.v), [additional proofs](Review15Further.v)
and [recursive trace example](Balanced.v). Two further results qualify the
review's examples.

- `one_case_nonzero` shows that moving `One` through `Cases` can change
  typing under an optional numeric claim, with no recursive call.
  `tuple_cases_gap` supplies the tuple analogue of the case-correlation gap.
- `unfolding_preserves` upgrades the finite test to a theorem. Substituting
  a body typed at its own contract with no fixed arguments for `Self`
  preserves previously derivable claims. This is one-way preservation.
  `fixed_capture` shows why naïve copying with fixed arguments can capture
  a local and even change the answer.
