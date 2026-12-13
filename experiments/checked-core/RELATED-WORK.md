# Related work for the checked core

The checked core has choice, failure, sequencing, `One` and `All`, and no
logic variables or unification. That fragment has been studied for forty
years under other names. This note lists the work that bears on the two
questions of the reviews: is a static discipline for this core sound, and
does it give the same verdict to expressions that run identically?

[docs/verify-survey.md](../../docs/verify-survey.md) already covers
Mercury, Curry and abstract interpretation of logic programs for the full
language. This note does not repeat it.

How each line was checked:

- **[read]**: the source was opened in this session.
- **[listed]**: a search in this session confirmed the authors, venue and
  year, and a summary that supports the sentence. The paper was not opened.
  The session's network reaches few hosts, so most sources are in this
  class.
- **†**: written from memory. Not checked.
- **[own]**: a reading or proposal of this note, not a claim of the source.

## 1. The core is the list monad with failure

Read an expression as a function from an input to an ordered list of
answers.

| Core       | Haskell, list monad | jq         |
| ---------- | ------------------- | ---------- |
| `Or a b`   | `a x ++ b x`        | `a, b`     |
| `Fail`     | `[]`                | `empty`    |
| `Then a b` | `a x >>= b`         | `a \| b`   |
| `One e`    | `take 1 (e x)`      | `first(e)` |
| `All e`    | `[e x]`             | `[e]`      |
| `Wrong`    | no counterpart      | `error`    |

- **Wadler, "How to replace failure by a list of successes", FPCA 1985**
  (LNCS 201, pp. 113–128) is the origin of this reading: a term that may
  fail or backtrack becomes a term that returns a list **[listed]**.
- **Hinze, "Deriving backtracking monad transformers", ICFP 2000**
  (pp. 186–197) derives the same interface with success and failure
  continuations **[listed]**.
- **Kiselyov, Shan, Friedman, Sabry, "Backtracking, interleaving, and
  terminating monad transformers", ICFP 2005** (pp. 192–203) adds pruning
  and conditionals, and derives all of them from one primitive, `msplit`,
  which returns the first answer and the rest **[listed]**. Pruning is
  `One`. The ordered effects of [Relational.v](Relational.v) keep the same
  information: a first answer and a tail.

### The laws

The laws measured since REVIEW-7 are the laws of this monad. The Haskell
community splits instances of `MonadPlus` in two. Lists satisfy the monoid
laws, left zero and **left distribution**. `Maybe` satisfies **left
catch** instead ([HaskellWiki, MonadPlus](https://wiki.haskell.org/MonadPlus))
**[listed]**. Left distribution is

```haskell
(a `mplus` b) >>= k  =  (a >>= k) `mplus` (b >>= k)
```

which is `then_distributes` of [REVIEW-7.md](REVIEW-7.md). The core is on
the list side.

Distribution on the other side fails for ordered answers. The answers are
the same and their order differs. Checked against [Core.v](Core.v) for this
note:

```coq
Require Import Core.
From Coq Require Import List.
Import ListNotations.

Definition source := Or (Lit (Num 1)) (Lit (Num 2)).
Example right_distribution_fails :
  run 1 (Then source (Or Input (Lit (Num 0)))) (Num 9) =
    Give (Num 1) (Give (Num 0) (Give (Num 2) (Give (Num 0) Done))) /\
  run 1 (Or (Then source Input) (Then source (Lit (Num 0)))) (Num 9) =
    Give (Num 1) (Give (Num 2) (Give (Num 0) (Give (Num 0) Done))).
Proof. split; reflexivity. Qed.

Example one_does_not_commute :
  run 1 (Then (One source) (Or Input Input)) (Num 9) =
    Give (Num 1) (Give (Num 1) Done) /\
  run 1 (One (Then source (Or Input Input))) (Num 9) = Give (Num 1) Done.
Proof. split; reflexivity. Qed.
```

So a checker for this core may be asked to respect left distribution and
must not assume right distribution, unless it has forgotten order.

- **Gibbons and Hinze, "Just do it: simple monadic equational reasoning",
  ICFP 2011** reasons about programs from such laws alone, without a model
  **[listed]**. Which laws it takes for nondeterminism was not confirmed.

### `One` and `All` are a different kind of operation

- **Plotkin and Power, "Notions of computation determine monads", FoSSaCS
  2002** models an effect by operations and equations **[listed]**. Choice
  and failure are operations of that kind †.
- **Plotkin and Pretnar, "Handlers of algebraic effects", ESOP 2009**
  (journal version LMCS 9(4), 2013) adds handlers, which give a meaning to
  the operations of a delimited computation **[listed]**.
- **Wu, Schrijvers, Hinze, "Effect handlers in scope", Haskell Symposium
  2014** and **Piróg, Schrijvers, Wu, Jaskelioff, "Syntax and semantics
  for operations with scopes", LICS 2018** (pp. 809–818) treat operations
  that delimit a computation, with `once` and `catch` as examples, as a
  separate class **[listed]**. Later work describes scoped effects as not
  algebraic (Bosman, van den Berg, Tang, Schrijvers, LMCS 2024)
  **[listed]**.

`One`, `All` and `AssertOne` are scoped operations in this sense **[own]**.
Sequencing does not commute with them: `Then (One a) b` is not
`One (Then a b)` (`one_does_not_commute` below). The reviews met this repeatedly. `productive` does not
model `One` cutting demand, the round-8 fragment excluded `One`, and
round 10 lost proofs under `One`. The literature says to expect a separate
treatment there, with its own laws.

## 2. Languages with choice and no logic

- **Icon.** Expressions are generators. An expression that produces no
  result fails, and failure resumes suspended generators (Griswold,
  Hanson, Korb, "Generators in Icon", TOPLAS 1981). The Icon glossary
  defines failure as the lack of a result and states "Failure is not an
  error" **[listed]**. This is the split between `Fail` and `Wrong` that
  the checked core chose in [Core.v](Core.v).
- **jq.** The manual says "jq is all about generators". `a, b` feeds the
  same input to both and concatenates the outputs in order. `a | b` runs
  `b` for each output of `a`. `empty` "returns no results". `first(expr)`
  takes the first output. `error` is a separate outcome, caught with
  `try`
  ([manual source](https://github.com/jqlang/jq/blob/master/docs/content/manual/dev/manual.yml))
  **[read]**. jq has no static checking †.
- **XQuery.** Every expression denotes a sequence, and the type of a
  sequence carries an occurrence indicator: `?`, `*` or `+`. The formal
  semantics computes "prime types and occurrence indicators" for each
  construct (W3C, _XQuery 1.0 and XPath 2.0 Formal Semantics_)
  **[listed]**. This is the interval domain of `accepts` with the bounds
  0, 1 and many **[own]**.

XQuery is also a warning. Its static typing was an optional feature and
"pessimistic": it reports every error that could occur. Saxon never
implemented it and checks optimistically instead, reporting an error only
when the inferred and required types cannot meet. Saxon's conformance page
for XQuery 3.1 says the W3C has discontinued the feature
([Saxon, XQuery 3.1 conformance](https://www.saxonica.com/html/documentation/conformance/xquery31.html))
**[listed]**. A sound count discipline over sequences shipped in a
standard, and implementers declined it.

## 3. Static disciplines

### How many answers

- **Mercury** declares and checks whether a predicate can fail and whether
  it has at most one answer (Henderson, Somogyi, Conway, "Determinism
  analysis in the Mercury compiler", ACSC 1996) **[listed]**. See the
  survey, section 1.1.
- **Braem, Le Charlier, Modart, Van Hentenryck, "Cardinality analysis of
  Prolog", ILPS 1994** (pp. 457–471) infers lower and upper bounds on the
  number of solutions by abstract interpretation, together with modes and
  types **[listed]**. This is the interval of `accepts`, thirty years
  earlier.
- **Le Charlier, Rossi, Van Hentenryck, "Sequence-based abstract
  interpretation of Prolog"** (arXiv cs/0010028) presents the cardinality
  analysis as an instance of a generic domain **[listed]**. It abstracts
  the _sequence_ of answers, which is what depth-first search and cut
  observe †. It is the closest published relative of the
  ordered domain in [Relational.v](Relational.v) **[own]**.
- **Debray and Lin, "Cost analysis of logic programs", TOPLAS 15(5),
  1993** (pp. 826–875) infers size relations between arguments and, from
  them, the number of solutions of each predicate **[listed]**. The size
  curves of [Sizes.v](Sizes.v) and the recurrences of `solve_rows` follow
  the same plan.

### Which answers, in which order

- **Hosoya, Vouillon, Pierce, "Regular expression types for XML", TOPLAS
  27(1), 2005** (ICFP 2000) types a sequence by a regular expression, with
  repetition and alternation, and defines subtyping semantically
  **[listed]**. **Benzaken, Castagna, Frisch, "CDuce: an XML-centric
  general-purpose language", ICFP 2003** builds a language on the same
  types **[listed]**.

A regular expression over the kinds of answers, such as `Num, Tup*`,
describes an ordered answer sequence. It keeps what rounds 7 and 8 found
that an interval loses: the count per kind and the order **[own]**.
Filtering by kind is a homomorphism on such expressions, so it distributes
over a choice by construction **[own]**. Inclusion of regular languages is
decidable †. This is a candidate for the single domain that REVIEW-10
asks for. It is not examined further here.

### Can it fail or go wrong

- **Hanus, "Verifying fail-free declarative programs", PPDP 2018**: the
  programmer annotates operations with non-fail conditions and an SMT
  solver checks them **[listed]**.
- **Hanus, "Inferring non-failure conditions for declarative programs",
  FLOPS 2024**: the conditions are inferred, and approximated by abstract
  types because exact inference is undecidable **[listed]**.

Both are for Curry. In Curry a failed match is the unwanted event. In the
checked core failure is ordinary and `Wrong` is the unwanted event. The
method carries over; the property differs **[own]**.

### Termination and productivity

- **Lee, Jones, Ben-Amram, "The size-change principle for program
  termination", POPL 2001** (pp. 81–92): termination follows if every
  infinite call sequence would force an infinite descent in a well-founded
  value. The condition is decidable on graphs extracted from the calls
  **[listed]**. `descends` is a special case with one argument **[own]**.
- **Hughes, Pareto, Sabry, "Proving the correctness of reactive systems
  using sized types", POPL 1996** (pp. 410–423): types record the sizes of
  recursive data **[listed]**.
- **Atkey and McBride, "Productive coprogramming with guarded recursion",
  ICFP 2013** (pp. 197–208) argues that the syntactic guardedness
  checks of Coq and Agda are not compositional, and replaces them by a
  type discipline **[listed]**.

The last point matches the reviews. `guarded` and `productive` are
syntactic checks, and REVIEW-7 found that only a bare atom counts as a
guard. The known remedy is to put the guard in the type, so that it
composes.

## 4. Coherence is completeness

The reviews ask that expressions with equal runs get equal verdicts.
Abstract interpretation has a name for the property that gives this. An
abstract domain is **complete** for an operation when computing in the
abstract loses nothing compared with computing in the concrete and
abstracting the result †.

- **Giacobazzi, Ranzato, Scozzari, "Making abstract interpretations
  complete", JACM 47(2), 2000** (pp. 361–416) shows that completeness is a
  property of the domain, and constructs the **complete shell**: the most
  abstract refinement of a domain that is complete for a given function
  **[listed]**.

Rounds 7 to 10 computed such refinements by hand **[own]**. The interval
was not complete for `FilterNum`, so the agent refined it to a count per
kind (`no_distributive_report` is the proof of incompleteness). Counts per
kind were not complete for `One`, so they became ordered answers. Separate
call results were not complete for two calls on one argument, so the table
became shared.

Two cautions come with the theory.

- **Bruni, Giacobazzi, Gori, Ranzato, "Abstract interpretation repair",
  PLDI 2022** notes that the complete shell can be as fine as the concrete
  domain, and proposes a more local refinement **[listed]**. Refining
  until every law holds may leave no abstraction. Each refinement needs a
  bound on its cost. Round 9 met this with the materialised rows.
- Completeness is a property of one abstract value computed by one
  operator per construct. A verdict assembled from several checkers has
  no such value. REVIEW-10 reached the same point from the examples.

## 5. Verse

- **Augustsson, Breitner, Claessen, Jhala, Peyton Jones, Shivers, Steele,
  Sweeney, "The Verse calculus", ICFP 2023** gives the rewriting semantics
  and no type system or verifier **[listed]**.
- Simon Peyton Jones's OPLSS 2026 lectures are titled "The Verse language:
  types, semantics, and verification" **[listed]**. The repository's
  [README](../../README.md) links the notes.
- One search found no paper that formalises a Verse verifier or proves it
  sound. This is weak evidence. A search can miss a paper.

## 6. What this suggests

These are proposals **[own]**. None is formalised.

1. **State the target in the standard terms.** The evaluator is the list
   monad with a fault. The laws are monoid, left zero and left
   distribution, plus the laws of the scoped operations. A domain whose
   operators satisfy the same laws gives verdict invariance for free.
2. **Use completeness as the test for a domain.** For each construct, ask
   whether the domain is complete for it. Where it is not, either refine
   with a stated cost or name the construct as an approximation point.
3. **Try regular expressions over answer kinds** as the value for the
   ordered domain, with intervals as a projection of them.
4. **Treat `One`, `All` and `AssertOne` as scoped operations** with their
   own laws, and prove those laws on the domain separately.
5. **Move the guard into the domain** in place of the syntactic checks.
6. **Keep XQuery in mind.** A sound discipline that rejects by default was
   not adopted. The three results of `verify` (proved, refuted, unknown)
   are a better interface than accept or reject.

## Not found, not checked

- No paper was found that combines ordered answers, scoped pruning,
  recursion with shared calls, a fault distinct from failure, and verdicts
  invariant under the laws, with machine-checked proofs. The search was
  short.
- Most sources are **[listed]** only. A summary in a search result can be
  wrong about a paper.
- The claims marked † and **[own]** rest on this note alone.
