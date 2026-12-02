# The authors' denotational semantics, and what it means for verify

Status: notes on the Verse authors' work in progress. funl implements none of
it. The facts come from the deck _Towards a denotational semantics for
Verse_ (Augustsson, Claessen, Peyton Jones, Sweeney, OPLSS 2026), the notes of
lecture 4 and the deck _Verifying Verse_ (both at
[simon.peytonjones.org/oplss-26](https://simon.peytonjones.org/oplss-26/)), and
the VC paper ([paper](https://simon.peytonjones.org/verse-calculus/)).
Local copies may sit in `docs/verse/`, which is not tracked. Quotations are
the authors'. The worked examples and the section "What it means for funl"
are this document's own reading.

## The problem

A denotational semantics gives what a program means as a mathematical
object, here the set of values it may return, rather than how it runs step
by step. That is hard for an untyped calculus. Functions take functions, so
the set of values V would have to contain every function V → V, and by
Cantor no set does. The classic answer is domain theory, which the deck sets
aside: _"Unification is not continuous"_, and _"Non-termination and bottom
deeply built in; but we want to explore terminating subsets and proofs."_

The usual modern answer is types: give a meaning to well-typed terms only.
The deck calls that a _"Big problem for Verse"_, since the meaning function's
_"argument is really a typing derivation"_, and Verse has no conventional
type system.

## The trick: a binder limits its domain

The deck first gives the simply typed lambda calculus a meaning in ZF set
theory alone, one that does not depend on well-typedness:

```
PI(A, R)          = { f | f ⊆ R, f is a function, dom(f) = A }
T⟦Int⟧ρ           = ℤ
T⟦t1 → t2⟧ρ       = PI(T⟦t1⟧, T⟦t1⟧ × T⟦t2⟧)
E⟦λ(x:t). e⟧ρ     = PI(A, {(a,b) | a ∈ A, b ∈ E⟦e⟧(ρ[x:=a])})    where A = T⟦t⟧
```

Every term denotes a set of values, and _"Empty-set means 'ill typed term';
e.g. (3 4)"_. What keeps everything a set: _"the type on a lambda binder
limits the values that the binder can take on. That is what keeps us in set.
But no type system! Lambda binders have a type, but THAT IS ALL."_ A function
is a set of pairs over a domain already built, so the power set is enough.

## Timbda-0: terms and types are one thing

```
e ::= k | int | x | e1 e2 | λ(x := e1). e2 | :e | fail | e1 | e2

E⟦int⟧ρ             = { {(a,a) | a ∈ ℤ} }
E⟦:e⟧ρ              = { b | f ∈ E⟦e⟧ρ, (a,b) ∈ f }
E⟦e1 e2⟧ρ           = { b | f ∈ E⟦e1⟧ρ, a ∈ E⟦e2⟧ρ, (a,b) ∈ f }
E⟦λ(x := e1). e2⟧ρ  = PI(A, {(a,b) | a ∈ A, b ∈ E⟦e2⟧(ρ[x:=a])})   where A = E⟦e1⟧ρ
E⟦fail⟧ρ            = {}
E⟦e1 | e2⟧ρ         = E⟦e1⟧ρ ∪ E⟦e2⟧ρ
```

A binder's domain is now any expression `e1`, not a type. Worked from the
rules:

- `int` denotes one function, the identity on the integers: VC's types as
  partial identity functions, made exact.
- `:int` denotes the outputs of that function, ℤ; so `x := :int` ranges over
  the integers.
- `λ(x := 3|4). x+1` has the domain `{3, 4}` and denotes one function,
  `{(3,4), (4,5)}`.
- `λ(x := :int). (x | x+1)` denotes every function that maps each integer
  `a` to `a` or `a+1`. A lambda whose body chooses denotes a set of
  functions, which is a type.
- `λ(x := :int). :int` denotes every function from ℤ to ℤ: the type
  `int → int`.

Slide 15: _"Unlike (say) the lambda cube, there is still only one lambda!
Builds (dependent) function types. Builds ordinary functions."_ The body may
mention `x`, so a lambda can denote Π x ∈ A. S(x). Timbda-0 has no
comparison; in Verse syntax, beyond the calculus, `fun(x := :int){ y:int; y >
x; y }` would denote the functions f with f(a) > a for every a: the
refinement type `x:Int → {r | r > x}`, written as an ordinary term.

Further, from the deck:

- _"Non-termination yields empty set"_, and the semantics _"does not find the
  least fixpoint, rather all fixpoints"_.
- `any` is the weak point: a set of all values would bring the cardinality
  problem back. Slide 22 suggests _"a kind of stratified-universe semantics"_.
- For full Verse (slides 24 to 49, lecture 4), an expression denotes ordered
  constraints on environments, `ENV = Set(Env)` with `Seq` for ordered
  choice, so one meaning serves expressions, patterns (an input value u, an
  output v, bindings) and types.

## Where the work stands

- Slide 23: _"(embarrassingly) Timbda-0 does not"_ have an operational
  semantics; _"Timbda-1, Timbda-2…"_ are planned.
- Slide 51 lists _"Verification!!"_ as future work: the denotational
  semantics and the verifier are not yet connected.
- The _Verifying Verse_ deck, slide 34: _"Big shortcoming: we are nowhere near
  a proof of soundness, or even a crisp statement of the theorem."_
- Lecture 4's conclusion: _"This version of Verse, referred to as MaxVerse, is
  not yet used by engineers in production. Instead, they currently use
  ShipVerse, a language that is much closer to conventional object-oriented
  programming languages."_

## What it means for funl

**A statement to be sound against.** With such a semantics,
`f(x:nat)<succeeds> := body` would claim that for every `a ∈ E⟦:nat⟧`,
`E⟦body⟧[x:=a]` is a singleton. The rewriter and a verifier could each be
proved sound against it, as VC's Appendix E.2 sets the bar: _"If the
implementation returns a value at all, it must be the value given by the
semantics. Ideally, the verifier will guarantee that the implementation does
not get stuck, or go WRONG."_ funl's own statement ([verify.md](verify.md#what-proved-claims))
has the same shape, but is stated against the Machine, which has no
semantics of its own to be checked against
([verify-survey.md](verify-survey.md#0-the-problem-restated)).

**A type is any set the language can denote.** A refinement type is limited
to predicates of a decidable logic. Here, checking `f(x:womble):int` is the
inclusion "the range of `womble` lies in E⟦:int⟧", undecidable in general.
That is the semantic reason the authors verify by running
(_Verifying Verse_, slides 8 to 11: _"So verifier must actually RUN
'womble'"_) rather than by a type system, and why a verifier, theirs and
funl's alike, decides only a core and gives up past it.

**Failure and type errors coincide there, not in funl.** In Timbda,
_"'Ill typed' terms simply denote the empty set"_, so a type error means the
same as failure. funl keeps failure, stuck and execution limits apart, and
the Machine is stuck on `(3 4)`, not failed. VC raises the same question in
Appendix E.3, "Getting WRONG right": _"What is the value of (3 = ⟨⟩)? The
intersection semantics would say empty … but we might want to say WRONG."_ A
soundness theorem for funl against a denotational semantics would need one
that keeps stuck apart from empty.
