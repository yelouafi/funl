# Verify: a survey of static approaches, and three designs

> **Adopted (2026-11-24): Design B, clean worlds.** Its first step is verify's
> verdict on `main`: only clean worlds count towards "proved", a function is
> proved only through proved callees, and "stuck" needs a run that shows it
> (docs/verify.md, "Clean worlds"; docs/departures.md, "Clean worlds").
> Departures B1 to B3 are approved; B4, verification in a Machine of its own
> after the run, is planned, not built. The rest of this document is the
> survey as written, before that.

Status: a survey and design proposals. Nothing here was implemented when it
was written, and no departure named here was adopted then. Sections 1 and 2 report what others do;
sections 3 and 4 are proposals of this document. A line marked **[fact]** was
checked against a source or by running the Machine on `main` (2026-11-24); a
line marked **[proposal]** or **[conjecture]** is this document's own. A
citation marked † was written from memory and not opened in this survey.

## 0. The problem, restated

Verify (docs/verify.md) follows the authors' verifier: it runs a function on a
skolem inside the concrete Machine and splits worlds. It has no semantics of
its own to be sound against (the authors' denotational semantics, still in
progress, is one candidate: [denotational-semantics.md](denotational-semantics.md)),
so each scheduler subtlety is a soundness obligation. The four failure classes, as used below:

1. **Equation order**: fail or stuck depends on the order of equations on
   rigid variables.
2. **Pending approximations**: steps taken while an approximation (a call by
   declaration, an ascription, a per-item `for`) is unresolved.
3. **Captures bound later**: a closure's captured cell is unbound at
   verification time.
4. **Verify inside the scheduler** is not transparent to the program's run.

Checked on `main` for this survey **[fact]**:

| Program                                                                                                                               | Machine | Verify on `main` |
| ------------------------------------------------------------------------------------------------------------------------------------- | ------- | ---------------- |
| `outer: any; all{ if (w: any; w = outer; w = 1; w = 2) then {8} else {7} }`                                                           | stuck   | (no function)    |
| the same with `w = 1` first, or `w = outer` last                                                                                      | `(7,)`  | (no function)    |
| `f(x: int)<succeeds> := { outer: any; if ({ w: any; for (t = 1) { w = outer }; w = 1; w = 2 }) then { 8 } else { 7 } }; t := 1; f[0]` | stuck   | `f` **proved**   |
| `g(n: any)<fails>: int := if (1) then { fail } else { var z := 0; z }; f(x: int)<fails> := { h: any; h[0]; g[x] }; f[0]`              | stuck   | `f` **proved**   |

So `main` has false proofs of classes 3 and 2 too, not only the parked branch.
In both, some work of the verification **waits** (a `suspend` event) before
the world ends. That observation drives section 3.

A rough measurement over the guide's programs (`src/learn/snippets.ts`, 103
programs, 108 verified functions) **[fact, rough]**: 73 functions are proved
on `main`; in 70 of them no step of the verification ever waits. The three
that wait are parameter-pattern examples (`f(x > 7; x: int)`,
`f(for (1 | 2 | 3) { :int })`, `f(g := ((1) => 3))`). The measurement
attributes a wait to a function by source range, so a wait inside an inlined
callee is counted for the callee, not the caller. About 14 of the 108 bodies
declare a local unknown; 3 use the heap.

## 1. The approaches

### 1.1 Mercury: modes, then determinism

Sources: _The Mercury Language Reference Manual_ (chapters Modes, Determinism,
Higher-order, Solver types),
[PDF](https://mercurylang.org/information/doc-latest/mercury_reference_manual.pdf)
**[fact: read]**; Henderson, Somogyi, Conway, "Determinism analysis in the
Mercury compiler", ACSC 1996
([abstract](https://people.eng.unimelb.edu.au/ammoffat/conferences96/abstracts/acsc.6b.1.html));
Somogyi, Henderson, Conway, "The execution algorithm of Mercury", JLP 1996 †;
Overton, Somogyi, Stuckey, "Constraint-based mode analysis of Mercury", PPDP
2002 †.

- **Categories** are two bits: can it fail, and at most 0, 1 or many
  solutions. `det`, `semidet`, `multi`, `nondet`, `failure`, `erroneous`.
  They are declared **per mode** of a predicate. Map: `<succeeds>` = det,
  `<decides>` = semidet, `<fails>` = failure, `<iterates>` = nondet. funl has
  no `multi`.
- **Modes come first.** Each variable has an instantiation state (free,
  bound, ground, `any`). Mode analysis abstractly interprets each procedure,
  **reorders conjunctions** so that every call finds its inputs instantiated,
  and reports a mode error where no order exists. The manual describes no
  delay mechanism for ordinary goals, so "stuck" is a compile-time error
  (that Mercury has no coroutining is from memory). Partially
  instantiated structures are documented as unsupported in the current
  implementation (no alias tracking).
- **Determinism** is then inferred compositionally over the reordered,
  sequential goal, and compared with the declaration. The manual notes that
  exact inference is undecidable, so the rules are conservative; the escape is
  a run-time check ending in `erroneous`.
- **Guarantee**: for a well-moded, determinism-correct procedure, every call
  in that mode has a solution count in the declared category, relative to
  Mercury's operational semantics (depth-first, left to right, after mode
  reordering). Termination is not claimed. The reference manual states the
  rules, not a soundness proof (unchecked whether the papers prove one).
- **Searches**: `solutions/2` collects all answers; `cc_multi`/`cc_nondet`
  commit to the first (as `one`), and the compiler forbids a later goal from
  failing back into a committed choice. If-then-else conditions are negated
  contexts: they may not export bindings.
- **Closures**: a higher-order value's mode and determinism are part of its
  inst (`pred(in, out) is semidet`). Unifying or comparing two higher-order
  terms is an error (statically where direct, at run time otherwise).
- **Solver types** are the closest analogue of funl's rigid variables. The
  manual states that negation as failure is sound only if no non-local
  variable is further bound inside a negated context (a negation, an `if`
  condition). A closure is either _ground_ (every non-local it uses is
  ground, callable anywhere) or of inst `any`, and then any use in a negated
  context needs an explicit programmer promise.

Why it is sound where verify is not: Mercury removes the scheduler from the
problem before it counts anything. After mode analysis the program is
sequential, so determinism analysis is a plain compositional analysis.

### 1.2 Curry and functional logic analyses

Sources: Hanus and Skrlac, "A modular and generic analysis server system for
functional logic programs", PEPM 2014
([page](https://www-ps.informatik.uni-kiel.de/~mh/papers/PEPM14.html);
earlier version [arXiv:1307.4648](https://arxiv.org/abs/1307.4648)); Hanus,
"Analysis of residuating logic programs", JLP 24(3) 1995
([page](https://michaelhanus.de/papers/JLP95.html)); Hanus, "Inferring
non-failure conditions for declarative programs", FLOPS 2024
([arXiv:2402.12960](https://arxiv.org/abs/2402.12960)); Antoy and Hanus,
"Eliminating irrelevant non-determinism in functional logic programs", PADL
2017 ([page](https://michaelhanus.de/papers/PADL17.html)); Hanus, "Functional
logic programming: from theory to Curry", 2013 † (the VC paper's own
reference for residuation and narrowing).

- **Narrowing versus residuation.** Narrowing instantiates an unknown
  argument by trying the function's rules (a choice). Residuation suspends
  the call until the argument is bound. Verse uses residuation for primitives
  and equations, and narrowing only for indexing a tuple by an unknown (VC
  paper, sections 2.2 to 2.4) **[fact]**.
- **CASS** is a framework: a fixpoint engine over FlatCurry, modular and
  incremental, with more than 30 registered analyses (groundness,
  non-determinism, demanded arguments, a `Deterministic` analysis module
  among them) **[fact: README and paper abstracts]**. Other analysis names
  (totality, solution completeness, residuation) are from memory †. Each
  analysis is a classical abstract interpretation over a small finite domain,
  one bit or a few per function.
- **Residuation analysis** (Hanus 1995): an abstract interpretation that
  over-approximates the set of residuations and the instantiation of
  variables. If the abstract residuation set of a goal is empty, the concrete
  execution does not end with unevaluable residuations **[fact: abstract]**.
  This is a non-floundering proof for a suspending functional logic language.
- **Non-failure** (Hanus 2024): infers for each operation an abstract _call
  type_, a condition on arguments sufficient for the call not to fail, and
  checks every call site against it; an empty call type flags an operation
  that always fails **[fact: abstract]**. It covers `<succeeds>` as
  "non-fail", not counts above one.
- **Determinism** (Antoy and Hanus 2017): determinism annotations on
  operations, with testing and verification techniques to show the
  non-determinism is irrelevant **[fact: abstract]**. Details of the checker
  unchecked.
- **Relative to which semantics**: Curry's needed narrowing with residuation,
  call-time choice. Curry has no ordered `one`/`all` in the core (set
  functions encapsulate search), no rigid variables in Verse's sense, no
  heap, and no function equality.

### 1.3 Abstract interpretation of logic programs

Sources: Cousot and Cousot, "Abstract interpretation and application to logic
programs", JLP 1992 †; Bruynooghe, "A practical framework for the abstract
interpretation of logic programs", JLP 1991 †; Marriott and Søndergaard,
"Precise and efficient groundness analysis for logic programs", LOPLAS 1993 †
(the Pos domain); Marriott, García de la Banda, Hermenegildo, "Analyzing
logic programs with dynamic scheduling", POPL 1994
([PDF](https://cliplab.org/papers/delay-popl.pdf)); Codish, Falaschi,
Marriott, "Suspension analyses for concurrent logic programs", TOPLAS 1994 †;
Debray, Gudeman, Bigot, "Detection and optimization of suspension-free logic
programs", JLP 29, 1996
([page](https://www2.cs.arizona.edu/~debray/Publications/susp_analysis.html));
Genaim and King, "Inferring non-suspension conditions for logic programs with
dynamic scheduling", TOCL 9(3) 2008
([PDF](https://www.cs.kent.ac.uk/pubs/2008/2456/content.pdf)) **[fact: read
the introduction]**; Braem, Le Charlier, Modart, Van Hentenryck, "Cardinality
analysis of Prolog", ILPS 1994
([report](https://cs.brown.edu/research/pubs/techreports/reports/CS-94-17.html));
López-García, Bueno, Hermenegildo, "Automatic inference of determinacy and
mutual exclusion for logic programs using mode and type analyses", NGC 2010
([doi](https://doi.org/10.1007/s00354-008-0085-1)); Debray, López-García,
Hermenegildo, "Non-failure analysis for logic programs"
([page](https://www2.cs.arizona.edu/~debray/Publications/nonfailure.html)).

- **The framework**: a collecting semantics (sets of substitutions or of
  machine states at each program point), an abstract domain with a
  concretisation γ, and abstract operations proved to over-approximate the
  concrete ones. Soundness is a theorem about every reachable concrete state
  being in γ of the abstract one. The reference semantics is fixed first.
- **Groundness, sharing, modes**: Pos (boolean functions such as `x ↔ y ∧ z`)
  tracks which variables become ground together; sharing domains track
  aliases. These are what a mode checker needs when modes are not declared.
- **Cardinality and determinacy**: Braem et al. keep lower and upper bounds
  on the number of solutions, together with modes and types, over a semantics
  of _sequences_ of answers (so order and cut are modelled). CiaoPP infers
  determinacy from mutual exclusion of clauses, and non-failure from covering
  tests, both from inferred modes and types.
- **Suspension (floundering) analyses** are the analogue of "stuck". Three
  styles, as Genaim and King lay them out:
  - abstract and-or trees re-executed under interleavings (Codognet et al.);
  - an abstract _transition system_ whose states pair a set of suspended
    sub-goals with variable dependencies (Codish, Falaschi, Marriott): simple
    to state, large;
  - **one scheduling only**: Debray, Gudeman, Bigot check that the leftmost
    goal can always run, so nothing ever suspends; Genaim and King infer
    groundness conditions under which a goal runs without suspension under
    _local selection_, and rely on the fact that a program suspension-free
    under local selection is suspension-free under a more general rule.
- **Guarantee**: "yes, no reachable state has a goal suspended for good", or
  "don't know". All assume a monotone store: a binding never disables a goal,
  and failure does not depend on order. **That assumption fails in funl**
  (class 1): an alias to a rigid variable turns later bindings into waits.
  The third style survives, because a run in which nothing ever waits has
  only one order.

### 1.4 Effect systems and what Verse claims

Sources: Augustsson et al., "The Verse Calculus", ICFP 2023
([doi](https://doi.org/10.1145/3607845)), local copy **[fact: read]**;
Augustsson, Claessen, Peyton Jones, Sweeney, Vitek, "Verifying Verse", OPLSS
2026 slides (local copy `docs/verse/SPJ_Verse_verification.pdf`) **[fact:
read]**; `reduction/Red.hs` at `d0eabab` **[fact: read in part]**; the Verse
book, chapter "Effects"
([page](https://verselang.github.io/book/13_effects)) and Epic's "Specifiers
and attributes in Verse"
([page](https://dev.epicgames.com/documentation/en-us/uefn/specifiers-and-attributes-in-verse))
**[fact: summary read]**.

- **VC (2023)** is untyped. Its conclusion says full Verse has statically
  checked types and a statically checked effect system, as future work to
  present. Appendix E states the goal: ideally the verifier guarantees that
  the implementation does not get stuck. VC's rewrite rules are proved
  confluent (section 4); the order dependence of class 1 is a fact about
  Essential Verse's rewriter and the Machine, not a claim of the VC paper.
  Whether VC's rules reduce the class 1 example to failure was not derived
  here.
- **Essential Verse (2026) defines no static judgement.** Verification is
  rewriting: the matching rule for `function` emits a `verify(u){…}` term
  beside the lambda; a few extra rules fork a verify on a question about a
  skolem, record assumptions for a solver, discharge a verify whose
  assumptions are contradictory or whose body fails, and replace an
  ascription by a fresh skolem (opacity). A program is accepted when every
  `verify` rewrites away; a verify whose body gets stuck rejects it. "Static"
  means running these rewrites ahead of time. The slides say of soundness:
  "we are nowhere near a proof of soundness". They name as closest related
  work Nguyễn, Tobin-Hochstadt, Van Horn (below) and HALO (Vytiniotis, Peyton
  Jones, Claessen, Rosén, POPL 2013 †).
- **Shipped Verse** has compiler-enforced effect specifiers. Cardinality:
  `<decides>` (may fail; must be called in a failure context). Heap:
  `<computes>`, `<reads>`, `<writes>`, `<allocates>`, with `<transacts>` (the
  default) implying the last three. Also `<suspends>` (async, unrelated to
  logic-variable suspension) and `<converges>`. The check is a conventional
  type-and-effect propagation: a caller must carry its callee's effects.
  It says nothing about "stuck": shipped Verse does not have Essential
  Verse's free logic variables (this last sentence is an inference, not a
  documented statement).
- **Type-and-effect systems in general** (Lucassen and Gifford 1988 †;
  Talpin and Jouvelot 1992 †) are sound by subject reduction against a
  small-step semantics. They join at branches, so they cannot count across a
  case split (`one{ (x > 5; 1) | (x <= 5; 2) }`), and a count effect needs a
  mode discipline underneath, exactly as Mercury's determinism does.

### 1.5 Symbolic and concolic execution

Sources: King, "Symbolic execution and program testing", CACM 1976 †;
Godefroid, Klarlund, Sen, "DART", PLDI 2005 †; Baldoni et al., "A survey of
symbolic execution techniques", CSUR 2018 †; Godefroid, Nori, Rajamani,
Tetali, "Compositional may-must program analysis", POPL 2010 †; Nguyễn,
Tobin-Hochstadt, Van Horn, "Higher order symbolic execution for contract
verification and refutation", JFP 27, 2017
([arXiv:1507.04817](https://arxiv.org/abs/1507.04817)) **[fact: abstract]**;
Rival and Mauborgne, "The trace partitioning abstract domain", TOPLAS 2007 †;
Van Horn and Might, "Abstracting abstract machines", ICFP 2010 †; Khurshid,
Păsăreanu, Visser, "Generalized symbolic execution", TACAS 2003 †; Sen and
Agha, "CUTE and jCUTE", CAV 2006 †; Mesnard, Payet, Vidal, "Concolic testing
in logic programming", TPLP 2015 †; Cousot, Cousot, Logozzo, "A parametric
segmentation functor for fully automatic and scalable array content
analysis", POPL 2011 †; Gopan, Reps, Sagiv, "A framework for numeric analysis
of array operations", POPL 2005 †.

- **Soundness of one path** (King's commutativity): instantiating the
  symbols of a path by any model of its path condition and running concretely
  follows the same path and gives the instantiated result. This holds for a
  **deterministic sequential** semantics. It is what funl's _replay_ oracle
  tests.
- **Two directions.** A set of explored paths under-approximates behaviour:
  each feasible path is a real run (bug-finding; DART, KLEE). To _prove_, the
  path conditions must cover every input and every summarised step (loop
  invariant, callee contract, lazily initialised heap) must over-approximate.
  May-must analysis keeps the two kinds of summary apart and never uses one
  as the other.
- **Programs that block.** Concolic tools for concurrent programs (jCUTE)
  treat the schedule as a second input and explore it; they find deadlocks
  and prove nothing. No symbolic-execution soundness result surveyed covers
  a program whose result depends on the schedule without enumerating
  schedules.
- **Higher-order symbolic execution** (Nguyễn et al.) is what the Verse
  authors cite: contracts are the source of symbolic values, unknown
  functions are symbolic, refutations are concrete counterexamples (functions
  included), and the counterexample search is sound and relatively complete.
  Its language is call-by-value and deterministic: no suspension.
- **Abstracting abstract machines** derives an abstract interpreter from a
  concrete machine by a fixed recipe (store-allocate continuations, bound the
  address space), sound by construction. It is the principled version of
  "reuse the Machine": the machine is abstracted as a whole, not patched.
- **Trace partitioning**: splitting on a condition and delaying the join is
  an abstract domain in its own right, with its own soundness proof. Verify's
  worlds are a trace partition with no join.
- **Unknown-length sequences**: array segmentation and array partitioning
  abstract the contents of an array of unknown length by a few symbolic
  segments or by one summary cell per partition; lazy initialisation
  materialises an element when it is first read. The parked branch's "known
  items", "every-item question" and "value cells" are these techniques.

### 1.6 Others

- **Incorrectness logic** (O'Hearn, POPL 2020,
  [doi](https://doi.org/10.1145/3371078) †) and **outcome logic**
  (Zilberstein, Dreyer, Silva, OOPSLA 2023 †): a triple that
  under-approximates has only true positives; one that over-approximates has
  no false negatives. A "may fail (no example found)" finding read from a
  world no argument takes is an over-approximate claim presented as a
  finding. The discipline: proofs from over-approximation only, findings from
  under-approximation only.
- **Refinement and liquid types** (Rondon, Kawaguchi, Jhala, PLDI 2008 †;
  Vazou et al., ICFP 2014 †) check `{v: int | v ≥ 0}`-style ranges by SMT, at
  joins, with inferred invariants. The logic-language counterpart is
  **constrained Horn clauses** (Bjørner, Gurfinkel, McMillan, Rybalchenko,
  2015 †), **directional types** (Aiken and Lakshman, SAS 1994 †) and
  CiaoPP's assertion language with `det`, `semidet`, `not_fails`, `covered`
  properties (Hermenegildo, Puebla, Bueno, López-García, SCP 2005 †). All
  assume call-by-value or well-moded programs; none models suspension.
- **Determinate concurrent constraint programming** (Saraswat, Rinard,
  Panangaden, POPL 1991 †): with a monotone store and ask/tell agents, the
  result is independent of the schedule. funl's rigid variables break the
  premise: a tell on a local variable becomes an ask once the variable is
  aliased to a rigid one.

## 2. Traits against approaches

"yes": handled with a stated guarantee. "no": outside the approach.

| funl trait                              | Mercury                                                    | Curry analyses                                 | LP abstract interpretation                           | Verse (rewriter verify)                                | Symbolic execution                                 | Incorrectness-style                  |
| --------------------------------------- | ---------------------------------------------------------- | ---------------------------------------------- | ---------------------------------------------------- | ------------------------------------------------------ | -------------------------------------------------- | ------------------------------------ |
| ordered choice                          | yes: depth-first order is the semantics; `cc_*` commits    | no: answers are a set                          | yes in sequence-based domains (cardinality analysis) | yes, by running                                        | yes, by running                                    | yes for the path shown               |
| failure / stuck / divergence            | failure counted; stuck is a mode error; divergence not     | failure (non-fail); residuation analysis apart | failure and suspension by separate analyses          | fail and stuck told apart by running; divergence hangs | failure yes; blocking only by exploring schedules  | each is an outcome; one witness each |
| out-of-order binding, flexible vs rigid | removed: conjunctions reordered statically                 | residuation analysis; no rigid variables       | suspension analyses, monotone store only             | by running; order-dependent (class 1)                  | no                                                 | no                                   |
| `one`, `all`, `if`, `for` as searches   | `cc_*`, `solutions`, negated contexts bind nothing outside | set functions; not in the analyses read        | cut and negation in sequence-based domains           | yes, by running                                        | yes if deterministic                               | yes                                  |
| `for`/`all` over unknown-length tuples  | recursion over lists with declared modes                   | fixpoint over recursive data                   | fixpoint over list types                             | no: skolem tuple is opaque                             | lazy initialisation, array segmentation, summaries | under-approximate unrolling          |
| closures capturing unbound cells        | closures ground, or inst `any` plus a promise              | no                                             | rarely (first-order domains)                         | by running at the place the function is matched        | closures yes, unbound cells no                     | no                                   |
| closure equality                        | an error                                                   | not applicable                                 | no                                                   | stuck unless the same value                            | no                                                 | no                                   |
| heap (`var`, references)                | unique modes thread state                                  | no                                             | no (pure LP)                                         | not in the rewriter                                    | yes: symbolic heap, lazy initialisation            | yes: separation-logic variants       |
| recursion                               | declared modes and determinism are the summary             | fixpoint                                       | fixpoint with widening                               | declared range (ascription) as summary; else unfolds   | summaries or bounded unrolling                     | bounded unrolling                    |
| a concrete example for each verdict     | no: an error names the goal that can fail                  | counterexamples only from testing tools        | no                                                   | no: a stuck verify                                     | yes: a model of the path condition, replayed       | yes, the point of the approach       |

Two readings of the table:

- No surveyed approach proves anything about a language where failure depends
  on the order of suspended equations. Every one that handles suspension
  either assumes a monotone store or removes suspension first.
- Witnesses come only from the symbolic and under-approximate columns. Proofs
  come only from the columns with a fixed sequential or monotone semantics.

## 3. Three designs for funl **[proposals]**

All three keep the claim of docs/verify.md ("What proved claims") as partial
correctness on ground arguments, and all three need the user's approval for
the departures listed. They differ in the semantics verify is sound against.

A definition used by A and B. A run of a call is **wait-free** when no task
of the call ever takes the Machine's `blocked` transition (a `suspend`
event). In a wait-free branch the scheduler has no choice to make: it takes
tasks leftmost first, a choice finds nothing pending before it, and no
variable is rigid-and-unbound when an equation reaches it.

**Lemma W [conjecture, to prove first].** For a call whose argument and whose
closure's captures are ground, if its run in an isolated Machine is
wait-free, then the run equals evaluation under a sequential semantics Seq
(statements in order; a choice is the concatenation of its alternatives'
results; a search evaluates its body to a list). Known wrinkle: the check
ahead of a fork (departures.md) can fail a branch before its alternatives
run; the lemma must be stated for outcomes of runs that end, not step for
step.

> **Added later.** Speaking of runs that end is not enough. In the first
> example of [verify-forks.md](verify-forks.md) the Machine's run ends with no
> answer and never waits, while Seq as defined here recurses forever. Seq
> would have to include the check ahead of a fork, and a clean world could
> still miss a run.

### Design A: a moded determinism judgement (Mercury style, static)

- **Judgement.** `Γ ⊢ e : Γ′, [lo, hi], w` over the Core. `Γ` gives each
  variable an inst from {ground, free, unknown}; `[lo, hi]` bounds the number
  of results with lo ∈ {0, 1}, hi ∈ {0, 1, many}; `w` is "may wait". Rules:
  a primitive needs ground operands or sets `w`; `x = e` with `x` free makes
  it ground; a search (`if`, `one`, `all`, `for`, `check`) requires every
  outer variable its body mentions to be ground on entry, or sets `w`; a
  lambda requires its captures ground, or is not judged; a call uses the
  callee's declared effect and range as its summary. Facts about integers
  (the existing zone) refine counts at tests. This is `src/infer.ts` plus
  insts and `w`; `infer.ts` already has shapes, counts, joins, a recursion
  fixpoint and a soundness fuzz, and its statement excludes stuck runs today.
- **Soundness statement.** If `f` is judged with `w` unset and `[lo, hi]`
  within its effect, then for every ground argument, the isolated Machine run
  of `f[a]` (captures ground) is wait-free, and if it ends its count is in
  `[lo, hi]`. Proof shape: the judgement over-approximates Seq (a standard
  abstract interpretation proof), and Lemma W carries Seq to the Machine.
- **Failure classes.** 1: excluded, a search with a non-ground outer
  variable sets `w`. 2: approximations are joins in a lattice, with no
  scheduler under them. 3: captures must be ground, as Mercury's ground
  closures. 4: static, so the program's run is untouched.
- **Precision.** That of the analysis column in docs/verify.md: no case
  split, so `one{ (x > 5; 1) | (x <= 5; 2) }` and the rows call-result,
  call-range, range-down, range-sum and mult are not proved; rangeless
  recursion (Rec1, Rec3, down) is, by fixpoint. Functions that bind out of
  order are inconclusive.
- **Witnesses.** None of its own. A finding needs a separate concrete search
  (the grid), so many findings would read "no example found".
- **Effort.** Medium: three to five weeks on top of `infer.ts`, most of it
  the inst rules for patterns and the proof-shaped fuzz.
- **Departures from Essential Verse.** A static judgement where Verse has
  none (and against the approved principle "verdicts come from running
  only"); verdicts weaker than the rewriter's on case splits; inconclusive on
  any function that waits, which the rewriter accepts when the wait resolves;
  closures with unbound captures not verified.

### Design B: symbolic execution of the wait-free fragment (recommended)

- **Domain.** Worlds as today: a path condition over skolems and the
  Machine's state under it, no join (a trace partition). The change is what
  counts as evidence. A world is **clean** when, from start to end, (i) no
  task inside it took a `blocked` transition, at any nesting depth, (ii) the
  verified closure's captures were ground when it started, transitively
  through captured closures, (iii) every result it counted is ground, and
  (iv) every call taken by declaration had a ground argument and a callee
  with ground captures. Only clean worlds support "proved". A world that is
  not clean supports nothing by itself: it is a candidate finding, to be
  confirmed by a concrete run, or it is inconclusive (`waits`,
  `open-capture`).
- **Soundness statement.** Let `f` be a closure with ground captures whose
  verification ends with every world clean, each either failed in the
  parameter's matches or passed its check, the path conditions covering every
  ground argument (splits are `φ ∧ q` and `φ ∧ ¬q`; a world is dropped only
  when unsat), and every callee in `relies` proved by this same statement.
  Then for every ground `a`, the Machine run of `f[a]`, isolated, is
  wait-free and, if it ends, gives a count the effect allows. Provisos kept
  from today: function-typed arguments keep their type (proviso 1), no
  divergence or nesting limit (proviso 4). Proof shape: King's commutativity
  for Seq (a clean world instantiated by a model of its path condition is the
  Seq evaluation on that argument), the existing induction on run length for
  calls by declaration, and Lemma W. Calls from a context that is itself not
  wait-free are outside the statement and need a separate composition lemma;
  until it exists the claim is about the isolated call.
- **Failure classes.**
  1. A world in which an equation waits is not clean, so no step is ever
     taken "in a state a run would not reach" on the way to a proof. The
     order of equations cannot matter in a run where none waits.
  2. With nothing pending, a call by declaration is an atomic sequential
     step: there is no fork, failure or answer delivery "while it is
     pending". The taint rule and rule D are not needed for proofs.
  3. Ground captures are required at the start; a closure is then a closed
     value, and closure equality compares ground environments. `early-call`
     and proviso 2 become one check.
  4. Because a clean verification needs only the closure value and nothing
     from the surrounding branch, it can run in a Machine of its own after
     the program's run. That is a second step; the first experiment does not
     need it.
- **Unknown-length tuples.** In a clean world every outer variable a `for`
  body mentions is ground, so the rounds bind nothing outside and each is a
  function of its item. A per-kind or per-cell round is then a sound summary
  of a pure map (array partitioning), with a two-line argument. The parked
  branch's classes K, M and W, `for-waits`, holding and the effect gate exist
  only to handle rounds that wait; they reduce to "not clean".
- **Precision.** From the measurement in section 0: 70 of the 73 functions
  proved in the guide stay proved; the three lost are parameter patterns
  whose match waits and resumes. Every row of the verify table that is
  proved by a case split or by the solver stays as it is if its worlds are
  clean (to be measured). Lost: functions that bind a local unknown after
  using it, and both false proofs of section 0, which wait.
- **Witnesses.** As today, and stricter: a model of a world's path condition
  is replayed on the plain Machine, and only a replayed run makes a finding
  definite. "Stuck" is reported only with a concrete stuck run; a stuck or
  waiting world without one is inconclusive. Findings are under-approximate,
  proofs over-approximate, and neither is used as the other.
- **Effort.** Small first step: a `waited` bit per world set at the one place
  `blocked` transitions are produced, an `open-capture` bit, and the
  demotion in `readWorlds` (days). Then the isolated run (one to two weeks),
  then unknown-length tuples rebuilt on clean worlds from `tuples.ts` (one to
  two weeks). Lemma W and the composition lemma are written proofs, checked
  by the differential oracle.
- **Departures from Essential Verse.**
  1. A function whose verification waits and then resumes is inconclusive,
     where the rewriter accepts it. A new instance of "inconclusive where
     verify cannot be sure"; needs approval.
  2. A closure with a capture unbound when it is verified is inconclusive
     (replaces proviso 2 and `early-call`). Needs approval.
  3. "Stuck" only with a concrete example; otherwise inconclusive. Changes
     how verify reports. Needs approval.
  4. Later: verification in a Machine of its own after the run, where the
     rewriter rewrites `verify` with the program. Needs approval.
  5. Unknown-length tuples: beyond Verse's limits, so pre-approved, to be
     recorded in departures.md when built.

### Design C: an abstract machine with a suspension domain

- **Domain.** Abstract Machine states, derived from the Machine in the
  abstracting-abstract-machines manner: an abstract store (insts, may- and
  must-alias, a rigid flag per variable and search), an abstract task list
  that keeps order, and for each suspended task its wake condition (Hanus's
  residuation sets; Codish, Falaschi and Marriott's abstract suspended
  goals). Counts as in Design A.
- **Soundness statement.** A Galois connection between sets of Machine states
  and abstract states, with each abstract transition over-approximating the
  Machine's transition **for the Machine's scheduler**: leftmost first, the
  choice gate, the effect-order gate, the check ahead of a fork. If the
  abstract run from `f` on an abstract ground argument reaches no state with
  a task suspended for good and counts within the effect, every Machine run
  does too.
- **Failure classes.** 1: modelled, by tracking aliases to rigid variables;
  precision depends on must-alias. 2: approximations are abstract
  transitions with proved over-approximation. 3: captures may be free; the
  environment's sharing must be tracked through answers and the heap, which
  is the hardest part. 4: static.
- **Precision.** The only design that can prove a function that waits and
  resumes ("running backwards", a parameter pattern that waits). Those are
  few in the guide, and most are `<iterates>` demonstrations.
- **Witnesses.** None of its own.
- **Effort.** Large: an abstract counterpart of `machine.ts` and
  `evaluator.ts` (about 4,000 lines), and every scheduler rule becomes a
  proved abstract rule. Any change to the scheduler reopens the proof. This
  is the current problem, made explicit rather than removed.
- **Departures.** A static judgement where Verse has none; verdicts may be
  weaker or stronger than the rewriter's case by case.

### Side by side

|                        | A: moded judgement | B: clean worlds                | C: abstract machine     |
| ---------------------- | ------------------ | ------------------------------ | ----------------------- |
| sound against          | Seq, then Lemma W  | Seq, then Lemma W              | the Machine's scheduler |
| scheduler in the proof | Lemma W only       | Lemma W only                   | all of it               |
| case splits            | no                 | yes                            | possible, costly        |
| waits that resolve     | inconclusive       | inconclusive                   | may prove               |
| rangeless recursion    | fixpoint           | inconclusive (as today)        | fixpoint                |
| witnesses              | separate search    | from path conditions, replayed | separate search         |
| distance from `main`   | new verdict source | a filter on today's worlds     | new engine              |
| distance from Verse    | far (static)       | near (still verify by running) | far (static)            |

## 4. Recommendation

**Design B, starting as a filter on `main`.** Reasons:

- It is the only design that stays "a verifier that runs functions on unknown
  arguments", which is what funl explores and what the authors do.
- It removes the scheduler from the soundness argument the way Mercury and
  the leftmost suspension analyses do: by proving first that nothing waits.
  One lemma about the Machine (Lemma W) replaces the open-ended list of
  scheduler obligations.
- The measurement suggests the cost is small on the guide's programs (3 of 73
  proved functions), and both false proofs found on `main` fall outside the
  fragment.
- It makes the parked unknown-length work simple instead of discarding it.
- Design A's insts are the static description of the same fragment; it can
  follow later as a recursion summary or a pre-check, with approval. Design C
  is warranted only if functions that wait and resume turn out to matter.

**Main risks.**

- **Lemma W may be false as stated.** Candidates: the check ahead of a fork,
  the effect-order gate (it reads the whole program), the nesting limit, a
  primitive that reports progress on a skolem where the concrete step waits.
  Each would show up as a clean world whose replay disagrees.
- **Clean under a skolem is not obviously clean on every instance.** A step
  on a skolem must wait whenever the concrete step can ("The audit of skolem
  steps" already argues the converse direction); this needs its own check.
- **Composition.** The statement covers the isolated call. A proved function
  called from a branch with pending work may still be held back by the
  caller's waiting choices; the result should agree, but that is a lemma not
  yet stated.
- **Precision on idioms not in the guide**: a typed local declared before it
  is bound (`y: int; …; y = x`) waits, so such functions become
  inconclusive. A later, separately justified relaxation could admit a wait
  on a branch-local variable in a branch with no search open; it is not part
  of this proposal.
- **Class 4 stays** until verification moves to its own Machine.
- The measurement here is rough (attribution by source range, guide programs
  only).

**The smallest first experiment.** On a branch from `main`, with no change to
the scheduler:

1. Record per world whether any `blocked` transition occurred inside it
   (`waited`), and whether the verified closure reached an unbound cell when
   the world started (`openCapture`). Do not change any step.
2. Report, without changing verdicts yet, how many proved functions are
   clean over: the guide's snippets, the 68 rows of
   `src/verify.table.test.ts`, the debugger's examples.
3. Bring over only the test tooling of `verify-unknown-length` (the
   differential oracle, `approximations.corpus.ts`, the `doubtRepros`) and
   ask one question: **is there any program where a function is proved with
   every world clean and a concrete run on a ground argument is stuck or
   breaks the effect?** Restrict the oracle to programs `main` models (no
   unknown-length tuples).
4. Plant a bug to check the oracle can fail (for instance, do not set
   `waited` for a wait inside a nested search) and see it caught.

Outcomes: zero counterexamples and a small precision loss supports Design B
and justifies writing Lemma W down and asking for the departures. A
counterexample is a clean world that disagrees with the Machine: it names
the exact scheduler rule that Lemma W misses, which is worth knowing before
any design is built.
