# Roadmap: from VC to Verse

funl implements most of the Verse Calculus (VC, ICFP'23; see the
[feature map](feature-map.md)). Two moves lead from there towards Verse. They
are mostly independent, and failure contexts are where they meet.

"The notes" below are the SPJ slides and lecture notes in `docs/verse/`. Where
this page describes shipped Verse (the version in Unreal Editor for Fortnite)
beyond those notes, it says so; that part comes from general knowledge, not
from the references in this repository. "The authors' implementation" is
[augustss/verse-semantics](https://github.com/augustss/verse-semantics)
(commit `d0eabab`, June 2026), a Haskell rewriter that runs the latest version
of the language; it is described in the next section.

## Where the authors are now: Essential Verse

The notes (lecture 3, and the rewrite-semantics slides) and the authors'
implementation describe three languages, not one calculus:

```
Source Verse --superficial desugaring--> Essential Verse (terms t) --matching ∃u. u ⇝ t--> Core Verse (expressions e)
```

Matching is a set of rewrite rules applied during evaluation, not a translation
done up front.

### Changes from VC (ICFP'23)

| Change                           | VC                                                     | Essential and Core Verse                                                                                                                                     |
| -------------------------------- | ------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| Search primitives                | `one{e}` and `all{e}`; `if` is desugared through `one` | `iter(ic)(e){z}`, a fold over the choices of `e` with `ic` ∈ {`if`, `all`, `for`}. `one{e}` is `if (x:=e) then x else fail`; `all{e}` is `for (x:=e){x}`.    |
| Branches kept out of a condition | `λ⟨⟩.e`                                                | A dedicated `delay{e}` value                                                                                                                                 |
| Existentials                     | `∃x.e`, equations substituted in context               | `∃X{hp}.e`: a block carrying its own heap, with promotion and substitution rules                                                                             |
| Calls                            | `f v`, one form                                        | `f[x]` may fail; `f(x)` is `check<succeeds>{f[x]}`, checked at run time through `all` and statically by verify                                               |
| Effects                          | None                                                   | `<succeeds>`, `<decides>`, `<fails>`, `<iterates>` on functions and on `check<fx>{e}`; side effects are parsed but ignored                                   |
| `x: t`                           | Not in VC                                              | `x := :t`, which binds the type's result                                                                                                                     |
| Data                             | Tuples                                                 | Arrays with splices `..e`, strings as character arrays, maps, and `truth{v}` (which defines `?t`)                                                            |
| References                       | Appendix F                                             | Missing from the rewriter. The store tests run only under evaluators that are not in the public repository, so Appendix F remains our source for references. |
| Lambda unified with data         | Stuck                                                  | Fails, because the heads differ; this matches funl's documented departure                                                                                    |

Their `iter(for)` also takes one success at a time: when the condition's first
alternative reaches a value, it emits that body's application ahead of the fold
over the remaining alternatives. With no references, the rewriter has no
specified order between that body and the next alternative; the order can
change only whether a failing or diverging program terminates. funl has
references, which make the order observable in results, so it keeps the
Appendix F `split` order: a body runs before the next success is sought.

### Matching factors constructs

One judgement, `u ⇝ t` ("t matches u"), has two readings that share the same
rules:

- **Evaluate:** `u` is fresh and `t` computes it. A program is `∃u. u ⇝ t`.
- **Match:** `u` is an incoming value and `t` destructures or checks it.

Constructs that VC and funl treat separately become a single rule each:

| Construct             | Rule                                                                                                                                                      |
| --------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `x := t`              | MDEF: `x = (u ⇝ t)`. A definition is a match.                                                                                                             |
| Parameters            | A function's domain is a term matched against the argument, so any expression form works as a parameter: `(x, ..rest)`, `i -> x : arr`, `where`, choices. |
| Types                 | `:t` in a domain position is `t[u]`; `x: int` is `x := :int`; `type{t}` is `function(x:=t){x}`. A type is just a term.                                    |
| Computed types        | The authors' test EV10, `f(c:int, a:=if (c=0) then :int else :succ) := a`, uses an `if` that picks a type as a parameter pattern.                         |
| Function types        | Matching against `function(at)<fx>{bt}` (MFUN) wraps the function in a contract in the style of Findler and Felleisen, and also produces its `verify{}`.  |
| Tuples                | MTUP covers construction and destructuring, with splices on both sides.                                                                                   |
| `for`/`if` conditions | Terms whose binders are scoped by blocks.                                                                                                                 |

The rules track position. In a domain, `:t` is checked (`t[u]`). In a range it
becomes an assertion: checked at run time, and assumed inside `verify`. Whether
a function pattern is top-level or nested decides whether to wrap. Choice,
unification, `iter`, blocks with heaps and β-reduction stay in the core.

funl's evaluator was already halfway there. `evaluate(expression,
environment, destination)` is `u ⇝ t` read only as "evaluate", with the
destination as an output slot. funl now compiles matching into its core at
parse time, as the notes describe ("reduce to Core Verse by means of
matching"), for annotations and parameters: `x: t` is `x = t[x']`, and a
parameter is a term whose matches run at the start of the body. The machine is
unchanged, so each match shows in the debugger as ordinary core steps.

### Verification in the authors' implementation

Outside `verify`, each function definition also produces
`verify(u){ u ⇝ domain; check<fx>{ body ⇝ range } }`, where `u` is a skolem
(an unknown constant). Primitive operations on skolems fork into assumption
branches: `r > s` gives one branch assuming it and one assuming its negation,
which fails. A small solver (union-find plus Bellman–Ford for difference
constraints) prunes unsatisfiable branches. This is layers b and d below, done
by symbolic execution in the same rewrite system rather than by a separate
checker.

## Move 1: VC to Verse (what programs mean)

VC is a core calculus: a dozen constructs and their rewrite rules. Verse is a
surface language built on it. This move adds what changes or extends what runs.

| Kind                          | Examples                                                                                                                                                    | Machine impact                             | funl today                                                         |
| ----------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------ | ------------------------------------------------------------------ |
| Pure sugar, rewritten into VC | `f(x) := e` definitions, `for (x : xs)`, ranges `a..b`, `set x += 1`, ANF for nested calls, option `?t` as a 0-or-1 tuple                                   | None; parser only                          | Partial: `x := e`, patterns, `var`/`set`, `x: t`, ANF              |
| New runtime semantics in VC   | References and `split` (Appendix F), labeled choice and sorted results (§5.2)                                                                               | Machine work                               | References, `split`-style threading and `for` ✅; labeled choice ✗ |
| Verse beyond the paper        | Records and classes, open functions and overloading, strings and maps, structured concurrency (shipped Verse: `spawn`, `race`, `sync`), I/O in transactions | Large; concurrency needs another scheduler | ✗                                                                  |

On this axis funl is near the end of what the paper specifies. Beyond it,
little is written down: the notes mention classes, open functions and
transactional memory in a line each.

## Move 2: untyped to typed (which programs are allowed)

VC is untyped; Verse has a verifier, "necessarily conservative" in the slides.
The notes' key idea is that types are terms: a type is a partial identity
function, so `int[x]` returns `x` or fails. That gives two halves.

- **Dynamic half: types as run-time checks.** funl has this: `int`, `tuple`,
  user types such as `nat`, and `x: t` as sugar for a check.
- **Static half: a verifier that rejects programs before they run.** funl
  has one that reports and never rejects (steps 3 to 7 below). It comes in
  layers of increasing difficulty:

| Layer           | Question it answers                                                                                                                           | Difficulty                                                                                                                                          |
| --------------- | --------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------- |
| a. Shapes       | Is this an int, a tuple, a function? Can `f` be applied?                                                                                      | Conventional type checking, complicated by logic variables and backward evaluation.                                                                 |
| b. Cardinality  | Can this fail, succeed once, or give many results? (`<succeeds>`, `<decides>`, `<fails>`.) Failure contexts belong here.                      | Moderate. Self-contained for first-order code; higher-order calls need effects on function types, which is layer a.                                 |
| c. Side effects | Does this read, write or allocate references, or suspend? (Shipped Verse: `<reads>`, `<writes>`, `<allocates>`, `<transacts>`, `<suspends>`.) | Moderate; builds on our references.                                                                                                                 |
| d. Domains      | Is `f[x]` called inside `f`'s domain? Is `x: nat` really non-negative?                                                                        | Research. The notes' `verify(uf){ … }` runs the program's own code on an unknown function `uf`: abstract interpretation, close to refinement types. |

The static half is mostly erasable: without the annotations the dynamic
semantics is unchanged, so the verifier only rejects programs. Two exceptions:

- **`x: t` binds the type's result** (`x := t(i)`), which funl now does, so a
  type that changes its argument changes the bound value.
- **Higher-order types** (`f: int -> int`) cannot be checked at the boundary
  once. The notes mention wrapping in the style of Findler and Felleisen: the
  function is wrapped so each call checks its argument and result. That is a
  run-time change, so it belongs to move 1 as well. funl now does this, as
  `f: type{(:int) => :int}`.

## How the moves meet

- Failure contexts are layer b. They need nothing from move 1 except the call
  syntax `f(x)` versus `f[x]`.
- Their hard case, calling a function parameter, needs effects on function
  types: layer a, plus wrapping if checked at run time.
- Side effects (layer c) presuppose move 1's references, which we have.
- Most of move 1 is independent of move 2. The exceptions are overloading,
  open functions and classes, which dispatch on types.

## A route

1. **Matching as the evaluation step** (`u ⇝ t`), with `x: t` binding the
   type's result. This aligns funl with Essential Verse and merges parameters,
   `:=` and types into one evaluation path.
   - ✅ `int` and `tuple` are visible partial identities: `int[u]` returns an
     unknown `u` at once, and only the check waits. A user type is visible only
     if it returns its argument apart from its checks (`(n: any) => { n >= 0; n }`).
   - ✅ `x: t` binds the type's result, and parameters are terms (any
     expression, with `where`; a bare name is an occurrence), compiled to core
     matches.
   - ✅ Block scope: `:=` and `:` bind across their whole block (forward uses
     work), a name is declared once per block, and choice branches, function
     bodies and search bodies are blocks while braces only group.
   - ✅ No atoms-only rule: compound operands are named with fresh `$`
     variables, left to right, as VC's ANF desugaring does, so `f(g(x))`,
     `a + b * c` and `(x := 1, x + 1)` parse.
2. **Dynamic first: function types as wrapped contracts** (`f: int -> int`),
   following the MFUN rule, together with `f(x)` as `check<succeeds>{f[x]}`. A
   wrapper's checks show in the trace.
   - ✅ Calls: `f[x]` is the plain call and `f(x)` is `check<succeeds>{f[x]}`,
     whose results are collected like `all`'s; a count other than one is an
     error, a new outcome distinct from failure, which stops the searches
     around it. `check<succeeds|decides|fails>{e}` is written directly too.
     Compound arguments are named before the check, as the authors'
     desugaring does. Examples that fail, choose or run backwards now use
     `f[x]`. `alloc`, `read` and `write` are not wrapped.
   - ✅ Function contracts: `type{t}` is `function(x := t){x}`, and matching
     a value against a function term wraps it as MFUN does: the wrapper
     matches the domain, calls the value with `f[p]`, and matches the range,
     where `:t` checks. `:t` is also an expression, an unknown of type `t`.
     A parameter `x := (at) => bt` wraps too. The static `verify{}` is left
     for step 6.
3. ✅ **Inference shown, not enforced:** shapes and cardinality for each node in
   the Core view, so the static semantics can be read beside the dynamic one.
   Shapes are unions (sets of values), counts are ranges named with Verse's
   effects, values are unified as terms so aliases survive, references are
   allocation sites holding every write, calls are analyzed per call site
   with a fixpoint for recursion, and a line under the Core view shows the
   highlighted or clicked node.
4. ✅ **Checking:** `<succeeds>`, `<decides>` and `<fails>` on
   functions, checked by a verify pass built on step 3's inference (since
   step 7 no longer part of verify), as diagnostics that do not
   stop a run. As in the authors' rewriter the effect
   does not change a run. Verify runs where a function is made and analyzes
   its body for a ground skolem argument, outside the parameter's matches,
   pointing at the culprits outside failure contexts; calls with arguments
   that are not ground are checked where they are made. Effects on function
   types are assumed for functions from outside (tracked in shapes) and
   checked where known ones meet them. Unannotated functions were not
   checked then; since step 7 a function with no count is `<succeeds>`, as
   in Verse, and `<iterates>` (any number of results) exists too.
5. ✅ **Side effects** (layer c) on top of references. The authors' implementation
   ignores them, so here funl goes beyond it, with shipped Verse's heap
   effects: `<reads>`, `<writes>`, `<allocates>`, `<transacts>` (all three) and
   `<computes>` (none), checked by the same verify pass as diagnostics
   (since step 7 parsed and accepted, not checked, as in the authors' core). A
   function's own state (vars and references made in the call that never
   leave it) does not count. Without a heap effect a function may touch any
   state, as Verse's default allows, including a function type's unknown
   function; with one, it is checked like a count. `<suspends>` and
   `<varies>` are left out: funl has no concurrency, and its effects are all
   transactional, so Verse's `<no_rollback>` restriction has nothing to forbid.
6. ✅ **Domains** (layer d): facts about integers on each path of the
   analysis, domain facts, and declared ranges (6a to 6c). The plan and its
   decisions (facts inside the existing analysis, the soundness statement,
   the stop line) are in [domains.md](domains.md).
7. ✅ **Verify as a mode of the Machine**, the authors' design, which step 6
   kept as a reference: each function with a declared count effect is run on
   a skolem argument, an undecided test splits the world, a call to a
   function with a declared range and effect is taken by its declaration,
   and a recursive call with no range makes the verdict inconclusive. Its
   verdict (proved, violated, stuck, inconclusive) is the only one shown: the
   analysis of steps 3 to 6 feeds no verdict, and keeps signatures, shapes
   and counts for the Core view. Design,
   decisions, the three-way comparison with the authors' rewriter and the
   open questions are in [verify-machine.md](verify-machine.md). Not built:
   references inside a verification (its stage 4).

Move 1's remaining sugar (`for (x : xs)`, definitions) can be added at any point as
small, independent steps.

## Later

- **Recursive `<iterates>` functions can be proved.** Today a recursive call
  to an `<iterates>` function is never taken by its declaration
  (`iteratesRefusal` in src/declaration.ts), so Part I's generators (`range`,
  `from`, `append`) are unknown. The authors' rewriter does not define this
  case either: its Skolemise rule has `Iterates -> error "reduceOfType:Iterates"`
  ("Not sure, probably impossible"), so any rule here is funl's own.
  Proposed rule: when the caller is the `<iterates>` function itself and no
  search counts the call's results between the call and the function's
  results (no check or `f(x)`, `one`, `all`, `for`, `if` condition), take the
  call as `<decides>` is taken: no result, or one unknown result its range
  holds of. This is sound because the function claims no count and each
  result runs through the rest of the body on its own (state already gives
  the world up). With a count in the way, it stays refused. Keep the rule
  that recursion needs a range: `range` and `from` declare `: int` and are
  proved; `append` has no list type, so it stays inconclusive unless the range
  requirement is dropped for `<iterates>` (an unconstrained result, on which
  any computation waits). Then update Part I's captions and snippets, Part
  III's recursion section, and add an aside that the rule is funl's.

  _Why it is sound, read coinductively._ An `<iterates>` function denotes a
  possibly infinite stream of results (`from[n]` gives n, n+1, … forever).
  "Every result is in the range" is a safety property of the stream, a
  greatest fixed point, so it can be proved coinductively: assume it at the
  recursive call, check the results the body gives directly, and the cycle
  closes, as in the subtyping algorithm for recursive types (Pierce, _Types
  and Programming Languages_, ch. 21: a goal met again in the assumption set
  is proved). The one result skolem then stands for "any element of the
  stream", not for "the one result". The induction of docs/verify-machine.md
  also covers it, indexed by the steps until a given result appears rather
  than until the run ends, but the coinductive reading fits a generator that
  never ends. For `<succeeds>` and `<decides>` the two readings justify the
  same rule and accept the same programs (both take partial correctness, so
  `f(n) := f(n)` is proved); nothing changes there.

  It also explains the boundary of the rule. A count over the stream is not a
  safety property: "all the results" of `from` never ends, and "at least one
  result" is liveness. Coinduction proves neither, so a call whose results a
  search counts stays refused.

  _Further: productivity._ A recursive call guarded by a choice that offers a
  result first, as in `n | from[n + 1]`, gives its next result after finitely
  many steps. A guardedness check could prove liveness claims such as
  "`one { from[1] }` succeeds". Research, not part of the rule above.
