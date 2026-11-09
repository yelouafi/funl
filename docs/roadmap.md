# Roadmap: from VC to Verse

funl implements most of the Verse Calculus (VC, ICFP'23; see the
[feature map](feature-map.md)). Two moves lead from there towards Verse. They
are mostly independent, and failure contexts are where they meet.

"The notes" below are the SPJ slides and lecture notes in `docs/verse/`. Where
this page describes shipped Verse (the version in Unreal Editor for Fortnite)
beyond those notes, it says so; that part comes from general knowledge, not
from the references in this repository.

## Move 1: VC to Verse (what programs mean)

VC is a core calculus: a dozen constructs and their rewrite rules. Verse is a
surface language built on it. This move adds what changes or extends what runs.

| Kind                          | Examples                                                                                                                                                    | Machine impact                             | funl today                                                         |
| ----------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------ | ------------------------------------------------------------------ |
| Pure sugar, rewritten into VC | `f(x) := e` definitions, `for (x : xs)`, ranges `a..b`, `set x += 1`, ANF for nested calls, option `?t` as a 0-or-1 tuple                                   | None; parser only                          | Partial: `x := e`, patterns, `var`/`set`, `x: t`                   |
| New runtime semantics in VC   | References and `split` (Appendix F), labeled choice and sorted results (§5.2)                                                                               | Machine work                               | References, `split`-style threading and `for` ✅; labeled choice ✗ |
| Verse beyond the paper        | Records and classes, open functions and overloading, strings and maps, structured concurrency (shipped Verse: `spawn`, `race`, `sync`), I/O in transactions | Large; concurrency needs another scheduler | ✗                                                                  |

On this axis funl is near the end of what the paper specifies. Beyond it,
little is written down: the notes mention classes, open functions and
transactional memory in a line each.

## Move 2: untyped to typed (which programs are allowed)

VC is untyped; Verse has a verifier, "necessarily conservative" in the slides.
The notes' key idea is that types are terms: a type is a partial identity
function, so `int(x)` returns `x` or fails. That gives two halves.

- **Dynamic half: types as run-time checks.** funl has this: `int`, `tuple`,
  user types such as `nat`, and `x: t` as sugar for a check.
- **Static half: a verifier that rejects programs before they run.** funl has
  none. It comes in layers of increasing difficulty:

| Layer           | Question it answers                                                                                                                           | Difficulty                                                                                                                                          |
| --------------- | --------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------- |
| a. Shapes       | Is this an int, a tuple, a function? Can `f` be applied?                                                                                      | Conventional type checking, complicated by logic variables and backward evaluation.                                                                 |
| b. Cardinality  | Can this fail, succeed once, or give many results? (`<succeeds>`, `<decides>`, `<fails>`.) Failure contexts belong here.                      | Moderate. Self-contained for first-order code; higher-order calls need effects on function types, which is layer a.                                 |
| c. Side effects | Does this read, write or allocate references, or suspend? (Shipped Verse: `<reads>`, `<writes>`, `<allocates>`, `<transacts>`, `<suspends>`.) | Moderate; builds on our references.                                                                                                                 |
| d. Domains      | Is `f[x]` called inside `f`'s domain? Is `x: nat` really non-negative?                                                                        | Research. The notes' `verify(uf){ … }` runs the program's own code on an unknown function `uf`: abstract interpretation, close to refinement types. |

The static half is mostly erasable: without the annotations the dynamic
semantics is unchanged, so the verifier only rejects programs. Two exceptions:

- **`x: t` binds the type's result** (`x := t(i)`). funl ignores the result, a
  documented departure that matters once types do more than check.
- **Higher-order types** (`f: int -> int`) cannot be checked at the boundary
  once. The notes mention wrapping in the style of Findler and Felleisen: the
  function is wrapped so each call checks its argument and result. That is a
  run-time change, so it belongs to move 1 as well.

## How the moves meet

- Failure contexts are layer b. They need nothing from move 1 except the call
  syntax `f(x)` versus `f[x]`.
- Their hard case, calling a function parameter, needs effects on function
  types: layer a, plus wrapping if checked at run time.
- Side effects (layer c) presuppose move 1's references, which we have.
- Most of move 1 is independent of move 2. The exceptions are overloading,
  open functions and classes, which dispatch on types.

## A route

1. **Dynamic first: function types as wrapped contracts** (`f: int -> int`). It
   continues what funl does with types, and a wrapper's checks show in the
   trace.
2. **Inference shown, not enforced:** shapes and cardinality for each node in
   the Core view, so the static semantics can be read beside the dynamic one.
3. **Opt-in checking:** `<decides>` and `<succeeds>` annotations, `f[x]`, and
   failure contexts. Unannotated programs keep running, a documented departure
   from Verse's default of `<succeeds>`.
4. **Side effects** (layer c) on top of references.
5. **Domains** (layer d), if we want to go into verification proper.

Move 1's sugar (`for (x : xs)`, definitions, ANF) can be added at any point as
small, independent steps.
