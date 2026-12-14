# Sixteenth review, of the note at 8c34aa2

A check of [VERSE-CONSTRAINTS.md](VERSE-CONSTRAINTS.md) with
[Review15Checks.v](Review15Checks.v), [Review15Further.v](Review15Further.v)
and [Balanced.v](Balanced.v), at `8c34aa2`. [REVIEW.md](REVIEW.md) to
[REVIEW-15.md](REVIEW-15.md) cover the earlier models.

The note changes no rule. It was written to answer a question from the
owner: the Verse authors do not check a program by the shape of its types
alone, their verifier records facts about unknown values and asks a solver
about them, so how does that compare with what this experiment does? The
note describes the authors' design, separates three problems with three
tests, proposes a judgment `Γ ; Φ ⊢ e : R`, and ends with four questions
for the reviewer.

This review answers the four questions with two prototypes rather than
with opinion. Both are in the appendix. Neither is part of the model and
neither is proved sound: every statement about them below is an `Example`
computed over finite samples, and the text says "tested" where that is the
evidence. Adopting any rule from them changes `Typed` and is the owner's
decision.

The short version:

- The note is accurate where it can be checked.
- Most of what the current discipline gives up relative to the frozen
  checker comes back with no names, no equations and no solver.
- Order comes back with ordered sequences of answer shapes and endings,
  as the note expects.
- What is left needs one thing from the Verse design: a single name for
  the answer of a call, so that two uses of the same call agree. Arithmetic
  is needed for very little, and that is partly because this core has
  almost no arithmetic.
- The prototypes also show four new problems, listed under Findings.

## Verified

- The three new modules compile under Coq 8.16.1 and under 8.18.0 on top of
  the fifty-eight earlier ones, which are byte-identical to `a444042`.
  `coqchk -silent` passes on each of the three. Their 39
  `Print Assumptions` report `Closed under the global context`. There is no
  `Admitted` and no axiom.
- [Review15Checks.v](Review15Checks.v) is the appendix of REVIEW-15 with
  one comment line added.
- The appendix below compiles under Coq 8.16.1 and under 8.18.0, with
  33 closed `Print Assumptions`. `coqchk` passes on it. It takes about seven
  minutes, nearly all of it in the modules that hold the tests.

## The note is accurate

Every sentence about the Coq model matches the theorem it cites. The
figure "361 of the 440" is confirmed (`recovered_counts`). Five
qualifications, none of which changes the argument:

1. `order_required` is stronger than the prose. Its hypotheses ask for
   commutativity directly under `One` only, and for soundness at one input
   under one call. `order_required_applies` instantiates it to `Typed` at
   every contract.
2. `correlation_clash` shows the runs at input 0. The prose is about every
   number, and that holds (`correlation_every_input`).
3. The two bodies of the third test are `guardedUse Self` and
   `guardedUse atZero` from [Review8Checks.v](Review8Checks.v). The first
   is safe and the second is not, the current discipline accepts neither,
   and the frozen checker proves the first and refutes the second
   (`test3_in_model`). `independent_observations_insufficient` rules out
   exact deciders only, which is how the note words it.
4. The `Nⁿ Tⁿ` example matters less than the note suggests. A recursive
   call is read through its declared contract, so checking a body never
   needs the exact set of traces: it needs a declared description that the
   body preserves. `N* T*` is preserved by the body of the example (if the
   inner call gives `N* T*`, then `N`, that, and `T` give `N* T*`), on
   paper. What non-regularity removes is an inferred exact type for a
   recursive body. Today the example is typed at its declared contract
   (`balanced_typed`).
5. The account of the authors' verifier agrees with
   [the repository's own](../../docs/feature-map.md#verification-in-the-authors-implementation)
   and with [docs/verify.md](../../docs/verify.md). The slide numbers, and
   the statement that slide 34 leaves soundness open, could not be checked:
   there is no local copy and the lecture site was not reachable.

One thing the note's opening example hides. The core cannot state "the
result is greater than the argument". It has no comparison, and a claim is
a shape and a count. Its arithmetic is `Inc`, `AddVar` and the predecessor
that `Cases` binds. So in this core "how much logic is enough" is a
question about zero tests, empty tuples and the replies of calls. The
counts below should be read with that in mind. They say nothing about a
language with comparisons.

## The contrast, for the record

The authors' verifier is the evaluator run on an unknown argument. A type
is code, so checking it means running it, and a test on an unknown cannot
be decided. The run then forks, one path per outcome, and each path
records the assumption it made. The solver does not solve for values. It
answers one question, whether the assumptions of a path can hold together,
and a path where they cannot is discarded. The verdict is that every
remaining path behaves.

That design has three separable ingredients, and a fourth property it gets
for free:

| Ingredient                                         | What it buys                                 |
| -------------------------------------------------- | -------------------------------------------- |
| Case analysis on an unknown value                  | Facts that differ between paths              |
| One name for one unknown, shared by all its uses   | Agreement between two uses of the same value |
| A solver for arithmetic and order between names    | Facts such as `r = u + 1` implies `r > u`    |
| Order of answers (free, because the verifier runs) | Which answer comes first                     |

It is a procedure and not a definition. What it accepts is what the
rewriter and the solver manage to prove, so two programs with the same
behaviour can fork differently and get different verdicts. The frozen
checker of this experiment is that approach in miniature: sound, more
precise than `Typed`, and with six documented limits and an answer of
unknown. `Typed` is the opposite: one judgment, decided exactly, with laws,
and with none of the four rows above.

The two experiments below take the rows one at a time and ask how much
each one buys when it is added as a rule and not as a procedure.

## Experiment 1: case analysis on an unknown, and nothing else

Module `Partition` of the appendix is a variant of `StreamBounds.transfer`
with these changes:

- **Classes.** Four classes that do not overlap: zero, positive number,
  empty tuple, non-empty tuple. The three shapes of the model are their
  joins.
- **Finer primitives.** A literal has its class. `Inc` gives a positive
  number. `Cases` at zero runs only its zero arm. `Each` on the empty tuple
  is silent. `All` gives the empty or the non-empty tuple when the count
  says which.
- **Splitting.** Wherever one value enters an expression, a joined class
  is replaced by the alternatives over its classes, combined with the
  `either` that `Cases` already uses. That is at the root (the input and
  the fixed locals), in the consumer of `Then`, at the value bound by
  `LetIn`, and at the predecessor, head and tail bound by a case.
- Contracts and claims stay in the old lattice. `Self` reads its contract
  as before.

There are no names, no equations and no solver.

**Soundness, tested.** No violation in any of these:

- 175 closed terms, 11 contracts, 7 input classes, a pool of 2 to 20 legal
  call implementations per contract (`battery_sound`).
- 897 terms with one operator and one local, 6 contracts, 49 pairs of
  classes (`generated_sound`).
- 117,351 terms with two operators, 3 contracts, 21 pairs of classes. This
  one takes about twenty minutes and is not in the appendix.
- 40,000 random closed programs of depth up to five from an unrelated
  generator, 11 contracts, 7 input classes. The prototype says something
  other than "unproved" for 21,265 of them. The appendix holds the same
  test on 4,000 (`random_partition_sound`).

**What comes back.** On the sample of REVIEW-15 (124 bodies, 7 contracts,
868 pairs, of which the frozen checker proves 440), `recovered_counts`:

| Analysis                             | Of the 440 |
| ------------------------------------ | ---------- |
| Current `streamProof`                | 361        |
| Finer primitives, no splitting       | 404        |
| Splitting at the root only           | 412        |
| The prototype (splitting everywhere) | 414        |

- Forty-three of the fifty-three come from the finer classes alone.
- The prototype proves 438 pairs in all. Twenty-four of them are pairs the
  frozen checker leaves unknown, and it refutes none of them. The
  prototype is therefore no longer included in the frozen checker, and
  `frozen_includes` would not carry over.
- Nothing the current analysis proves is lost, on this sample and on the
  generated families (`never_worse`).
- On the wider battery of 175 terms and 11 contracts the current analysis
  proves 651 pairs and the prototype 829 (`battery_counts`).

Of the 33 bodies REVIEW-15 counted as lost (`lost_bodies`), 15 come back
for every contract, 2 for some, and 16 for none. Reading the definitions
of the 16: one needs order (`hiddenFault`), and fifteen need two uses of
the same call to agree. Of those fifteen, two also need an equality
learned by a case (`Z`, `Y0`) and two also need arithmetic (`P`,
`sumGuard`). That classification is by inspection and is not proved.

**Row by row** (`finding3`, `three_tests`, `dead_code`, `spec_limits`):

| Item                                                         | Prototype                              |
| ------------------------------------------------------------ | -------------------------------------- |
| `cases_or_gap`, `tuple_cases_gap`, `correlation_clash`       | fixed                                  |
| Both rows of `guard_gap`                                     | fixed                                  |
| `one_cases_gap`, `one_case_nonzero`                          | fixed                                  |
| Literal zero into `Cases`, empty tuple into `Each`           | fixed                                  |
| SPEC limits: correlated cases, positivity after an increment | fixed                                  |
| The five rows of `dead_code_strict`                          | four fixed, `One (Or Input fault)` not |
| The six rows of `dead_code_lenient`                          | still accepted                         |
| `first_shape_gap`, `clash`                                   | not fixed (order)                      |
| Third test of the note                                       | neither body accepted                  |
| `Then (All …) Each`, `throughAll`                            | not fixed (tuple length)               |
| SPEC limits: `A` and `E`, `atThree`, `parityCross`           | not fixed                              |
| `zero_stream`                                                | not fixed by the classes               |

## Experiment 2: ordered words with endings

Module `Words` gives every expression a type that is plain data. For each
class of the input and of each local, the type is a finite set of words. A
word is the ordered list of answer classes together with how the search
ended: done, cut or wrong. Every constructor of the language is one
function on these types (`compositional`):

- `Or`: only the done words of the left operand continue into the right.
- `Then`: substitution of the right operand's words for the letters of the
  left.
- `One`: the first letter.
- `Self`: a declared finite set, here derived from a count contract with a
  finite upper bound.

`Each` on a non-empty tuple and `Self` under an unbounded contract are
outside this prototype.

**Soundness, tested.** Every concrete trace is a word of its type, on the
897 generated terms under 6 contracts and the battery under 5
(`words_sound`), and on 12,000 random programs under 5 contracts, of which
11,895 are inside the fragment. The appendix holds 1,500 of them
(`random_words_sound`).

**Results** (`words_order`, `words_endings`):

- `clash`: the two orders get `[positive]` and `[empty tuple]`.
- `first_shape_gap`: all three claims hold.
- `mixedViaFirst` and `mixedAnswers`, the pair behind
  `public_not_compositional`: the same type, and the same type after
  `FilterNum`. Equal types are interchangeable here by construction,
  because a compound's type is computed from the types of its parts.
- `One (Or Input fault)`: typed, with no special rule.
- `Then Self fault` under a contract of no answers: safe, with no special
  rule.
- `Or (Then Self N) fault` under the same contract: the fault is reached
  on the done word and not on the cut word, which is the caution in the
  note's third question.
- The third test: still not accepted.

Neither prototype includes the other. On the battery each certifies a few
pairs the other does not (`words_against_counts`).

## Findings

### 1. The correlation fix is one case deep

`Or (Cases s N atZero5) (Cases s N atSucc5)` and
`Cases s N (Or atZero5 atSucc5)` have the same runs (`nested_runs`). Under
the contract of at most one number the prototype proves only the second,
and the frozen checker proves both (`nested_gap`). The predecessor is one
value, but each of the two outer cases splits its own copy of it. The word
types have the same gap.

This is the incoherence of REVIEW-15 finding 3, moved one level down. Any
fixed set of classes has it at its own depth. A set of classes whose depth
is read off the program text (exact small numbers up to the deepest nest
of zero tests, and "larger") might close it. That is untested.

### 2. The sixteen laws hold in a restricted form only

On instances the sixteen equations hold, together with commutativity of
`Or` and the seven unlisted laws of REVIEW-15, at inputs of a single class
and under consumers of the kind the prototype builds (`sixteen_hold`). As
`sameStream` states them today, for every input shape and every consumer,
the two unit laws fail (`unit_laws_restricted`):

- `Then Input e` against `e` at a joined input: `Then` splits the input
  and a bare `e` does not.
- `Then Self Input` against `Self` under a consumer that is worse at a
  joined class than at its parts.

The clean statement is probably a judgment defined at single classes only,
where a claim at a joined shape means the claim at each of its classes.
That is a proposal and is untested as a theorem.

### 3. The fault ending has to be inside the type

The note lists three endings and then asks that a safety claim exclude
`Wrong`. The prototype confirms that the exclusion cannot be made by
leaving faults out of the type. A first version that did so could not type
`One (Or Input fault)`. A fault has to be an ending of a word, so that
`One` can drop a fault it never demands, and safety is then the claim that
no word of the whole type ends in one.

### 4. Words blow up under counted contracts

Under a contract of two or three numbers, chains of two, three and four
calls give 16, 48 and 148 words, and the last takes about 5 s. The count
intervals of the current analysis give `[16,81]` in a millisecond. A real
version needs intervals on a repeated letter. Substituting a set of
several words for a repeated letter leaves that form, and what to do there
is a new choice of approximation.

### 5. A stream of no answers still needs its own rule

The classes do not settle `zero_stream`. Treating a stream with upper
bound zero as silent, so that its consumer is not consulted, accepts all
four rows and stays sound on the tests. The two descriptions mean the same
traces (`zero_is_silent`). The count analysis cannot express
`One (Or Input fault)` at all. The word types need neither rule.

### 6. Splitting costs 2ⁿ unless consumers are shared

A chain of n calls doubles the work at each step: 0.1 s at 16 and about
2 s at 20, where the current analysis is instant at 200. Computing each
consumer once per class (module `Shared`) removes this, a millisecond at
200, with the same summaries on the samples (`shared_same`). The timings are not in
the appendix.

### 7. Agreement between two calls is what remains

Fifteen of the sixteen bodies that do not come back need it. One example
suggests it may be acceptable as a documented limit and not a defect.
`guardedUse Self` asks the call for a number and then calls again:

```text
require a number from f(x)
return f(x) + 1
```

`Then (Then Self FilterNum) Inc` uses the one answer it tested:

```text
y := the number from f(x)
return y + 1
```

Under the contract of zero or one answer of either shape the two have the
same runs for every legal call (`bind_once_runs`). The current discipline
already types the second and not the first (`bind_once_typed`). The rule a
programmer would be told is short: the checker does not assume that two
calls return the same thing, so name the answer once. That is one example,
and whether each of the fifteen has such a form was not checked.

## The four questions

**1. What should cross a boundary?** The word types are a sufficient
first-order interface for the first test, and for the second as far as the
classes separate the inputs. Equal types are interchangeable by
construction. Congruence for types that are equal as sets but listed
differently is not proved. The third test needs the reply of a call at a
given argument to be one fact shared by its uses. The smallest form is a
finite table, inside a body, from the syntactic argument of a call to its
reply. That is the sharing of identical questions that the frozen checker
already has. Nothing more has to cross a function boundary, because a call
is still read through its declared contract.

**2. How little logic is enough?** None for order, for agreement between
calls with the same argument, for nested cases (deeper classes) or for
tuple length (a class carrying a count). The `LetIn FilterNum` rows of
finding 3 are fixed by splitting the input, with no fact about the
retained value. Arithmetic is needed for `P` (predecessor, then
successor), `sumGuard` (commutativity) and the parity examples `atThree`
and `parityCross`. See the caveat above about what this core can state.

**3. How should unreachable code be handled?** The word types give one
rule that can be stated: a continuation is checked only at the letters
that occur, the right operand of `Or` only if some word of the left ends
done, and a fault is an ending like any other. A silent search that may be
cut still has a done word, so the right operand is checked, as the note
requires. In the count analysis the same rule holds by class, with the
rule of finding 5 added, and `One (Or Input fault)` stays out of reach.

**4. What can be promised about decisions?** Keep entailment over a
vocabulary that is finite and fixed by the program text: the class of each
value, and one atom per call and argument. Decide it by enumeration inside
the definition, and prove the decision function equal to the judgment, as
`decide_typing` is today. No budget belongs in the definition. A limit of
an implementation reports "not decided" and never "ill-typed".

**On `Γ ; Φ ⊢ e : R`.** The risk of rebuilding the frozen checker under
another name is real, and the third test is where it sits. Three things
would keep the judgment distinct: one inductive definition with an exact
decision procedure and no stage that can give up, exhaustive splitting
over a finite set of classes with no budget, and interfaces that are data.
If `Φ` admits open equations between names, it is the same machine again.

## Decisions for the owner

The two open decisions of REVIEW-15 (what a type is, and whether code that
is never run is exempt) now have concrete candidates. In the order the
evidence suggests:

1. **Does case analysis on an unknown enter the definition?** It is the
   cheapest large gain and needs no concept beyond the `either` the model
   already has. It requires a soundness proof, the restated laws of
   finding 2, and `principal` and `decide_typing` proved again.
2. **How deep are the classes?** Fixed at zero and positive, with finding
   1 as a documented limit, or read off the program text.
3. **Is the type an ordered word set?** It answers "what is a type" and
   gives one rule for code that is never run. It costs the count intervals
   their simplicity (finding 4).
4. **Is agreement between calls part of the judgment, or a documented
   limit?** Finding 7 is the case for a limit. The third test of the note
   is the case against.

Whatever is chosen, the rows of `finding3`, `three_tests`, `dead_code`,
`nested_gap` and `unit_laws_restricted` can serve as acceptance tests
fixed before any rule changes.

## Not checked

- Neither prototype is proved sound. The laws, monotonicity
  (`monotone_on_samples`), `never_worse` and `shared_same` are tests on
  instances.
- The two-operator family, the timings, and a deliberately wrong variant
  of the prototype that the battery catches (303 violations) were run in
  scratch and are not in the appendix.
- The reasons given for the sixteen bodies that do not come back are read
  off their definitions.
- The idea that classes of program-determined depth close finding 1, and
  the single-class formulation of finding 2, are untested.
- The paper argument that a declared regular language works for `Self` and
  `Each`, with inclusion as the check.
- The Verse slides.
- The appendices of the earlier reviews were not rebuilt. No module they
  import changed.

## Appendix: checks

```coq
(* Appendix of REVIEW-16. Two prototypes and the checks the review cites.
   Nothing here is part of the model, and no prototype is proved sound:
   every result about them is an Example computed over finite samples.
   Compile after the model modules of 8c34aa2 (including Review15Checks,
   Review15Further and Balanced). About seven minutes, nearly all of it in
   the modules PSound, PLaws, WSound and Random, which hold the tests. *)
Require Import Core.
Require Sizes Safety StreamBounds Erasure Symbolic ContractCheck ContractLaws PathLaws Discipline ValueSubstitution EffectOrder Principal Composition DisciplineLaws DisciplineChecks Review8Checks Review11Checks Review12Checks Review13Checks Review14Checks Review15Checks Review9Checks Relational Review15Further Balanced.
From Coq Require List Arith Bool Lia NArith.

(* Experiment 1. A variant of StreamBounds.transfer over a finite partition of values.

   DESIGN CHOICES, all explicit:
   1. Classes. Four atoms Zero, Pos, Empty, Cons (nonempty tuple) and the
      three joins NumC, TupC, AnyC of the old lattice.
   2. Summaries keep a class, not an old shape, so that a One/All/AssertOne
      boundary does not forget the class. Claims and contracts stay in the
      old lattice: a summary is certified after coarsening its class.
   3. Self. The contract q is read exactly as before: at any numeric class
      the reply is `fine (fst q)` (NumC/TupC/AnyC) scaled by `snd q`. A
      contract says nothing finer, and the argument class is not used.
   4. Inc emits Pos. AddVar emits Zero for Zero+Zero, Pos when either side
      is Pos, else NumC. ConsVar emits Cons. Literals emit their atom.
   5. Each: Empty is Silent; Cons is `scale (B 1 None) (k NumC)`; TupC is
      `scale many (k NumC)`. Elements are unknown numbers.
   6. Cases: Zero runs only z at Zero; Pos runs only p at NumC (the
      predecessor is unknown); NumC is `either` of the two. TupleCases:
      Empty runs z at Empty; Cons binds NumC and runs p at TupC.
   7. All: Silent or a zero-count numeric stream gives Empty, a numeric
      stream with lower bound >= 1 gives Cons, otherwise TupC.
   8. Splitting (`deep`). An evaluation `bind (evalIn call env e x) f` has
      ONE input value and one value per binder, so a join class may be
      replaced by `either` over its atoms. With deep = true this is done
      wherever a value enters an expression: at the root (input and fixed
      locals), in the consumer of Then (the next input), in the consumer of
      LetIn (the bound value), and in the arms of Cases/TupleCases. With
      deep = false no splitting happens after the root; `rootOnly` and
      `noSplit` below give the two weaker variants for comparison.
   No names, no equations, no solver. *)
Module Partition.
Import Core Sizes Safety StreamBounds.
Import List Bool Arith.
Import ListNotations.
Inductive cls := Zero | Pos | NumC | Empty | Cons | TupC | AnyC.
Scheme Equality for cls.
Definition hasC c v : Prop :=
  match c,v with
  | Zero, Num 0 | Pos, Num (S _) | NumC, Num _
  | Empty, Tup [] | Cons, Tup (_::_) | TupC, Tup _ | AnyC, _ => True
  | _,_ => False
  end.
Definition atoms c :=
  match c with
  | NumC => [Zero;Pos] | TupC => [Empty;Cons] | AnyC => [Zero;Pos;Empty;Cons]
  | a => [a]
  end.
Definition coarse c :=
  match c with Zero | Pos | NumC => Number | Empty | Cons | TupC => Tuple | AnyC => Any end.
Definition fine t := match t with Number => NumC | Tuple => TupC | Any => AnyC end.
Definition classOf v :=
  match v with Num 0 => Zero | Num (S _) => Pos | Tup [] => Empty | Tup (_::_) => Cons end.
Definition isNum c := match coarse c with Number => true | _ => false end.
Definition isTup c := match coarse c with Tuple => true | _ => false end.
Definition joinC a b :=
  if cls_beq a b then a else fine (join (coarse a) (coarse b)).
Definition subC a b :=
  cls_beq a b || match b with
                 | NumC => isNum a | TupC => isTup a | AnyC => true | _ => false end.
Definition addC a b :=
  match a,b with Zero,Zero => Zero | Pos,_ | _,Pos => Pos | _,_ => NumC end.

Inductive sumP := UnprovedP | SilentP | StreamP (c : cls) (b : bounds).
Definition consumerP := cls -> sumP.
Definition emitP : consumerP := fun c => StreamP c single.
Definition certifiesP p t b :=
  match p with
  | UnprovedP => false
  | SilentP => subcount zero b
  | StreamP c a => fits (coarse c,a) (t,b)
  end.
Definition togetherP p r :=
  match p,r with
  | UnprovedP,_ | _,UnprovedP => UnprovedP
  | SilentP,_ => r
  | _,SilentP => p
  | StreamP t a, StreamP u b => StreamP (joinC t u) (plus a b)
  end.
Definition eitherP p r :=
  match p,r with
  | UnprovedP,_ | _,UnprovedP => UnprovedP
  | SilentP,SilentP => SilentP
  | SilentP,StreamP u b => StreamP u (hull zero b)
  | StreamP t a,SilentP => StreamP t (hull a zero)
  | StreamP t a,StreamP u b => StreamP (joinC t u) (hull a b)
  end.
Definition scaleP b r := match r with StreamP t c => StreamP t (times b c) | _ => r end.
(* A stream with upper bound zero has exactly the traces of Silent (Done
   or Cut). With skip = true its consumer is not consulted. This is the
   only use of `skip`; the H1 prototype proper has skip = false. *)
Definition quietP (skip : bool) p :=
  match p with
  | StreamP _ b => if skip then match hi b with Some 0 => SilentP | _ => p end else p
  | _ => p
  end.
Definition feedP skip p (k : consumerP) :=
  match quietP skip p with StreamP t b => scaleP b (k t) | r => r end.
Definition onceP p := match p with StreamP t b => StreamP t (take1 b) | _ => p end.
Definition ensureOneP p :=
  match p with
  | StreamP t b => if subcount b single then emitP t else UnprovedP
  | _ => UnprovedP
  end.
Definition gatherP p :=
  match p with
  | SilentP => emitP Empty
  | StreamP c b =>
      if isNum c then
        emitP (match hi b with
               | Some 0 => Empty
               | _ => if 1 <=? lo b then Cons else TupC end)
      else UnprovedP
  | UnprovedP => UnprovedP
  end.

Fixpoint eithers (ps : list sumP) :=
  match ps with [] => SilentP | [p] => p | p :: rest => eitherP p (eithers rest) end.
Definition over (deep : bool) c (g : consumerP) :=
  if deep then eithers (map g (atoms c)) else g c.

Section Transfer.
Variable deep : bool.
Variable skip : bool.
Variable q : spec.
Fixpoint tr e (ctx : list cls) (x : cls) (k : consumerP) : sumP :=
  match e with
  | Input => k x
  | Lit v => k (classOf v)
  | Fail _ => SilentP
  | FilterNum =>
      match x with
      | AnyC => scaleP optional (k NumC)
      | _ => if isNum x then k x else SilentP
      end
  | Inc => if isNum x then k Pos else UnprovedP
  | Each =>
      match x with
      | Empty => SilentP
      | Cons => scaleP (B 1 None) (k NumC)
      | TupC => scaleP many (k NumC)
      | _ => UnprovedP
      end
  | Or a b => togetherP (tr a ctx x k) (tr b ctx x k)
  | Then a b => tr a ctx x (fun y => over deep y (fun y' => tr b ctx y' k))
  | LetIn a b => tr a ctx x (fun y => over deep y (fun y' => tr b (y'::ctx) x k))
  | One a => feedP skip (onceP (tr a ctx x emitP)) k
  | AssertOne a => feedP skip (ensureOneP (tr a ctx x emitP)) k
  | All a => feedP skip (gatherP (tr a ctx x emitP)) k
  | Cases _ z p =>
      let succ := over deep NumC (fun y => tr p ctx y k) in
      match x with
      | Zero => tr z ctx Zero k
      | Pos => succ
      | NumC => eitherP (tr z ctx Zero k) succ
      | _ => UnprovedP
      end
  | Self => if isNum x then feedP skip (StreamP (fine (fst q)) (snd q)) k else UnprovedP
  | Var i => match nth_error ctx i with Some y => k y | None => UnprovedP end
  | AddVar i =>
      match nth_error ctx i with
      | Some y => if isNum x && isNum y then k (addC x y) else UnprovedP
      | None => UnprovedP
      end
  | TupleCases _ z p =>
      let cons := over deep NumC (fun h => over deep TupC (fun y => tr p (h::ctx) y k)) in
      match x with
      | Empty => tr z ctx Empty k
      | Cons => cons
      | TupC => eitherP (tr z ctx Empty k) cons
      | _ => UnprovedP
      end
  | ConsVar i =>
      match nth_error ctx i with
      | Some y => if isTup x && isNum y then k Cons else UnprovedP
      | None => UnprovedP
      end
  end.
End Transfer.

(* Split the fixed locals and the input at the root. *)
Fixpoint overCtx (split : bool) (G : list cls) (g : list cls -> sumP) :=
  match G with
  | [] => g []
  | c :: rest => over split c (fun c' => overCtx split rest (fun r => g (c' :: r)))
  end.
Definition summarize (root deep skip : bool) q (G : list cls) x e :=
  overCtx root G (fun G' => over root x (fun x' => tr deep skip q e G' x' emitP)).
Definition claimP root deep skip q G x e (claim : spec) :=
  certifiesP (summarize root deep skip q G x e) (fst claim) (snd claim).

(* The prototype proper, and two weaker variants for comparison. *)
Definition summaryOf q G x e := summarize true true false q G x e.
Definition checkP q G x e claim := claimP true true false q G x e claim.
Definition proofP q e := checkP q [] NumC e q.
Definition rootOnly q e := claimP true false false q [] NumC e q.
Definition noSplit q e := claimP false false false q [] NumC e q.
Definition proofSkip q e := claimP true true true q [] NumC e q.

(* Boolean observations, for testing against the evaluator. *)
Definition hasCb c v :=
  match c,v with
  | Zero, Num 0 | Pos, Num (S _) | NumC, Num _
  | Empty, Tup [] | Cons, Tup (_::_) | TupC, Tup _ | AnyC, _ => true
  | _,_ => false
  end.
Fixpoint safeCb c s :=
  match s with Wrong => false | Give v r => hasCb c v && safeCb c r | _ => true end.
Fixpoint completeb s := match s with Done => true | Give _ r => completeb r | _ => false end.
Definition countedb b s :=
  (negb (completeb s) || (lo b <=? size s)) &&
  match hi b with Some m => size s <=? m | None => true end.
Definition describesb p s :=
  match p with
  | UnprovedP => true
  | SilentP => match s with Done | Cut => true | _ => false end
  | StreamP c b => safeCb c s && countedb b s
  end.
Definition meetsb (q : spec) s := safeCb (fine (fst q)) s && countedb (snd q) s.
Lemma hasCb_fine t v : hasCb (fine t) v = true <-> has t v.
Proof. destruct t,v; simpl; intuition discriminate. Qed.
Lemma safeCb_spec t s : safeCb (fine t) s = true <-> safe t s.
Proof.
  induction s; simpl; try tauto; try (split; [discriminate|tauto]).
  rewrite andb_true_iff, hasCb_fine, IHs. tauto.
Qed.
Lemma completeb_spec s : completeb s = true <-> complete s.
Proof. induction s; simpl; try tauto; split; try discriminate; tauto. Qed.
Lemma countedb_spec b s : countedb b s = true <-> counted b s.
Proof.
  unfold counted, countedb. rewrite andb_true_iff, orb_true_iff, negb_true_iff, Nat.leb_le.
  pose proof (completeb_spec s) as C.
  assert (H : (match hi b with Some m => size s <=? m | None => true end) = true <-> capped (hi b) (size s)).
  { unfold capped. destruct (hi b); [apply Nat.leb_le|tauto]. }
  rewrite H. destruct (completeb s); intuition discriminate.
Qed.
Lemma meetsb_spec q s : meetsb q s = true <-> meets q s.
Proof.
  destruct q as [t b]. unfold meetsb, meets, good. simpl.
  now rewrite andb_true_iff, safeCb_spec, countedb_spec.
Qed.
End Partition.

(* The test battery for the partition prototype. *)
Module Battery.
Import Core Erasure Sizes Symbolic Safety StreamBounds ContractCheck ContractLaws PathLaws Discipline ValueSubstitution EffectOrder Principal Composition DisciplineLaws DisciplineChecks Review8Checks Review11Checks Review12Checks Review13Checks Review14Checks Review15Checks Partition.
Import List Arith Bool.
Import ListNotations.
Definition QS : list spec :=
  [(Any,optional);(Number,single);(Number,optional);(Number,many);(Number,B 1 None);(Any,many);(Tuple,single)].
Definition QX : list spec := QS ++ [(Number,zero);(Any,single);(Tuple,many);(Number,B 2 (Some 3))].

(* Terms from REVIEW-15 finding 3, the note, and the dead-code rows. *)
Definition five := Lit (Num 5).
Definition n1 := Lit (Num 1).
Definition t0 := Lit (Tup []).
Definition fault := DisciplineChecks.fault.
Definition gate := LetIn FilterNum Inc.
Definition firstOf a b := One (Or a b).
Definition mixedViaFirst := Or (firstOf n1 t0) (firstOf t0 n1).
Definition atZero5 := Cases s five N.
Definition atSucc5 := Cases s N five.
Definition extras : list expr :=
  [ Or atZero5 atSucc5; Or atZero5 atZero5; Cases s (Or five N) (Or N five);
    Or (TupleCases s five N) (TupleCases s N five); TupleCases s (Or five N) (Or N five);
    One (Or (Lit (Num 0)) t0); Then (One (Or (Lit (Num 0)) t0)) Inc; One (Or Input (Lit (Num 0)));
    One (Or n1 t0); One (Or t0 n1); mixedViaFirst; Then mixedViaFirst FilterNum; Then mixedAnswers FilterNum;
    gate; Then FilterNum Inc; Then Self gate; Then Self (Then FilterNum Inc);
    Then (One (Cases s n1 t0)) gate; Then (Cases s (One n1) (One t0)) gate;
    Then (One (Cases s t0 Self)) FilterNum; Cases s (Then (One t0) FilterNum) (Then (One Self) FilterNum);
    Then Self fault; Then (Then Self N) fault; Then Self t0;
    Then (Lit (Num 0)) (Cases s n1 N); Then (Then t0 Each) fault; Then (All (Lit (Num 0))) Each;
    Then (All Input) Each; AssertOne FilterNum;
    Then N fault; LetIn N fault; Then (One N) fault; Then t0 (Then FilterNum fault);
    Or n1 (Then N fault); Then n1 (Or Inc (Then N (TupleCases s Each Each)));
    One (Or Input fault); Then (Lit (Num 0)) (Cases s Input fault); Then t0 (TupleCases s Input fault);
    Then (Then n1 (Cases s n1 N)) fault;
    guardedUse Self; guardedUse Review8Checks.atZero;
    Then Self (Or atZero5 atSucc5); Then (All Self) Each; Then (All (Or Input Self)) Each;
    LetIn Self (Then (Var 0) (Or atZero5 atSucc5)); TupleCases s N (Then (Var 0) (Or atZero5 atSucc5));
    Then (All N) (TupleCases s n1 fault); Then (All n1) (TupleCases s fault (Var 0));
    LetIn Inc (AddVar 0); Then (LetIn Inc (AddVar 0)) (Cases s fault Input);
    LetIn (Lit (Num 0)) (Then (AddVar 0) (Cases s n1 N)) ].
Definition battery := bodies ++ extras.

(* A pool of call implementations. Each contract uses those that meet it
   on the numbers 0..29 (they are uniform, so that is all numbers). *)
Definition onNum (f : nat -> trace) : value -> trace :=
  fun v => match v with Num n => f n | Tup _ => Done end.
Definition calls : list (value -> trace) :=
  [ onNum (fun _ => Done); onNum (fun _ => Cut);
    onNum (fun n => ret (Num n)); onNum (fun n => ret (Num (S n))); onNum (fun _ => ret (Num 0));
    onNum (fun n => match n with 0 => Done | S m => ret (Num m) end);
    onNum (fun n => match n with 0 => ret (Num 3) | S m => Done end);
    onNum (fun n => Give (Num n) (Give (Num (S n)) Done));
    onNum (fun n => Give (Num n) Cut);
    onNum (fun n => items [0;n;5]);
    onNum (fun n => Give (Num 0) (Give (Num 0) (Give (Num 1) Cut)));
    onNum (fun _ => ret (Tup [])); onNum (fun n => ret (Tup [n]));
    onNum (fun n => ret (Tup [n; 0]));
    onNum (fun n => if Nat.even n then ret (Num n) else ret (Tup []));
    onNum (fun n => match n with 0 => ret (Tup []) | S m => ret (Num 0) end);
    onNum (fun n => match n with 0 => ret (Num 1) | S m => ret (Tup [m]) end);
    onNum (fun n => Give (Num n) (Give (Tup [n]) Done));
    onNum (fun n => Give (Tup []) (Give (Num 0) Done));
    onNum (fun n => match n with 0 => Cut | S m => Give (Num m) (Give (Num 0) Done) end) ].
Definition legalOn q (call : value -> trace) :=
  forallb (fun n => meetsb q (call (Num n))) (seq 0 30).
Definition pool q := filter (legalOn q) calls.

Definition valuesOf c : list value :=
  filter (hasCb c) [Num 0; Num 1; Num 2; Num 3; Num 6; Tup []; Tup [0]; Tup [2;0]; Tup [1;2;3]].
Definition classes := [Zero;Pos;NumC;Empty;Cons;TupC;AnyC].
End Battery.

(* The deep partition transformer with shared consumers.
   Same results as Partition.tr true false false (tested below, not
   proved); the consumer of a Then is computed once per atom instead of
   once per use. This is the cost experiment only. *)
Module Shared.
Import Core Sizes Safety StreamBounds Partition.
Import List Bool Arith.
Import ListNotations.
(* A consumer depends on its class only, so it is computed once per atom
   and shared. vm_compute is call by value, so the lets are the sharing. *)
Definition tabulate (g : consumerP) : consumerP :=
  let z := g Zero in let p := g Pos in let e := g Empty in let c := g Cons in
  fun y => match y with Zero => z | Pos => p | Empty => e | Cons => c | other => g other end.
Section OneContract.
Variable q : spec.
Definition split (g : consumerP) : consumerP := fun y => over true y g.
Fixpoint trS e (ctx : list cls) (k : consumerP) {struct e} : consumerP :=
  match e with
  | Input => k
  | Lit v => fun _ => k (classOf v)
  | Fail _ => fun _ => SilentP
  | FilterNum => fun x =>
      match x with
      | AnyC => scaleP optional (k NumC)
      | _ => if isNum x then k x else SilentP
      end
  | Inc => fun x => if isNum x then k Pos else UnprovedP
  | Each => fun x =>
      match x with
      | Empty => SilentP
      | Cons => scaleP (B 1 None) (k NumC)
      | TupC => scaleP many (k NumC)
      | _ => UnprovedP
      end
  | Or a b => let f := trS a ctx k in let g := trS b ctx k in fun x => togetherP (f x) (g x)
  | Then a b => let g := tabulate (trS b ctx k) in trS a ctx (split g)
  | LetIn a b =>
      fun x => let g := tabulate (fun y => trS b (y::ctx) k x) in trS a ctx (split g) x
  | One a => let f := trS a ctx emitP in fun x => feedP false (onceP (f x)) k
  | AssertOne a => let f := trS a ctx emitP in fun x => feedP false (ensureOneP (f x)) k
  | All a => let f := trS a ctx emitP in fun x => feedP false (gatherP (f x)) k
  | Cases _ z p =>
      let fz := trS z ctx k in
      let succ := split (tabulate (trS p ctx k)) NumC in
      fun x =>
      match x with
      | Zero => fz Zero
      | Pos => succ
      | NumC => eitherP (fz Zero) succ
      | _ => UnprovedP
      end
  | Self => fun x => if isNum x then feedP false (StreamP (fine (fst q)) (snd q)) k else UnprovedP
  | Var i => fun _ => match nth_error ctx i with Some y => k y | None => UnprovedP end
  | AddVar i => fun x =>
      match nth_error ctx i with
      | Some y => if isNum x && isNum y then k (addC x y) else UnprovedP
      | None => UnprovedP
      end
  | TupleCases _ z p =>
      let fz := trS z ctx k in
      let cons := split (fun h => split (trS p (h::ctx) k) TupC) NumC in
      fun x =>
      match x with
      | Empty => fz Empty
      | Cons => cons
      | TupC => eitherP (fz Empty) cons
      | _ => UnprovedP
      end
  | ConsVar i => fun x =>
      match nth_error ctx i with
      | Some y => if isTup x && isNum y then k Cons else UnprovedP
      | None => UnprovedP
      end
  end.
End OneContract.
Definition summarizeS q (G : list cls) x e :=
  overCtx true G (fun G' => over true x (trS q e G' emitP)).
Definition proofS q e := certifiesP (summarizeS q [] NumC e) (fst q) (snd q).
End Shared.

(* Experiment 2. Ordered words of classes with an ending, as a FIRST-ORDER interface.

   A type is a table: for each class of each local and each ATOMIC input
   class, either None (the expression is outside the finite fragment) or
   a finite set of words. A word is the ordered list of answer classes
   together with its ending: EDone, ECut or EWrong.

   Choices made here:
   - Letters are the classes of module Partition. A letter may be a join
     (NumC from a call): the next stage is then the union over its atoms.
   - Three endings, not two. A fault is a word ending EWrong, so that One
     can discard a fault it never demands (One (Or Input fault)). Safety
     is the claim that no word ends EWrong.
   - Or. A word of the left operand that does not end EDone is final.
     Only done words continue into the right operand. If no left word is
     done, the right operand is not consulted at all.
   - Then is substitution of the per-class languages of the right operand
     for the letters of the left words, with the same rule for endings.
   - Self reads a DECLARED finite language. `wordsOf q` derives one from a
     count contract with a finite upper bound.
   - Each on Cons and Self under an unbounded contract are outside the
     fragment (None). Languages are finite sets, kept duplicate-free. *)
Module Words.
Import Core Sizes Safety StreamBounds Partition.
Import List Bool Arith.
Import ListNotations.
Inductive ending := EDone | ECut | EWrong.
Scheme Equality for ending.
Definition word := (list cls * ending)%type.
Definition lang := list word.
Definition res := option lang.
Definition isDone (w : word) := ending_beq (snd w) EDone.

Fixpoint letters_beq (a b : list cls) :=
  match a,b with
  | [],[] => true
  | x::r, y::t => cls_beq x y && letters_beq r t
  | _,_ => false
  end.
Definition word_beq (a b : word) := letters_beq (fst a) (fst b) && ending_beq (snd a) (snd b).
Definition mem (w : word) (l : lang) := existsb (word_beq w) l.
Definition add (w : word) (l : lang) := if mem w l then l else l ++ [w].
Definition union (a b : lang) : lang := fold_left (fun acc w => add w acc) b a.
Definition dedupe (a : lang) : lang := union [] a.
Definition subset (a b : lang) := forallb (fun w => mem w b) a.
Definition sameLang (a b : res) :=
  match a,b with
  | None,None => true
  | Some x,Some y => subset x y && subset y x
  | _,_ => false
  end.
Definition unionR (a b : res) : res :=
  match a,b with Some x,Some y => Some (union x y) | _,_ => None end.
Fixpoint unions (rs : list res) : res :=
  match rs with [] => Some ([] : lang) | r :: rest => unionR r (unions rest) end.

(* Ordered sequencing. `next` is consulted only if some word of `first`
   ends EDone. *)
Definition seqL (first : lang) (next : res) : res :=
  if forallb (fun w : word => negb (isDone w)) first then Some first
  else match next with
       | None => None
       | Some b => Some (dedupe (flat_map (fun w : word =>
           if isDone w then map (fun v : word => (fst w ++ fst v, snd v)) b else [w]) first))
       end.
Definition seqR (first next : res) : res :=
  match first with None => None | Some a => seqL a next end.
Definition atLetter (k : cls -> res) (l : cls) : res := unions (map k (atoms l)).
(* The producer's own ending replaces EDone after all its answers. *)
Definition substWord (k : cls -> res) (w : word) : res :=
  let body := fold_left (fun acc l => seqR acc (atLetter k l)) (fst w) (Some [([],EDone)]) in
  option_map (fun ws : lang => dedupe (map (fun v : word =>
    if isDone v then (fst v, snd w) else v) ws)) body.
Definition substL (a : res) (k : cls -> res) : res :=
  match a with None => None | Some ws => unions (map (substWord k) ws) end.

Definition firstL (a : res) : res :=
  option_map (fun ws : lang => dedupe (map (fun w : word =>
    match fst w with l :: _ => ([l],EDone) | [] => w end) ws)) a.
(* collect faults at the first answer that is not a number, whatever
   follows. A letter that may or may not be a number gives both words. *)
Definition allWord (w : word) : lang :=
  let normal : word :=
    match snd w with
    | EDone => ([match fst w with [] => Empty | _ => Cons end],EDone)
    | other => ([],other)
    end in
  if forallb isNum (fst w) then [normal]
  else if existsb isTup (fst w) then [([],EWrong)]
  else [normal; ([],EWrong)].
Definition allL (a : res) : res := option_map (fun ws : lang => dedupe (flat_map allWord ws)) a.
Definition assertWord (w : word) : word :=
  match fst w, snd w with
  | [_],EDone => w
  | [],ECut | [_],ECut => ([],ECut)
  | _,_ => ([],EWrong)
  end.
Definition assertL (a : res) : res := option_map (fun ws : lang => dedupe (map assertWord ws)) a.

(* A type and its combinators. Every constructor of the language is one
   function on types. *)
Definition ty := list cls -> cls -> res.
Definition unit (c : cls) : res := Some [([c],EDone)].
Definition silent : res := Some [([],EDone)].
Definition wrong : res := Some [([],EWrong)].
Definition orT (a b : ty) : ty := fun G x => seqR (a G x) (b G x).
Definition thenT (a b : ty) : ty := fun G x => substL (a G x) (fun l => b G l).
Definition letT (a b : ty) : ty := fun G x => substL (a G x) (fun l => b (l :: G) x).
Definition oneT (a : ty) : ty := fun G x => firstL (a G x).
Definition allT (a : ty) : ty := fun G x => allL (a G x).
Definition assertT (a : ty) : ty := fun G x => assertL (a G x).
Definition casesT (z p : ty) : ty := fun G x =>
  match x with
  | Zero => z G Zero
  | Pos => atLetter (p G) NumC
  | _ => wrong
  end.
Definition tupleCasesT (z p : ty) : ty := fun G x =>
  match x with
  | Empty => z G Empty
  | Cons => unions (map (fun h => atLetter (p (h :: G)) TupC) (atoms NumC))
  | _ => wrong
  end.

Section Types.
Variable self : res.          (* the declared language of a call *)
Fixpoint typeOf e : ty :=
  match e with
  | Input => fun _ x => unit x
  | Lit v => fun _ _ => unit (classOf v)
  | Fail _ => fun _ _ => silent
  | FilterNum => fun _ x => if isNum x then unit x else silent
  | Inc => fun _ x => if isNum x then unit Pos else wrong
  | Each => fun _ x => match x with Empty => silent | Cons => None | _ => wrong end
  | Or a b => orT (typeOf a) (typeOf b)
  | Then a b => thenT (typeOf a) (typeOf b)
  | LetIn a b => letT (typeOf a) (typeOf b)
  | One a => oneT (typeOf a)
  | All a => allT (typeOf a)
  | AssertOne a => assertT (typeOf a)
  | Cases _ z p => casesT (typeOf z) (typeOf p)
  | TupleCases _ z p => tupleCasesT (typeOf z) (typeOf p)
  | Self => fun _ x => if isNum x then self else None   (* a contract covers numbers only *)
  | Var i => fun G _ => match nth_error G i with Some y => atLetter unit y | None => wrong end
  | AddVar i => fun G x =>
      match nth_error G i with
      | Some y => if isNum x && isNum y then unit (addC x y) else wrong
      | None => wrong
      end
  | ConsVar i => fun G x =>
      match nth_error G i with
      | Some y => if isTup x && isNum y then unit Cons else wrong
      | None => wrong
      end
  end.

(* The type of a compound is a function of the types of its parts. *)
Lemma compositional a b t :
  typeOf (Or a b) = orT (typeOf a) (typeOf b) /\
  typeOf (Then a b) = thenT (typeOf a) (typeOf b) /\
  typeOf (LetIn a b) = letT (typeOf a) (typeOf b) /\
  typeOf (One a) = oneT (typeOf a) /\
  typeOf (All a) = allT (typeOf a) /\
  typeOf (AssertOne a) = assertT (typeOf a) /\
  typeOf (Cases t a b) = casesT (typeOf a) (typeOf b) /\
  typeOf (TupleCases t a b) = tupleCasesT (typeOf a) (typeOf b).
Proof. repeat split. Qed.
End Types.

(* A count contract with a finite upper bound, as a declared language:
   every length within the bounds ending EDone, every length up to the
   upper bound ending ECut, no fault. *)
Definition wordsOf (q : spec) : res :=
  match hi (snd q) with
  | None => None
  | Some m =>
      let l := fine (fst q) in
      Some (map (fun n => (repeat l n, EDone)) (seq (lo (snd q)) (S m - lo (snd q))) ++
            map (fun n => (repeat l n, ECut)) (seq 0 (S m)))
  end.
(* The type at a possibly joined input class, with atomic locals. *)
Definition wordsAt self G x e : res := atLetter (typeOf self e G) x.

(* Reading a count claim off a word type. *)
Definition certifiesW (a : res) (claim : spec) :=
  match a with
  | None => false
  | Some ws => forallb (fun w : word =>
      negb (ending_beq (snd w) EWrong) &&
      forallb (fun l => subtype (coarse l) (fst claim)) (fst w) &&
      (negb (isDone w) || (lo (snd claim) <=? List.length (fst w))) &&
      match hi (snd claim) with Some m => List.length (fst w) <=? m | None => true end) ws
  end.

(* Does a concrete trace belong to a word type? Used for testing only. *)
Fixpoint answersOf s := match s with Give v r => v :: answersOf r | _ => [] end.
Fixpoint endOf s := match s with Give _ r => endOf r | Done => EDone | Cut => ECut | Wrong => EWrong end.
Fixpoint lettersFit (ls : list cls) (vs : list value) :=
  match ls,vs with
  | [],[] => true
  | l::r, v::t => hasCb l v && lettersFit r t
  | _,_ => false
  end.
Definition inType (a : res) s :=
  match a with
  | None => true
  | Some ws =>
      existsb (fun w : word => ending_beq (snd w) (endOf s) && lettersFit (fst w) (answersOf s)) ws
  end.
End Words.

(* Soundness TESTS for the partition prototype (no proof).
   Every summary the prototype computes is compared with the evaluator's
   trace, for every legal call of the pool and every test value. *)
Module PSound.
Import Core Safety StreamBounds Review12Checks Review15Checks Partition Battery.
Import List Arith Bool.
Import ListNotations.
(* Closed terms: 175 expressions, 11 contracts, 7 input classes. *)
Definition soundAt (root deep skip : bool) (qp : spec * list (value -> trace)) e c :=
  let p := summarize root deep skip (fst qp) [] c e in
  forallb (fun call => forallb (fun x => describesb p (evalIn call [] e x)) (valuesOf c)) (snd qp).
Definition violations root deep skip es :=
  let pools := map (fun q => (q, pool q)) QX in
  flat_map (fun e => flat_map (fun qp => flat_map (fun c =>
     if soundAt root deep skip qp e c then [] else [(e,fst qp,c)]) classes) pools) es.
Example pool_sizes : map (fun q => List.length (pool q)) QX = [14; 5; 8; 12; 9; 20; 4; 2; 11; 5; 6].
Proof. vm_compute. reflexivity. Qed.
Example battery_sound :
  List.length battery = 175 /\
  violations true true false battery = [] /\     (* the prototype *)
  violations true false false battery = [] /\    (* split at the root only *)
  violations false false false battery = [] /\   (* refined primitives, no split *)
  violations true true true battery = [].        (* with the zero-stream rule *)
Proof. vm_compute. repeat split. Qed.

(* Generated family with one local: every expression with one operator
   over 13 leaves (884), and with two operators where one operand of a
   binary operator is a leaf (all2). *)
Definition leaves : list expr :=
  [Input; Lit (Num 0); Lit (Num 2); Lit (Tup []); Lit (Tup [1]); N; FilterNum; Inc; Each; Self;
   Var 0; AddVar 0; ConsVar 0].
Definition unary := [One; All; AssertOne].
Definition binary := [Or; Then; LetIn; Cases s; TupleCases s].
Definition level1 :=
  flat_map (fun u => map u leaves) unary ++
  flat_map (fun b => flat_map (fun x => map (b x) leaves) leaves) binary.
Definition all2 (P : expr -> bool) :=
  forallb (fun u => forallb (fun x => P (u x)) level1) unary &&
  forallb (fun b => forallb (fun x => forallb (fun l => P (b x l) && P (b l x)) leaves) level1) binary.
Definition QG : list spec := [(Any,optional);(Number,single);(Number,many);(Any,many);(Number,zero);(Tuple,single)].
Definition soundG (root deep skip : bool) (qp : spec * list (value -> trace)) e g c :=
  let p := summarize root deep skip (fst qp) [g] c e in
  forallb (fun call => forallb (fun l => forallb (fun x =>
     describesb p (evalIn call [l] e x)) (valuesOf c)) (valuesOf g)) (snd qp).
Definition okE root deep skip pools gs cs e :=
  forallb (fun qp => forallb (fun g => forallb (fun c => soundG root deep skip qp e g c) cs) gs) pools.
Definition count (P : expr -> bool) es := fold_left (fun n e => if P e then S n else n) es 0.
Definition informativeE e := negb (forallb (fun q => forallb (fun g => forallb (fun c =>
     match summarize true true false q [g] c e with UnprovedP => true | _ => false end) classes) classes) QG).
Example generated_sound :
  List.length level1 = 884 /\ count informativeE level1 = 821 /\
  (let ps := map (fun q => (q, pool q)) QG in
   forallb (okE true true false ps classes classes) (leaves ++ level1) &&
   forallb (okE true true true ps classes classes) (leaves ++ level1) &&
   forallb (okE true false false ps classes classes) (leaves ++ level1) &&
   forallb (okE false false false ps classes classes) (leaves ++ level1)) = true.
Proof. vm_compute. repeat split. Qed.
End PSound.

(* Laws, monotonicity and no-worse TESTS for the partition prototype (instances, no proof). *)
Module PLaws.
Import Core Erasure Sizes Symbolic Safety StreamBounds ContractCheck ContractLaws PathLaws Discipline ValueSubstitution EffectOrder Principal Composition DisciplineLaws DisciplineChecks Review8Checks Review9Checks Review11Checks Review12Checks Review13Checks Review14Checks Review15Checks Partition Battery PSound Shared.
Import List Arith Bool.
Import ListNotations.
Definition bounds_beq a b :=
  (lo a =? lo b) && match hi a, hi b with
                    | Some x, Some y => x =? y | None, None => true | _,_ => false end.
Definition sum_beq p r :=
  match p,r with
  | UnprovedP,UnprovedP | SilentP,SilentP => true
  | StreamP c a, StreamP d b => cls_beq c d && bounds_beq a b
  | _,_ => false
  end.
Definition preciseP p r :=
  match r with
  | UnprovedP => true
  | SilentP => match p with SilentP => true | _ => false end
  | StreamP c b =>
      match p with
      | UnprovedP => false
      | SilentP => subcount zero b
      | StreamP d a => subC d c && subcount a b
      end
  end.
Definition atomsAll := [Zero;Pos;Empty;Cons].
Definition small : list expr :=
  [Input; Lit (Num 0); Lit (Num 2); Lit (Tup []); Lit (Tup [1]); N; FilterNum; Inc; Each; Self;
   Var 0; AddVar 0; ConsVar 0; Or n1 t0; Cases s n1 N; Then Self FilterNum; One Self;
   TupleCases s Input (Var 0); All Self].
Definition closedSmall := filter (fun e =>
  match e with Var _ | AddVar _ | ConsVar _ | TupleCases _ _ _ => false | _ => true end) small.
Definition Q3 : list spec := [(Any,optional);(Number,many);(Number,zero)].
(* Consumers of the kind the deep transformer builds: emit, or a split continuation. *)
Definition cont q b : consumerP := fun y => over true y (fun y' => tr true false q b [Pos] y' emitP).
Definition conts q := [emitP; cont q FilterNum; cont q (Cases s n1 fault); cont q (Or Input Inc)].
Definition sameAt q a b g x k := sum_beq (tr true false q a [g] x k) (tr true false q b [g] x k).
Definition sameAtoms a b :=
  forallb (fun q => forallb (fun g => forallb (fun x => forallb (fun k => sameAt q a b g x k) (conts q))
    atomsAll) atomsAll) Q3.
Definition sameRoot a b :=
  forallb (fun q => forallb (fun g => forallb (fun x =>
    sum_beq (summarize true true false q [g] x a) (summarize true true false q [g] x b)) classes) classes) Q3.
Definition holds1 (same : expr -> expr -> bool) (l r : expr -> expr) := forallb (fun a => same (l a) (r a)) small.
Definition holds2 (same : expr -> expr -> bool) (l r : expr -> expr -> expr) :=
  forallb (fun a => forallb (fun b => same (l a b) (r a b)) small) small.
Definition holds3 (same : expr -> expr -> bool) (l r : expr -> expr -> expr -> expr) :=
  forallb (fun a => forallb (fun b => forallb (fun c => same (l a b c) (r a b c)) small) small) small.
Definition lits := [Num 0; Num 3; Tup []; Tup [2]].
Definition sixteen same :=
  [ holds1 same (fun a => Then Input a) (fun a => a);
    holds1 same (fun a => Then a Input) (fun a => a);
    holds1 same (fun a => Or a N) (fun a => a);
    holds1 same (fun a => Or N a) (fun a => a);
    holds1 same (fun a => LetIn a (Var 0)) (fun a => a);
    holds1 same (fun a => Then N a) (fun a => N);
    holds3 same (fun a b c => Or (Or a b) c) (fun a b c => Or a (Or b c));
    holds3 same (fun a b c => Then (Then a b) c) (fun a b c => Then a (Then b c));
    holds3 same (fun a b c => Then (Or a b) c) (fun a b c => Or (Then a c) (Then b c));
    holds1 same (fun a => One (One a)) (fun a => One a);
    holds1 same (fun a => One (Or a a)) (fun a => One a);
    holds1 same (fun a => AssertOne (AssertOne a)) (fun a => AssertOne a);
    holds1 same (fun a => One (AssertOne a)) (fun a => AssertOne a);
    forallb (fun v => holds1 same (fun a => LetIn (Lit v) a) (fun a => substValues (replace v) a)) lits;
    holds3 same (fun a b c => LetIn (Or a b) c) (fun a b c => Or (LetIn a c) (LetIn b c));
    holds1 same (fun a => LetIn N a) (fun a => N) ].
Definition others same :=
  [ holds2 same Or (fun a b => Or b a);
    same (One Input) Input;
    forallb (fun v => same (One (Lit v)) (Lit v) && same (AssertOne (Lit v)) (Lit v)) lits;
    holds3 same (fun a b c => Then (Cases s a b) c) (fun a b c => Cases s (Then a c) (Then b c));
    same (Then Inc FilterNum) Inc; same (Then FilterNum FilterNum) FilterNum; same (One N) N ].
(* The class-(ii) rewrites of REVIEW-15 finding 3, as transformer equalities. *)
Definition classTwo same :=
  [ holds2 same (fun a b => Or (Cases s a N) (Cases s N b)) (fun a b => Cases s a b);
    holds2 same (fun a b => Or (Cases s a b) (Cases s b a)) (fun a b => Cases s (Or a b) (Or b a));
    forallb (fun v => holds1 same (fun b => One (Or (Lit v) b)) (fun _ => Lit v)) lits;
    forallb (fun b => same (LetIn FilterNum b) (Then FilterNum b)) closedSmall;
    holds2 same (fun a b => One (Cases s a b)) (fun a b => Cases s (One a) (One b)) ].

Definition allTrue := forallb (fun b : bool => b).
(* At atomic inputs and locals, under consumers of the kind the deep
   transformer builds, and at every class after the root split. *)
Example sixteen_hold :
  allTrue (sixteen sameAtoms) = true /\ allTrue (sixteen sameRoot) = true /\
  allTrue (others sameAtoms) = true /\ allTrue (others sameRoot) = true.
Proof. vm_compute. repeat split. Qed.
(* Finding 3 as transformer equalities: the two case/choice schemas, the
   guard and One/Cases now hold on these instances; first-literal does not. *)
Example class_two :
  classTwo sameAtoms = [true; true; false; true; true] /\
  classTwo sameRoot = [true; true; false; true; true].
Proof. vm_compute. split; reflexivity. Qed.

(* The unit laws are NOT equalities for every input class and consumer,
   as sameStream states them today. They hold at atoms under split
   consumers. Left: a consumer that is worse at a join than at its atoms.
   Right: a joined input, which Then splits and a bare expression does not. *)
Definition rawK : consumerP := fun c => match c with NumC => UnprovedP | _ => emitP c end.
Example unit_laws_restricted :
  tr true false oneNum (Then Self Input) [] Zero rawK = StreamP NumC single /\
  tr true false oneNum Self [] Zero rawK = UnprovedP /\
  tr true false oneNum (Then Input (Or atZero5 atSucc5)) [] NumC emitP = StreamP Pos single /\
  tr true false oneNum (Or atZero5 atSucc5) [] NumC emitP = StreamP Pos (B 0 (Some 2)).
Proof. vm_compute. repeat split. Qed.

(* Monotone in the classes of input and local (after the root split), and
   in the consumer at atoms, on the battery and the generated family. *)
Definition monoE e :=
  forallb (fun q => forallb (fun g => forallb (fun g' => forallb (fun x => forallb (fun x' =>
    implb (subC g g' && subC x x')
      (preciseP (summarize true true false q [g] x e) (summarize true true false q [g'] x' e)))
    classes) classes) classes) classes) Q3.
Definition kpairs : list (consumerP * consumerP) :=
  [(emitP, fun c => StreamP AnyC many); (emitP, fun c => StreamP c optional);
   ((fun _ => SilentP), fun c => StreamP c optional); (emitP, fun _ => UnprovedP);
   ((fun c => StreamP c (B 2 (Some 2))), fun c => StreamP (joinC c Zero) (B 1 (Some 3)))].
Definition monoK e :=
  forallb (fun q => forallb (fun g => forallb (fun x => forallb (fun kk =>
    preciseP (tr true false q e [g] x (fst kk)) (tr true false q e [g] x (snd kk)))
    kpairs) atomsAll) atomsAll) Q3.
Example monotone_on_samples :
  forallb monoE battery = true /\ forallb monoE (leaves ++ level1) = true /\
  forallb monoK battery = true /\ forallb monoK (leaves ++ level1) = true.
Proof. vm_compute. repeat split. Qed.

(* Never worse than the current analysis: whatever StreamBounds.transfer
   concludes at old shapes, the prototype certifies at the same classes. *)
Definition noWorse old new :=
  match old with
  | Unproved => true
  | Silent => match new with SilentP => true | _ => false end
  | Stream t b => certifiesP new t b
  end.
Definition shapes := [Number;Tuple;Any].
Definition worseE (root deep : bool) qs e :=
  negb (forallb (fun q => forallb (fun g => forallb (fun x =>
    noWorse (transfer q e [g] x emit) (summarize root deep false q [fine g] (fine x) e)) shapes) shapes) qs).
Example never_worse :
  count (worseE true true QX) battery = 0 /\ count (worseE true true QX) (leaves ++ level1) = 0 /\
  count (worseE true false QX) battery = 0 /\ count (worseE true false QX) (leaves ++ level1) = 0 /\
  count (worseE false false QX) battery = 0 /\ count (worseE false false QX) (leaves ++ level1) = 0 /\
  all2 (fun e => negb (worseE true true Q3 e)) = true.
Proof. vm_compute. repeat split. Qed.

(* Sharing consumers changes no summary (cost experiment, module Shared). *)
Definition sameShared e := forallb (fun q => forallb (fun g => forallb (fun x =>
  sum_beq (summarizeS q [g] x e) (summarize true true false q [g] x e)) classes) classes) Q3.
Example shared_same : forallb sameShared battery = true /\ forallb sameShared (leaves ++ level1) = true.
Proof. vm_compute. split; reflexivity. Qed.
End PLaws.

(* Soundness TESTS for the words prototype (no proof), and its
   count claims beside the partition prototype's. *)
Module WSound.
Import Core Sizes Safety StreamBounds DisciplineChecks Review12Checks Review15Checks Partition Battery PSound Words.
Import List Arith Bool.
Import ListNotations.
Definition QW : list spec :=
  [(Any,optional);(Number,single);(Number,optional);(Number,zero);(Tuple,single);(Number,B 2 (Some 3))].
Definition four := [Zero;Pos;Empty;Cons].
(* The concrete trace of every run must be a word of the type at the
   classes of the actual local and input. *)
Definition soundW (qp : spec * list (value -> trace)) e g c :=
  let self := wordsOf (fst qp) in
  forallb (fun call => forallb (fun l => forallb (fun x =>
     inType (wordsAt self [classOf l] (classOf x) e) (evalIn call [l] e x)) (valuesOf c)) (valuesOf g)) (snd qp).
Definition okW pools e := forallb (fun qp => forallb (fun g => forallb (fun c => soundW qp e g c) four) four) pools.
Definition inFragment e := existsb (fun q => existsb (fun c =>
  match wordsAt (wordsOf q) [Pos] c e with Some _ => true | None => false end) four) QW.
Definition proofW q e := certifiesW (wordsAt (wordsOf q) [] NumC e) q.
Definition wordCounts q es :=
  (count (proofW q) es, count (proofP q) es,
   count (fun e => proofW q e && negb (proofP q e)) es,
   count (fun e => proofP q e && negb (proofW q e)) es).
(* Level one under six contracts. The battery under the five contracts
   with upper bound at most one: under (Number, 2..3) three chained calls
   already give 148 words and the naive sets get slow. *)
Example words_sound :
  count inFragment battery = 174 /\ count inFragment level1 = 881 /\
  (let ps := map (fun q => (q, pool q)) QW in forallb (okW ps) (leaves ++ level1)) = true /\
  (let ps := map (fun q => (q, pool q)) (firstn 5 QW) in forallb (okW ps) battery) = true.
Proof. vm_compute. repeat split. Qed.
(* (words, partition, words only, partition only) certified per contract *)
Example words_against_counts :
  map (fun q => wordCounts q battery) QW =
    [(83,82,4,3); (89,88,6,5); (111,110,6,5); (58,58,5,5); (12,13,1,2); (24,28,0,4)].
Proof. vm_compute. reflexivity. Qed.
End WSound.

(* The results the review cites. *)
Module Results.
Import Core Erasure Sizes Relational Symbolic Safety StreamBounds ContractCheck ContractLaws PathLaws Discipline ValueSubstitution EffectOrder Principal Composition DisciplineLaws DisciplineChecks Review8Checks Review9Checks Review11Checks Review12Checks Review13Checks Review14Checks Review15Checks Review15Further Balanced Partition Battery Shared Words PSound PLaws WSound.
Import List Arith Bool Lia.
Import ListNotations.
(* ================= A. Audit of VERSE-CONSTRAINTS.md ================= *)

(* order_required is stated for an abstract `accept`. Its hypotheses are
   weaker than the prose (commutativity directly under One only; soundness
   at input 0 under the stopped call only), so it applies to any sound
   discipline. Instance: the current one, at every contract. *)
Theorem order_required_applies q :
  ~ Typed q [] Number (One (Or Review15Further.n Review15Further.t)) (Number,single).
Proof.
  apply (order_required (fun e => Typed q [] Number e (Number,single))).
  - intros a b. exact (order_erased q a b One (underOne _ here) [] Number (Number,single)).
  - intros e T.
    exact (typing_sound q _ _ _ _ T stop (stop_legal q) [] (Num 0) (Forall2_nil _) I).
Qed.

(* correlation_clash shows the runs at input 0 only. The prose ("exactly
   one" against "zero or two") is about every input; it holds. *)
Theorem correlation_every_input call env x : has Number x ->
  evalIn call env (Or Review15Further.atZero atSucc) x = ret (Num 5) /\
  (evalIn call env (Or Review15Further.atZero Review15Further.atZero) x = Done \/
   evalIn call env (Or Review15Further.atZero Review15Further.atZero) x = items [5;5]).
Proof. destruct x as [[|n]|xs]; simpl; intuition. Qed.

(* Test 3's bodies exist in the model: A is guardedUse Self and B is
   guardedUse atZero, under s = zero or one answer of either shape. A is
   safe and B is not; the current discipline and the partition prototype
   accept neither; the frozen checker proves A and refutes B. *)
Theorem test3_in_model :
  universal (guardedUse Self) /\ ~ universal (guardedUse Review8Checks.atZero) /\
  checkClaim s [] Number (guardedUse Self) s = false /\
  proofP s (guardedUse Self) = false /\ proofP s (guardedUse Review8Checks.atZero) = false /\
  checkContract s (guardedUse Self) = Some true /\
  checkContract s (guardedUse Review8Checks.atZero) = Some false.
Proof.
  split; [exact repeated_safe|]. split; [exact changed_unsafe|]. vm_compute. repeat split.
Qed.

(* The balanced example is typed today at its declared contract. Checking
   against a declared contract never needs the exact (non-regular) set. *)
Example balanced_typed :
  checkClaim (Any,many) [] Number balanced (Any,many) = true /\ proofP (Any,many) balanced = true.
Proof. vm_compute. split; reflexivity. Qed.

(* "361 of the 440": confirmed, with the prototype's counts beside it. *)
Definition isTrue (o : option bool) := match o with Some true => true | _ => false end.
Definition pairs := flat_map (fun e => map (fun q => (e,q)) QS) bodies.
Definition tally (f : expr -> spec -> bool) :=
  List.length (filter (fun t => f (fst t) (snd t)) pairs).
Definition frozen e q := isTrue (checkContract q e).
Example recovered_counts :
  List.length pairs = 868 /\
  tally frozen = 440 /\
  tally (fun e q => frozen e q && streamProof q e) = 361 /\   (* current analysis *)
  tally (fun e q => frozen e q && noSplit q e) = 404 /\       (* refined primitives, no split *)
  tally (fun e q => frozen e q && rootOnly q e) = 412 /\      (* split at the root only *)
  tally (fun e q => frozen e q && proofP q e) = 414 /\        (* the prototype *)
  tally (fun e q => frozen e q && proofSkip q e) = 414 /\
  tally (fun e q => streamProof q e) = 361 /\
  tally (fun e q => proofP q e) = 438 /\
  (* 24 pairs beyond the frozen checker; it refutes none of them *)
  tally (fun e q => proofP q e && negb (frozen e q)) = 24 /\
  tally (fun e q => proofP q e && match checkContract q e with Some false => true | _ => false end) = 0 /\
  (* nothing the current analysis proves is lost *)
  tally (fun e q => streamProof q e && negb (proofP q e)) = 0.
Proof. vm_compute. repeat split. Qed.

(* The 33 lost bodies, by position in R16Bodies.bodies. *)
Definition indexed := combine (seq 0 124) bodies.
Definition lostAt e q := frozen e q && negb (streamProof q e).
Definition idx (P : expr -> bool) := map fst (filter (fun ie => P (snd ie)) indexed).
Example lost_bodies :
  idx (fun e => existsb (lostAt e) QS) =
    [1;3;5;6;7;8;21;23;27;28;29;30;31;37;41;43;45;54;60;82;85;86;88;90;98;103;111;113;117;118;120;121;122] /\
  (* every lost pair back *)
  idx (fun e => existsb (lostAt e) QS && forallb (fun q => implb (lostAt e q) (proofP q e)) QS) =
    [23;28;29;30;31;37;45;60;85;103;111;113;117;118;122] /\
  (* some lost pairs back *)
  idx (fun e => existsb (fun q => lostAt e q && proofP q e) QS &&
                existsb (fun q => lostAt e q && negb (proofP q e)) QS) = [21;54] /\
  (* none back *)
  idx (fun e => existsb (lostAt e) QS && negb (existsb (fun q => lostAt e q && proofP q e) QS)) =
    [1;3;5;6;7;8;27;41;43;82;86;88;90;98;120;121] /\
  nth 43 bodies Self = hiddenFault.
Proof. vm_compute. repeat split. Qed.

(* ================= B. Experiment 1: the partition prototype ================= *)

Definition anyMany := (Any, many).
Definition qz := (Number, zero).
Definition old q G x e c := checkClaim q G x e c.
Definition new q G x e c := checkP q (map fine G) (fine x) e c.
Definition withSkip q G x e c := claimP true true true q (map fine G) (fine x) e c.

(* REVIEW-15 finding 3, row by row: (current, prototype). *)
Example finding3 :
  (* Or of Cases against Cases of Or, and the tuple analogue: fixed *)
  (old oneNum [] Number (Or atZero5 atSucc5) oneNum, new oneNum [] Number (Or atZero5 atSucc5) oneNum) = (false,true) /\
  (old oneNum [] Tuple (Or (TupleCases s five N) (TupleCases s N five)) oneNum,
   new oneNum [] Tuple (Or (TupleCases s five N) (TupleCases s N five)) oneNum) = (false,true) /\
  (* One (Or (Lit v) b) against Lit v: NOT fixed (order) *)
  new oneNum [] Number (One (Or (Lit (Num 0)) t0)) oneNum = false /\
  new oneNum [] Number (Then (One (Or (Lit (Num 0)) t0)) Inc) oneNum = false /\
  new oneNum [] Tuple (One (Or Input (Lit (Num 0)))) (Tuple,single) = false /\
  (* LetIn FilterNum b against Then FilterNum b: fixed *)
  (old anyMany [] Number (Then Self gate) (Any,many), new anyMany [] Number (Then Self gate) (Any,many)) = (false,true) /\
  (old anyMany [Any] Number (Then (Var 0) (LetIn FilterNum Input)) (Number,optional),
   new anyMany [Any] Number (Then (Var 0) (LetIn FilterNum Input)) (Number,optional)) = (false,true) /\
  (* One (Cases a b) against Cases (One a) (One b): fixed, with and without a zero contract *)
  (old qz [] Number (Then (One (Cases s t0 Self)) FilterNum) (Number,zero),
   new qz [] Number (Then (One (Cases s t0 Self)) FilterNum) (Number,zero)) = (false,true) /\
  (old oneNum [] Number leftOne (Number,optional), new oneNum [] Number leftOne (Number,optional)) = (false,true) /\
  (* literal zero into Cases; empty tuple into Each: fixed *)
  (old oneNum [] Number (Then (Lit (Num 0)) (Cases s n1 N)) oneNum,
   new oneNum [] Number (Then (Lit (Num 0)) (Cases s n1 N)) oneNum) = (false,true) /\
  (old oneNum [] Number (Then (Then t0 Each) fault) (Number,zero),
   new oneNum [] Number (Then (Then t0 Each) fault) (Number,zero)) = (false,true) /\
  (* tuple length beyond empty/nonempty: NOT fixed *)
  new oneNum [] Number (Then (All (Lit (Num 0))) Each) oneNum = false /\
  new oneNum [] Number (Then (All Input) Each) oneNum = false /\
  summaryOf oneNum [] NumC (Then (All Input) Each) = StreamP NumC (B 1 None).
Proof. vm_compute. repeat split. Qed.

(* The note's three tests. *)
Example three_tests :
  (* 1. order: both orders get the same joined summary *)
  summaryOf oneNum [] NumC (One (Or n1 t0)) = StreamP AnyC single /\
  summaryOf oneNum [] NumC (One (Or t0 n1)) = StreamP AnyC single /\
  (* 2. correlation on the same input: separated *)
  summaryOf oneNum [] NumC (Or atZero5 atSucc5) = StreamP Pos single /\
  summaryOf oneNum [] NumC (Or atZero5 atZero5) = StreamP Pos (B 0 (Some 2)) /\
  (* 3. identity across calls: neither body is accepted *)
  summaryOf s [] NumC (guardedUse Self) = UnprovedP /\
  summaryOf s [] NumC (guardedUse Review8Checks.atZero) = UnprovedP.
Proof. vm_compute. repeat split. Qed.

(* The correlation fix is one case deep. One predecessor down, the same
   rewrite separates again: the partition is not closed under predecessor. *)
Definition nestedSplit := Or (Cases s N atZero5) (Cases s N atSucc5).
Definition nestedPlain := Cases s N (Or atZero5 atSucc5).
Lemma nested_runs : runsSame nestedSplit nestedPlain.
Proof. intros call env [[|[|n]]|xs]; reflexivity. Qed.
Example nested_gap :
  proofP capOne nestedSplit = false /\ proofP capOne nestedPlain = true /\
  summaryOf capOne [] NumC nestedSplit = StreamP Pos (B 0 (Some 2)) /\
  streamProof capOne nestedSplit = false /\ streamProof capOne nestedPlain = false /\
  checkContract capOne nestedSplit = Some true /\ checkContract capOne nestedPlain = Some true.
Proof. vm_compute. repeat split. Qed.

(* Undemanded code. *)
Example dead_code :
  (* the six lenient rows stay accepted *)
  forallb (fun e => new oneNum [] Number e (Number,zero))
    [Then N fault; LetIn N fault; Then (One N) fault; Then t0 (Then FilterNum fault)] = true /\
  new oneNum [] Number (Or n1 (Then N fault)) oneNum = true /\
  new oneNum [] Number (Then n1 (Or Inc (Then N (TupleCases s Each Each)))) oneNum = true /\
  (* strict rows: four of five now accepted, by class alone *)
  map (fun e => (old oneNum [] Number e (Any,many), new oneNum [] Number e (Any,many)))
    [One (Or Input fault); Then (Lit (Num 0)) (Cases s Input fault); Then t0 (TupleCases s Input fault);
     Then (Then t0 Each) fault; Then (Then n1 (Cases s n1 N)) fault]
  = [(false,false); (false,true); (false,true); (false,true); (false,true)] /\
  (* zero_stream: unchanged by the partition; one extra rule settles it *)
  map (fun e => (old qz [] Number e (Number,zero), new qz [] Number e (Number,zero), withSkip qz [] Number e (Number,zero)))
    [Then Self fault; Then (Then Self N) fault; Self; Then Self t0]
  = [(false,false,true); (true,true,true); (true,true,true); (false,false,true)].
Proof. vm_compute. repeat split. Qed.

(* A stream with upper bound zero and Silent describe the same traces, so
   skipping the consumer of the former (the `skip` variant) is not a new
   semantic position. *)
Lemma zero_is_silent t s : good t zero s <-> (s = Done \/ s = Cut).
Proof.
  split.
  - destruct s; simpl; intros [S [_ C]]; auto; [contradiction | simpl in C; lia].
  - intros [-> | ->]; unfold good, counted, zero; simpl; repeat split; auto.
Qed.

(* Splitting must happen wherever a value enters, not only at the root. *)
Example root_split_insufficient :
  rootOnly qm (afterCall splitFive) = false /\ proofP qm (afterCall splitFive) = true /\
  noSplit oneNum splitFive = false /\ rootOnly oneNum splitFive = true.
Proof. vm_compute. repeat split. Qed.

(* The six limits of SPEC.md: (frozen, current, prototype) on the unknown side. *)
Definition three q e := (checkContract q e, streamProof q e, proofP q e).
Example spec_limits :
  three s A = (None,false,false) /\ three s E = (None,false,false) /\           (* equality learned by a test *)
  three s A' = (Some true,false,false) /\ three s E' = (Some true,false,false) /\
  three s (afterwards (atThree bad)) = (None,false,false) /\                    (* arithmetic *)
  three capOne throughAll = (None,false,false) /\                               (* tuple length *)
  three qm (afterCall splitFive) = (None,false,true) /\                         (* correlated cases: fixed *)
  three q1 (Then incDec Self) = (None,false,true) /\                            (* positivity: fixed *)
  three s parityCross = (None,false,false).                                     (* combining local proofs *)
Proof. vm_compute. repeat split. Qed.

(* ================= C. Experiment 2: ordered words ================= *)

Definition noCall : res := None.
Definition at2 e := (wordsAt noCall [] Zero e, wordsAt noCall [] Pos e).
Definition one c : res := Some [([c],EDone)].
Example words_order :
  (* clash *)
  wordsAt noCall [] NumC (One (Or n1 t0)) = one Pos /\ wordsAt noCall [] NumC (One (Or t0 n1)) = one Empty /\
  certifiesW (wordsAt noCall [] NumC (One (Or n1 t0))) oneNum = true /\
  certifiesW (wordsAt noCall [] NumC (One (Or t0 n1))) oneNum = false /\
  (* first_shape_gap *)
  wordsAt noCall [] NumC (One (Or (Lit (Num 0)) t0)) = one Zero /\
  wordsAt noCall [] NumC (Then (One (Or (Lit (Num 0)) t0)) Inc) = one Pos /\
  certifiesW (wordsAt noCall [] TupC (One (Or Input (Lit (Num 0))))) (Tuple,single) = true /\
  (* public_not_compositional: same type, same composite *)
  wordsAt noCall [] NumC mixedViaFirst = Some [([Pos;Empty],EDone)] /\
  wordsAt noCall [] NumC mixedAnswers = Some [([Pos;Empty],EDone)] /\
  wordsAt noCall [] NumC (Then mixedViaFirst FilterNum) = one Pos /\
  wordsAt noCall [] NumC (Then mixedAnswers FilterNum) = one Pos /\
  (* one_case_nonzero: same type on both sides *)
  at2 leftOne = (one Pos, Some [([],EDone)]) /\ at2 rightOne = at2 leftOne /\
  (* correlation_clash, per input class *)
  at2 (Or atZero5 atSucc5) = (one Pos, one Pos) /\
  at2 (Or atZero5 atZero5) = (Some [([Pos;Pos],EDone)], Some [([],EDone)]) /\
  (* a fault One never demands *)
  wordsAt noCall [] NumC (One (Or Input fault)) = Some [([Zero],EDone); ([Pos],EDone)].
Proof. vm_compute. repeat split. Qed.

(* Endings. A call under (Number, optional), then a literal: a cut word
   of the left operand does not run the right one. *)
Example words_endings :
  wordsAt (wordsOf capOne) [] NumC (Or Self n1) =
    Some [([Pos],EDone); ([NumC;Pos],EDone); ([],ECut); ([NumC],ECut)] /\
  (* zero contract: the consumer of no letter is never consulted *)
  wordsAt (wordsOf qz) [] NumC (Then Self fault) = Some [([],EDone); ([],ECut)] /\
  (* silent but possibly cut, then the right operand of Or: the fault is
     reached on the done word and not on the cut word *)
  wordsAt (wordsOf qz) [] NumC (Or (Then Self N) fault) = Some [([],EWrong); ([],ECut)] /\
  (* test 3 still needs identity *)
  certifiesW (wordsAt (wordsOf s) [] NumC (guardedUse Self)) s = false /\
  (* the nested correlation gap is a partition limit, so it is here too *)
  wordsAt noCall [] NumC nestedSplit = Some [([],EDone); ([Pos],EDone); ([Pos;Pos],EDone)] /\
  wordsAt noCall [] NumC nestedPlain = Some [([],EDone); ([Pos],EDone)].
Proof. vm_compute. repeat split. Qed.
End Results.
(* Three further checks cited by the review. *)
Module Further.
Import Core Sizes Safety StreamBounds ContractCheck Review8Checks Review12Checks Partition Battery.
Import List Arith Bool Lia.
Import ListNotations.
(* Naming the tested answer once, against calling twice. Under the
   contract of zero or one answer the two have the same runs, and the
   current discipline already types the first. *)
Definition bindOnce := Then (Then Self FilterNum) Inc.
Lemma bind_once_runs call x : legalFor s call -> has Number x ->
  evalIn call [] bindOnce x = evalIn call [] (guardedUse Self) x.
Proof.
  intros L H. pose proof (L x H) as M. unfold meets, good, counted in M.
  unfold bindOnce, guardedUse. cbn [evalIn].
  destruct (call x) as [| | |v r] eqn:E; simpl in M.
  - reflexivity.
  - reflexivity.
  - destruct M as [[] _].
  - destruct M as [[_ Sr] [_ C]].
    destruct r as [| | |w t]; simpl in Sr, C; try contradiction; try lia;
      destruct v as [n|xs]; simpl; rewrite ?E; reflexivity.
Qed.
Example bind_once_typed :
  streamProof s bindOnce = true /\ proofP s bindOnce = true /\
  streamProof s (guardedUse Self) = false /\ proofP s (guardedUse Self) = false.
Proof. vm_compute. repeat split. Qed.
(* The battery under eleven contracts: pairs proved by the current
   analysis, by the prototype, and by the prototype with the zero rule. *)
Definition pairsX := flat_map (fun e => map (fun q => (e,q)) QX) battery.
Definition provedBy (f : spec -> expr -> bool) :=
  List.length (filter (fun t : expr * spec => f (snd t) (fst t)) pairsX).
Example battery_counts :
  List.length pairsX = 1925 /\ provedBy streamProof = 651 /\ provedBy proofP = 829 /\ provedBy proofSkip = 834.
Proof. vm_compute. repeat split. Qed.
End Further.

(* An independent random test of both prototypes: closed programs of depth
   up to five from a generator unrelated to the families above. The
   review also reports a larger run (40,000 programs) that is not here. *)
Module Random.
Import Core Sizes Safety StreamBounds Review12Checks Partition Battery Words.
Import List NArith Bool Arith.
Import ListNotations.
Definition ann : spec := s.
Definition next (s : N) : N := ((s * 1103515245 + 12345) mod 2147483648)%N.
Definition pick (s k : N) : N := ((s / 65536) mod k)%N.
Definition leafOf (vars : nat) (k j : nat) : expr :=
  match k with
  | 0 => Input | 1 => Lit (Num 3) | 2 => Lit (Tup [1;2]) | 3 => Lit (Tup [])
  | 4 => Fail Number | 5 => Inc | 6 => FilterNum | 7 => Each | 8 => Self
  | 9 => Lit (Num 0)
  | 10 => match vars with O => Self | S _ => AddVar j end
  | 11 => match vars with O => Inc | S _ => ConsVar j end
  | _ => match vars with O => Input | S _ => Var j end
  end.
Definition leaf (vars : nat) (s : N) : expr * N :=
  (leafOf vars (N.to_nat (pick s 13)) (N.to_nat (pick (next s) (N.of_nat (S vars))) mod (S (pred vars))), next s).
Fixpoint gen (d : nat) (vars : nat) (s : N) : expr * N :=
  let s := next s in
  match d with
  | O => leaf vars s
  | S d' =>
    let c := pick s 16 in
    if (c <? 3)%N then leaf vars s else
    let '(a, s1) := gen d' vars s in
    if (c =? 3)%N then (One a, s1) else
    if (c =? 4)%N then (All a, s1) else
    if (c =? 5)%N then (AssertOne a, s1) else
    if (c <? 8)%N then let '(b, s2) := gen d' (S vars) s1 in (LetIn a b, s2) else
    if (c =? 8)%N then let '(b, s2) := gen d' (S vars) s1 in (TupleCases ann a b, s2) else
    let '(b, s2) := gen d' vars s1 in
    if (c <? 11)%N then (Or a b, s2) else
    if (c <? 14)%N then (Then a b, s2) else (Cases ann a b, s2)
  end.
Fixpoint many (n : nat) (sd : N) : list expr :=
  match n with O => [] | S m => let '(e, s') := gen 5 0 sd in e :: many m s' end.

Definition okP (skip : bool) pools e :=
  forallb (fun qp : spec * list (value -> trace) => forallb (fun c =>
    let p := summarize true true skip (fst qp) [] c e in
    forallb (fun call => forallb (fun x => describesb p (evalIn call [] e x)) (valuesOf c)) (snd qp))
    classes) pools.
Definition informative e :=
  existsb (fun q => existsb (fun c =>
    match summarize true true false q [] c e with UnprovedP => false | _ => true end) classes) QX.
Definition QW : list spec :=
  [(Any,optional);(Number,single);(Number,optional);(Number,zero);(Tuple,single)].
Definition okW pools e :=
  forallb (fun qp : spec * list (value -> trace) => forallb (fun c =>
    forallb (fun call => forallb (fun x =>
      inType (wordsAt (wordsOf (fst qp)) [] (classOf x) e) (evalIn call [] e x)) (valuesOf c)) (snd qp))
    [Zero;Pos;Empty;Cons]) pools.
Definition inFragment e := existsb (fun q => existsb (fun c =>
  match wordsAt (wordsOf q) [] c e with Some _ => true | None => false end) [Zero;Pos;Empty;Cons]) QW.
Definition count (P : expr -> bool) es := fold_left (fun n e => if P e then S n else n) es 0.
Definition sample := many 4000 20261214.
Definition poolsX := map (fun q => (q, pool q)) QX.
Definition poolsW := map (fun q => (q, pool q)) QW.
Example random_partition_sound :
  List.length sample = 4000 /\ count informative sample = 2170 /\
  count (fun e => negb (okP false poolsX e)) sample = 0 /\   (* the prototype *)
  count (fun e => negb (okP true poolsX e)) sample = 0.      (* with the zero-stream rule *)
Proof. vm_compute. repeat split. Qed.
Example random_words_sound :
  count inFragment (firstn 1500 sample) = 1485 /\
  count (fun e => negb (okW poolsW e)) (firstn 1500 sample) = 0.
Proof. vm_compute. split; reflexivity. Qed.
End Random.

Import Results PSound PLaws WSound Words Partition Further Random.
Print Assumptions order_required_applies.
Print Assumptions correlation_every_input.
Print Assumptions test3_in_model.
Print Assumptions balanced_typed.
Print Assumptions recovered_counts.
Print Assumptions lost_bodies.
Print Assumptions finding3.
Print Assumptions three_tests.
Print Assumptions nested_runs.
Print Assumptions nested_gap.
Print Assumptions dead_code.
Print Assumptions zero_is_silent.
Print Assumptions root_split_insufficient.
Print Assumptions spec_limits.
Print Assumptions words_order.
Print Assumptions words_endings.
Print Assumptions battery_sound.
Print Assumptions generated_sound.
Print Assumptions sixteen_hold.
Print Assumptions class_two.
Print Assumptions unit_laws_restricted.
Print Assumptions monotone_on_samples.
Print Assumptions never_worse.
Print Assumptions shared_same.
Print Assumptions words_sound.
Print Assumptions words_against_counts.
Print Assumptions compositional.
Print Assumptions meetsb_spec.
Print Assumptions random_partition_sound.
Print Assumptions random_words_sound.
Print Assumptions bind_once_runs.
Print Assumptions bind_once_typed.
Print Assumptions battery_counts.
```
