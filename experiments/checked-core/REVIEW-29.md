# Twenty-ninth review, of first-order recursion and of the answer to REVIEW-28 at c2104bc

A check of one commit, `c2104bc`. It does two things.

It answers [REVIEW-28.md](REVIEW-28.md):

- counts at the first lengths as a private part of a proof:
  [TupleStarts.v](TupleStarts.v) and
  [TupleStartQueries.v](TupleStartQueries.v);
- a structural check of a query: [TupleQueryShape.v](TupleQueryShape.v),
  with a change of [TupleCompositionSound.v](TupleCompositionSound.v)
  that lets both kinds of certificate share one proof;
- [Review28Checks.v](Review28Checks.v) and the replay
  [sweeps/Review28.sh](sweeps/Review28.sh).

It adds a second language, where the author writes the body of a
recursive relation:

- the language and its run: [FirstOrderCore.v](FirstOrderCore.v);
- the checker: [FirstOrderChecker.v](FirstOrderChecker.v);
- the guarantees: [FirstOrderFrames.v](FirstOrderFrames.v),
  [FirstOrderSound.v](FirstOrderSound.v),
  [FirstOrderDepth.v](FirstOrderDepth.v) and
  [FirstOrderBindings.v](FirstOrderBindings.v);
- nine examples and what each returns:
  [FirstOrderExamples.v](FirstOrderExamples.v) and
  [FirstOrderResults.v](FirstOrderResults.v), with requests and refused
  programs in [FirstOrderChecks.v](FirstOrderChecks.v);
- the agreement with the earlier append and rotate:
  [FirstOrderBridge.v](FirstOrderBridge.v);
- the note [FIRST-ORDER.md](FIRST-ORDER.md) and the Machine comparison
  [scripts/checked-first-order.ts](../../scripts/checked-first-order.ts).

The decisions are recorded in
[docs/departures.md](../../docs/departures.md#relational-experiment),
under "First-order structural recursion and Review 28". They are the
owner's. This review takes them as given and checks that the Coq model
does what they say. `4bd8780` is still not reviewed, by the owner's
choice. Its modules are part of the build below and compile.

The short version:

- The commit builds under Coq 8.16.1 and 8.18.0 with no axiom.
- I found no soundness problem. A search over 902,122 small bodies found no
  accepted body with a run that faults, stops at the limit or returns
  an unbound or wrongly typed value. A search over 24,192 declarations
  with a list of first counts found none that breaks its public promise.
- Every finding of REVIEW-28 is answered. "At most one split" for the
  last element is now proved. An ill-formed query is refused with one
  word, reached or not.
- The first-order checker proves three things about an accepted
  program: its runs end, they never fault, and each answer is fully
  known with the declared types. It says nothing about how many answers
  there are. The counts of the earlier reviews exist only in the
  earlier, specialised syntax.
- Its refusals are mostly easy to explain. Four are worth a look: one
  relation whose four spellings get one "yes" and three "no" (finding
  1), a known value where an output is declared (finding 2), the order
  of the equations (finding 3) and a measure that is one argument
  (finding 4).

I adopted nothing. The tests are in the [appendix](#appendix-tests).
Coq checks every total.

## Verified

- **Build.** The recipe of the README passes under Coq 8.16.1 and under
  8.18.0: 178 modules, 929 statements reported as closed under the
  global context, no axiom, and the kernel check `coqchk` passes.
- **The notes' recipes.** The relational modules build alone with the
  recipe of [RELATIONAL-TARGETS.md](RELATIONAL-TARGETS.md#try-the-checker),
  and its block prints what the note says. The first-order modules
  build alone with the block of [FIRST-ORDER.md](FIRST-ORDER.md#try-it),
  which prints the nine results the note lists (Coq 8.18.0).
- **The agent's replay.** `sweeps/Review28.sh` passes (Coq 8.18.0). It
  takes the two searches from the text of REVIEW-28 and shares one
  computation between the requests of a declaration. `cached_reports`
  proves the shared form selects the same declarations. The final
  statements and totals are those of REVIEW-28, unchanged.
- **The agent's Machine comparisons.** `scripts/checked-first-order.ts`
  turns 818 Machine runs into Coq examples: 574 on the nine first-order
  examples and 244 on the last-element relation of REVIEW-28.
  `scripts/checked-recursive.ts` still gives its 1,869. Both files
  compile and pass `coqchk` (Coq 8.18.0). The answers and their order
  are the Machine's.
- **Links.** The 1,023 relative links and anchors of the markdown files
  of the experiment and of `docs/departures.md` resolve.
- **The record of the decisions.** The block is implemented as written.
  It is shorter than the note on the rules of a run. See
  [finding 5](#5-smaller-points).
- **The notes against the Coq source.** Each claim that names a theorem
  or an example matches it. Three sentences are one step ahead of the
  theorem they name. See [finding 5](#5-smaller-points).

The tests of the appendix, at `c2104bc`:

| Test                                         |                 Size | Result                                                                                                                               |
| -------------------------------------------- | -------------------: | ------------------------------------------------------------------------------------------------------------------------------------ |
| The single first-order programs              |           8 examples | Each verdict of findings 1 to 5 is a closed Coq example.                                                                             |
| Search for an accepted body that misbehaves  |       902,122 bodies | 27,813 accepted. None has a tested run with a fault, a limit, or an answer that is not two tuples.                                   |
| A true promise that no list of counts proves | 1 relation, 40 lists | No list passes. One theorem proves the promise for every tuple.                                                                      |
| Search for a list of counts that deceives    |  24,192 declarations | 1,143 accepted, 12 of them only thanks to the list. None breaks its promise or its listed counts on the 363 requests.                |
| The structural check against the analysis    |        2,801 queries | 2,740 refused, of which REVIEW-28's analysis accepted 374 at some size. None of the 61 others gets a shape word or has a broken row. |

The searches confirm that `program_sound`, `starts_public` and
`check_query_sound` say what I read in them. The theorems themselves
cover every input.

## What the commit changes

### The answer to REVIEW-28

**A proof may start later.** A recursive declaration can come with a
private list of exact counts for the lengths 0, 1, up to k−1. The
checker verifies each listed count on every tuple of that length,
verifies that it lies inside the public promise, and from length k on
uses the public promise as the induction hypothesis, as before. The
caller still sees the public promise only.

For "split off the last element", the list is `[0]`: the empty tuple
has no split. From there "at most one" carries itself. The query "move
the last element to the front" now has between 0 and 1 answers at every
size, where REVIEW-28 found between 0 and n.

**A query is checked for structure first.** `checkQuery` first walks
the query once, without looking at any count. Each instruction must name an
entry of the table and must receive the layout it expects: a whole
tuple for a split, two parts for a join or an exchange. A query that
fails this is refused with `WrongShape` or `Outside`, whether or not a
run can reach the instruction. Only then does the analysis of REVIEW-28
run. A direction that an existing entry does
not list is still judged only on the paths that reach it. That is the
recorded decision.

**The check is the verdict.** No Coq changed for finding 2 of
REVIEW-28. The note now says that the search is a diagnostic and that
its word can change with a constant.

### The first-order language

The earlier tuple relations have a fixed shape: one base, one step, the
recursive call at the end. Here the author writes the body.

A value is a natural number or a flat tuple of numbers. A body is built
from equations between variables, constants, addition, a test for zero,
failure, choice, sequence, a call to itself or to an earlier
definition, and one scoped equation `z = h :: t`. The note writes
reverse this way:

```text
reverse([], []).
reverse(a :: xs, result) if
    reverse(xs, r),
    append(r, [a], result).
```

**A run.** Each call gets its own variables. A choice runs both sides
from the same bindings and lists the answers of the left side first. A
sequence runs what follows once per answer. There is no suspension: an
equation between two unknown variables, an addition on an unknown, or a
`h :: t` with an unknown part is a _fault_. A fault is kept in the list
of results, next to the answers.

**The scoped equation.** `z = h :: t` around a body does one of two
things. If `z` is known on entry, it is taken apart before the body
runs. If `z` is unknown, the body runs first and `z` is built from `h`
and `t` afterwards. This is what lets one body of append run in both
directions.

**A declaration.** A definition lists its _modes_. A mode says, for
each argument, whether it is an input or an output and whether it is a
number or a tuple. It may also name one input tuple as the _measure_.

**The check.** For each mode, the checker follows every path of the
body with what is known at each point: which variables are known, their
type, and for a tuple whether it is the measure, strictly shorter than
the measure, or of unknown size. The tail of the measure, or of
something shorter, is shorter, when it lands in a variable that was
unknown
([finding 1](#1-one-relation-four-spellings-one-accepted)). A call to
itself must match a declared mode whose measure receives a shorter
tuple. A call to an earlier definition must match one of its modes. At
the end of every path, every argument must be known with its declared
type.

**The budget.** Calls of a definition to itself may nest at most one
level deeper than the length of the longest input tuple of the request.
Beyond that the run reports _limit_. For an accepted program the budget is
never reached.

## What the new theorems say

In plain words, with nothing left out.

- **`program_sound`** and **`request_sound`.** No hypothesis beyond the
  check. If the library passes `check`, then for every definition, every
  mode it lists and every request whose known arguments are exactly the
  inputs of that mode with the right types: every entry of the run is an
  answer, and every argument of every answer is known with the type the
  mode declares. So the run has no fault and no limit. Nothing is said
  about the number of answers, which may be zero.
- **`depth_independent`.** For one definition whose modes all pass the
  check, whose earlier definitions satisfy their modes, and a request
  that matches one of its modes: any budget greater than the length of
  the measure gives the same list of results as the evaluator's budget.
- **`inputs_preserved`.** No hypothesis, checked or not: an answer
  carries each known argument of the request unchanged.
- **The results.** For every tuple, and for the accumulator every pair
  of tuples: append joins to one answer and splits into every cut,
  shortest prefix first; reverse, length, sum, the filter, the
  accumulator and the two-call recurrence return the one answer of the
  note's table; rotate returns one rotation per cut, in order of the
  cut; the suffix rotation returns `(n+1)(n+2)/2` answers. Rotate and
  the suffix rotation are stated on the evaluator. The others are
  stated on its inner function, for any budget above the length of the
  input ([finding 5](#5-smaller-points)).
- **`join_bridge`, `split_bridge`, `rotate_bridge`.** For every tuple,
  the first-order append and rotate return the same answers in the same
  order as the earlier `appendRel` and the query `rotate`. The bridge
  is about answers. It moves no count from one checker to the other.
- **`starts_public`.** No hypothesis. If `certifyStarts` accepts a
  declaration with its two lists, then every request in a listed
  direction has no fault, returns fully bound tuples, and its number of
  answers lies within the public promise.
- **`start_later`.** The rule behind it, usable by hand, for a
  declaration whose base and step are certified: prove the promise
  directly up to length k, prove the step from length k on, and the
  promise holds at every length. It does not need exact counts.
- **`no_possible_hint`.** For "split off the last element" with the
  promise "at most one", no hint of REVIEW-27's kind makes the checker
  accept. REVIEW-28 had tried 272.
- **`plans_sound`.** No hypothesis. A query over a table that mixes
  ordinary certificates and certificates with first counts keeps its
  summary on every input. `ordinary_plans` says that without first
  counts this is `checkQuery`.
- **`check_query_sound`** and **`malformed_independent`.** The summary
  of `checkQuery` holds on every input, and a query refused for its
  structure is refused with the same word whatever the table of that
  length holds.

## What happened to the findings of REVIEW-28

| Finding of REVIEW-28                               | At `c2104bc`                                                                                                                                                                                                                           |
| -------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 1. A natural true promise that no hint can prove   | Answered. The list `[0]` proves "at most one" for the last element, and the query gets 0..1 (`move_inferred`). `no_possible_hint` proves that no line could do it. The list `[0;0]` does the same for the last two (`checked_starts`). |
| 2. Rejected or unproved, depending on the constant | Unchanged in Coq, by the owner's decision. `RECURSIVE-TUPLES.md` now says the check is the verdict. `the_constant_decides_the_word` keeps the example.                                                                                 |
| 3. An ill-formed query gets three words            | Answered. `checkQuery` refuses "split, then split again" with `WrongShape` in all three cases, and a missing entry with `Outside`.                                                                                                     |
| 4. A query is a pipeline on one value              | Answered in the new language: `rotateSuffix` keeps the prefix while the suffix goes through rotate. The pipeline itself is unchanged.                                                                                                  |
| 5. Smaller points                                  | Nothing to answer.                                                                                                                                                                                                                     |

## Findings

None is a soundness problem. Findings 1 to 4 are programs the
first-order checker refuses although they run well. For each, the
appendix has a closed example.

### 1. One relation, four spellings, one accepted

```text
p(x, y)  if  x = []
p(x, y)  if  y is the tail of x,  p(y, y)
```

Both arguments are inputs and `x` is the measure. The step can be
written four ways:

| The step                         | `check` |
| -------------------------------- | ------- |
| `x = a :: t`, `t = y`, `p(t, t)` | yes     |
| `x = a :: t`, `t = y`, `p(y, y)` | no      |
| `x = a :: t`, `y = t`, `p(y, t)` | no      |
| `x = a :: y`, `p(y, y)`          | no      |

The four run alike on the 64 requests of the test.

The cause is where the fact "shorter" lives. It is attached to the
variable that was unknown when the tail was taken. `t` is shorter than
`x`. `y` was already known, so it keeps "unknown size", although the
equation has just made it equal to `t`. In the fourth spelling the
tail is matched against `y` directly and no variable gets the fact.

The note says that copying a value into a fresh variable carries the
fact. It does not say that an equation between two known tuples carries
nothing. The rule an author can be given today is: recurse on the name
the tail was first bound to.

### 2. A known value where an output is declared is refused

```text
palindrome(x)  if  reverse(x, x)
palindrome(x)  if  reverse(x, r),  r = x
```

The first is refused and the second accepted. Both return the same
answers on the inputs tested. Reverse declares its second argument as an output, and a call
must match a declared mode exactly: a known value in that place is a
direction reverse does not list.

The same holds for a request. Append lists "join" and "split".
`append([1], [2], [1,2])` with all three known is refused. Adding a
third mode with three inputs is enough: the body passes unchanged
(`appendTested`).

The note's boundaries name "an unlisted direction". They do not say
that a plain test counts as one. A test is the one direction that could
come for free: every answer of a checked call is fully known, so
comparing it with a known value is always possible.

### 3. The order of the equations is the author's job

The note says so: equations are checked left to right, and nothing is
suspended. Two consequences are worth seeing.

**The usual spelling of append is refused.** The Machine comparison
writes the step of append as three goals in a row:

```text
x = a :: t,  z = a :: r,  append(t, y, r)
```

Written this way in the Coq language, with one equation after the
other, append is refused in both directions, and joining with a
nonempty first argument is a fault: `z = a :: r` comes before `r` is
known. The accepted
append nests the call inside the two scoped equations. So each of the
574 comparisons sets a Machine program against a Coq body written
separately, with its equations already in an order that runs. The note
says there is no translation.

**One body, one direction, unless nesting saves it.** Append works both
ways because the scoped equation builds on exit. Rotate does not:

```text
rotate(z, out)  if  append(p, q, z),  append(q, p, out)
```

With `z` known this passes. With `out` known and `z` wanted, the same
body is refused: its run faults, then reaches the limit. Exchanging the
two calls gives a body that passes backwards and is refused forwards.
The declaration that lists both directions is refused for either body.

### 4. The measure is one argument

```text
interleave([], y, y)
interleave(a :: x, y, a :: z)  if  interleave(y, x, z)
```

The call exchanges the two inputs. Each call shortens one of them, and
the run ends: interleaving `[1,2,3]` and `[7,8]` takes six calls, one
inside the other, and gives `[1,7,2,8,3]`. No single argument gets shorter at every call, so
the check refuses every declaration I tried: measure on the first
input, on the second, or two modes in either order. Backwards the
result is the measure and the same body is accepted.

The note says that a mode names one input tuple, and that the budget
of the evaluator is one more than the longest input tuple. On this
request the budget is four and the run reports `limit`. What the note
does not say: on a program the checker refuses, `limit` can end a run
whose recursion is finite.

### 5. Smaller points

**A true promise that no list of first counts proves.**

```text
R([], [0], [0])
R([], [e, f], [f, e])
R(a :: x, y, a :: z)  if  R(x, y, z)
```

Split off a final 0, or the final two elements. A tuple of one element
has one split if the element is 0 and none otherwise. From two elements
on there is one split, or two when the last element is 0. "At most two"
is true. None of the 40 lists I tried proves it: the count at length 1
is not one number, and a list holds exact numbers. `at_most_two` proves
the promise for every tuple with `start_later`, by hand. The note says
both: the list is exact, and the rule is more general.

**A wrong list on a good declaration.** Append with the split counts
`[1;3]` is refused, although append needs no list and is proved exactly
without one. A list can only be right or wrong. It is never ignored.

**Cost.** The checker keeps one context per path and never merges two.
A body with k choices in a row has 2^k paths: 4,096 contexts for 12
choices, and the check of 18 choices took between one and two seconds.

**Three sentences one step ahead of their theorem.**

- Six rows of the result table are proved on the inner function, for
  any budget above the length of the tuple, not on the entry point.
  The step to the entry point is one line (`reverse_on_request`).
- "Stable execution depth" is `depth_independent`, for one definition
  under a hypothesis on the earlier ones. `library_sound` discharges
  the hypothesis. No theorem states the whole for a library.
- "Preservation of unrelated caller slots" is `saved_local`, a lemma on
  the helper that copies outputs back. `run_preserves` covers known
  variables only.

**The rules of a run and the record.** The block in `docs/departures.md`
names the scoped equation, arithmetic on known numbers, and the absence
of suspension, scheduling and mutual recursion. It does not name these
rules:

- a fault and a limit are results of a run. The note says a later
  failure cannot erase a fault. In `FirstOrderCore.v` both stay in the
  list of results, next to the answers;
- an equation between two unknown variables is a fault, where Verse
  would unify them. This one is in `FirstOrderCore.v` only. The note
  says "an illegal read gives a fault";
- an unknown variable may not occur twice among the arguments of one
  call. The note says so;
- the budget of one more than the longest input tuple. The note says
  so.

None of them changes a checked program. They are what an unchecked
program shows.

**The diagnostic.** `diagnoseRecursive` still answers "rejected" or
"unproved" by the constant. That is the recorded decision.

## For the owner

1. **Counts.** The first-order checker has none, and the README makes
   this its first open question. Until it has them, the count
   discipline of the earlier reviews applies only to relations of the
   fixed shape. A possible first step is coarse: "exactly one", "at
   most one", "at least one", "any number" for each mode, composed
   through choice, sequence and calls. It is the level at which Mercury
   checks determinism. See [RELATED-WORK.md](RELATED-WORK.md#how-many-answers).
2. **Finding 3 is the question of scheduling.** The options are to keep
   the author's order, as now, or to let the checker choose an order
   for each mode, which is what Mercury does. The second removes
   finding 3 and makes "one body, several directions" the rule. It is
   also a larger change than anything in this commit. A surface syntax
   depends on the answer.
3. **Finding 2.** Decide whether a known value at an output position
   is accepted as "call, then compare". It needs either a rewriting in
   the checker or a theorem that a body run with an output already
   known returns what the comparison would keep. The examples agree. No
   theorem says so.
4. **Finding 1.** Decide whether "shorter" passes between two known
   tuples that an equation, or the match of a tail against a known
   variable, has just made equal. These are two rules in the checker.
   Both are sound: the values are equal.
5. **Finding 4.** Decide whether a measure may be more than one
   argument, for instance the sum of two lengths. Separately: whether
   the evaluator's budget should be tied to the checker's measure at
   all. `depth_independent` already says that a larger budget changes
   nothing for a checked definition.
6. Still open from earlier reviews: the demand policy under `One`, and
   how widely to state the sharing guarantee.

## Not checked

- `4bd8780` beyond the fact that its modules compile.
- The agent's replay and Machine comparisons under Coq 8.16.1.
- The "try" blocks of `RECURSIVE-TUPLES.md` and `TUPLE-COMPOSITION.md`,
  and the replays of REVIEW-24 to REVIEW-27, at this commit. The
  modules they exercise compile in the full build, and the only one
  that changed is `TupleCompositionSound.v`.
- The proofs inside the new modules beyond their statements and the
  fact that they compile with no axiom.
- First-order bodies with arithmetic, with calls to earlier
  definitions, or with three arguments, by search. The search covers
  failure, choice, sequence, equations, the empty tuple, the scoped
  equation and calls to itself, with two arguments.
- The 2,930 refused bodies of the search that run well and answer. I
  read about a hundred. Each has a branch that can only fail, or a call
  to itself with a known value as output.
- The Machine on the programs of findings 1 to 4. They are checked in
  Coq only.
- The rewriter of Essential Verse. Its behaviour is taken from funl's
  documents.
- The README beyond its new paragraphs, its links and its build recipe.

## Appendix: tests

Run from the root of the repository:

````sh
proofdir=$(mktemp -d)
cp experiments/checked-core/Mode*.v experiments/checked-core/Review2[45678]Checks.v \
  experiments/checked-core/Tuple*.v experiments/checked-core/FirstOrder*.v "$proofdir/"
block() {
  awk -v wanted="$1" '/^```coq$/ { seen++; on = (seen == wanted); next }
    /^```$/ { on = 0 } on' experiments/checked-core/REVIEW-29.md
}
block 1 > "$proofdir/Probes29.v"
block 2 > "$proofdir/Sweep29.v"
block 3 > "$proofdir/Starts29.v"
(
  set -e
  cd "$proofdir"
  for m in Core Counts Frames Cases Checker Sound Overlay Agreement Erasure Evidence Checks
  do
    coqc "Mode$m.v"
  done
  coqc Review24Checks.v
  coqc ModeSpecialise.v
  coqc TupleSamples.v
  coqc TuplePatterns.v
  coqc TuplePrecision.v
  coqc TuplePatternAgreement.v
  coqc TuplePatternChecks.v
  coqc Review25Checks.v
  coqc TupleTraversal.v
  coqc TupleLines.v
  coqc TupleInduction.v
  coqc TupleRecursion.v
  coqc TupleWitness.v
  coqc TupleCertificates.v
  coqc TupleRecursiveAgreement.v
  coqc TupleRecursiveChecks.v
  coqc Review26Checks.v
  coqc Review27Checks.v
  coqc TupleLengths.v
  coqc TupleComposition.v
  coqc TupleCompositionSound.v
  coqc TupleRotate.v
  coqc TupleCompositionChecks.v
  coqc TupleStarts.v
  coqc TupleQueryShape.v
  coqc TupleStartQueries.v
  coqc Review28Checks.v
  for m in Core Checker Frames Sound Depth Bindings Examples Results Checks
  do
    coqc "FirstOrder$m.v"
  done
  coqc Probes29.v
  coqc Sweep29.v
  coqc Starts29.v
  coqchk -bytecode-compiler yes -silent Probes29 Sweep29 Starts29
)
````

It prints `Closed under the global context` for the modules of the
commit and for the three files, and nothing else when it succeeds.
The whole recipe takes about six minutes under either version of Coq.
A third of it builds the modules of the commit. Most of the rest is
the searches of `Sweep29.v` and `Starts29.v`, which `coqchk` computes
a second time.

`Probes29.v`, the single first-order programs. It needs only the
`FirstOrder` modules:

```coq
(* REVIEW-29, part 1. Single programs in the first-order language.
   Compile after FirstOrderChecks.v. Every example is closed by computation. *)
Require Import FirstOrderChecks.
Import ListNotations.

(* ---------------------------------------------------------------- Finding 1
   One relation, four spellings of its step.

     p(x, y)  if  x = []
     p(x, y)  if  y is the tail of x, p(y, y)

   Both arguments are inputs and the first one is the measure. Slot 0 is x,
   slot 1 is y, slot 2 the head and slot 3 a local. *)
Definition twoInputs := Mode [ti;ti] (Some 0).
Definition step body := Def [twoInputs] (Either (nilAt 0) body).
(* take the tail into a fresh local t, check t = y, recurse on t *)
Definition onLocal := step (Cons 0 2 3 (Then (eqAt 3 1) (Call Self [3;3]))).
(* the same, recurse on y *)
Definition onArgument := step (Cons 0 2 3 (Then (eqAt 3 1) (Call Self [1;1]))).
(* the same with the equation turned round *)
Definition turned := step (Cons 0 2 3 (Then (eqAt 1 3) (Call Self [1;3]))).
(* match the tail of x against y directly *)
Definition matched := step (Cons 0 2 1 (Call Self [1;1])).
Definition spellings := [onLocal; onArgument; turned; matched].
Definition pairsOf (xs:list (list nat)) := flat_map (fun x => map (fun y => [t x; t y]) xs) xs.
Definition someTuples := [[]; [5]; [6]; [5;5]; [5;6]; [6;5]; [5;5;5]; [5;6;5]].
Definition sameTrace : forall a b : trace row, {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.
Example one_relation_four_spellings :
  map (fun d => check [d]) spellings = [true; false; false; false] /\
  (* the four run alike, on 64 requests *)
  forallb (fun q => forallb (fun d =>
      if sameTrace (evaluate [d] 0 q) (evaluate [onLocal] 0 q) then true else false) spellings)
    (pairsOf someTuples) = true /\
  evaluate [matched] 0 [t [5]; t []] = ret [t [5]; t []] /\
  evaluate [matched] 0 [t [5;6]; t [6]] = [].
Proof. vm_compute. repeat split. Qed.

(* ---------------------------------------------------------------- Finding 2
   A known value where the callee declares an output.

     palindrome(x)  if  reverse(x, x)
     palindrome(x)  if  reverse(x, r), r = x                                 *)
Definition oneInput := Mode [ti] None.
Definition direct := Def [oneInput] (Call (Earlier 0) [0;0]).
Definition through := Def [oneInput] (Then (Call (Earlier 0) [0;1]) (eqAt 1 0)).
(* "p and s are a cut of z", the same two ways *)
Definition threeInputs := Mode [ti;ti;ti] None.
Definition cutDirect := Def [threeInputs] (Call (Earlier 0) [0;1;2]).
Definition cutThrough := Def [threeInputs] (Then (Call (Earlier 0) [0;1;3]) (eqAt 3 2)).
(* append with the test declared as a third direction, same body *)
Definition testing := Mode [ti;ti;ti] (Some 0).
Definition appendTested := Def [joinMode; splitMode; testing] appendBody.
Example a_test_is_another_direction :
  check [direct; reverse; append] = false /\
  check [through; reverse; append] = true /\
  map (fun xs => evaluate [direct; reverse; append] 0 [t xs]) [[1;2;1]; [1;2;2]; []]
    = map (fun xs => evaluate [through; reverse; append] 0 [t xs]) [[1;2;1]; [1;2;2]; []] /\
  evaluate [direct; reverse; append] 0 [t [1;2;1]] = ret [t [1;2;1]] /\
  check [cutDirect; append] = false /\
  check [cutThrough; append] = true /\
  evaluate [cutDirect; append] 0 [t [1]; t [2]; t [1;2]]
    = evaluate [cutThrough; append] 0 [t [1]; t [2]; t [1;2]] /\
  verifyRequest [append] 0 [t [1]; t [2]; t [1;2]] = None /\
  (* declaring the direction is enough: the body does not change *)
  check [appendTested] = true /\
  check [cutDirect; appendTested] = true /\
  verifyRequest [appendTested] 0 [t [1]; t [2]; t [1;2]] = Some testing.
Proof. vm_compute. repeat split. Qed.

(* ---------------------------------------------------------------- Finding 3
   The order of the equations is the author's job.

   Append as the Machine comparison writes it, one equation after the other:

     append(x, y, z)  if  x = [], y = z
     append(x, y, z)  if  x = a :: t, z = a :: r, append(t, y, r)            *)
Definition inSequence :=
  Either (Then (nilAt 0) (eqAt 1 2))
    (Then (Cons 0 3 4 Done) (Then (Cons 2 3 5 Done) (Call Self [4;1;5]))).
(* the two scoped equations, nested the other way round *)
Definition nestedOtherWay :=
  Either (Then (nilAt 0) (eqAt 1 2))
    (Cons 2 3 5 (Cons 0 3 4 (Call Self [4;1;5]))).
(* rotate, and rotate with its two calls exchanged *)
Definition backwards := Mode [toList; ti] None.
Definition rotateBody := Then (ap [2;3;0]) (ap [3;2;1]).
Definition exchanged := Then (ap [3;2;1]) (ap [2;3;0]).
Example the_order_is_written_by_hand :
  check [Def [joinMode] inSequence] = false /\
  check [Def [splitMode] inSequence] = false /\
  evaluate [Def [] inSequence] 0 [t [1]; t [2]; None] = [Fault] /\
  check [Def [joinMode; splitMode] nestedOtherWay] = true /\
  evaluate [Def [] nestedOtherWay] 0 [None; None; t [1;2]] = evaluate [append] 0 [None; None; t [1;2]] /\
  (* one body, one direction *)
  check [Def [produces] rotateBody; append] = true /\
  check [Def [produces; backwards] rotateBody; append] = false /\
  check [Def [backwards] exchanged; append] = true /\
  check [Def [produces; backwards] exchanged; append] = false /\
  evaluate [Def [] rotateBody; append] 0 [None; t [1;2]] = [Fault; Limit] /\
  evaluate [Def [] exchanged; append] 0 [None; t [1;2]]
    = [Answer [t [1;2]; t [1;2]]; Answer [t [2;1]; t [1;2]]; Answer [t [1;2]; t [1;2]]].
Proof. vm_compute. repeat split. Qed.

(* ---------------------------------------------------------------- Finding 4
   The measure is one argument.

     interleave([], y, y)
     interleave(a :: x, y, a :: z)  if  interleave(y, x, z)                  *)
Definition interleaveBody :=
  Either (Then (nilAt 0) (eqAt 1 2))
    (Cons 0 3 4 (Cons 2 3 5 (Call Self [1;4;5]))).
Definition joinBy i := Mode [ti;ti;toList] (Some i).
Example either_argument_gets_shorter :
  map (fun ms => check [Def ms interleaveBody])
    [[joinBy 0]; [joinBy 1]; [joinBy 0; joinBy 1]; [joinBy 1; joinBy 0]]
    = [false; false; false; false] /\
  (* backwards the result is the measure *)
  check [Def [splitMode] interleaveBody] = true /\
  length (evaluate [Def [] interleaveBody] 0 [None; None; t [1;2;3]]) = 4 /\
  (* forwards it ends after six calls. The evaluator allows four. *)
  unfoldAt [] interleaveBody 6 [t [1;2;3]; t [7;8]; None]
    = ret [t [1;2;3]; t [7;8]; t [1;7;2;8;3]] /\
  evaluate [Def [] interleaveBody] 0 [t [1;2;3]; t [7;8]; None] = [Limit].
Proof. vm_compute. repeat split. Qed.

(* ---------------------------------------------------------------- Finding 5
   Smaller points. *)
(* One context per path: k choices in a row give 2^k contexts. *)
Fixpoint choices k g := match k with 0 => g | S j => Then (Either Done Done) (choices j g) end.
Example one_context_per_path :
  length (analyze [unary] [] (choices 12 (eqAt 1 0)) (initial unary)) = 4096 /\
  check [Def [unary] (choices 12 (eqAt 1 0))] = true.
Proof. vm_compute. repeat split. Qed.
(* The words of a run that the checker refuses. *)
Example run_time_words :
  (* a fault next to an answer *)
  oneResult [Def [unary] (Either (Then faulty Fail) (eqAt 1 0))] [1] = [Fault; Answer [t [1]; t [1]]] /\
  (* two unknowns made equal *)
  oneResult [Def [unary] (Then (eqAt 2 3) (eqAt 1 0))] [1] = [Fault] /\
  (* a number compared with a tuple fails. A number taken apart is a fault. *)
  oneResult [Def [unary] (Then (numAt 2 0) (Then (eqAt 2 0) (eqAt 1 0)))] [1] = [] /\
  oneResult [Def [unary] (Then (numAt 2 0) (Cons 2 3 4 (eqAt 1 0)))] [1] = [Fault] /\
  (* the checker refuses the one that only fails as well *)
  check [Def [unary] (Either (Then (numAt 2 0) (Then (eqAt 2 0) Fail)) (eqAt 1 0))] = false /\
  oneResult [Def [unary] (Either (Then (numAt 2 0) (Then (eqAt 2 0) Fail)) (eqAt 1 0))] [1]
    = ret [t [1]; t [1]].
Proof. vm_compute. repeat split. Qed.
(* A result of the note, stated on the entry point. *)
Theorem reverse_on_request xs : oneResult [reverse; append] xs = ret [t xs; t (rev xs)].
Proof. apply (reverse_result [] xs (S (largest [t xs; None]))). simpl. lia. Qed.

(* ---------------------------------------------------------------- Accepted
   Three more programs written for this review. All pass. *)
Definition member := Def [Mode [InArg Number; ti] (Some 1); Mode [OutArg Number; ti] (Some 1)]
  (Cons 1 2 3 (Either (eqAt 0 2) (Call Self [0;3]))).
Definition lastOf := Def [reduction]
  (Cons 0 2 3 (Either (Then (nilAt 3) (eqAt 1 2)) (Call Self [3;1]))).
Definition everyOther := Def [unary]
  (Either (Then (nilAt 0) (nilAt 1))
    (Cons 0 2 3 (Either (Then (nilAt 3) (Cons 1 2 3 Done))
      (Cons 3 4 5 (Cons 1 2 6 (Call Self [5;6])))))).
Example more_accepted_programs :
  check [member] = true /\
  evaluate [member] 0 [None; t [4;5;4]]
    = [Answer [n 4; t [4;5;4]]; Answer [n 5; t [4;5;4]]; Answer [n 4; t [4;5;4]]] /\
  evaluate [member] 0 [n 5; t [4;5;4]] = ret [n 5; t [4;5;4]] /\
  check [lastOf] = true /\
  oneResult [lastOf] [4;5;6] = ret [t [4;5;6]; n 6] /\
  oneResult [lastOf] [] = [] /\
  check [everyOther] = true /\
  oneResult [everyOther] [1;2;3;4;5] = ret [t [1;2;3;4;5]; t [1;3;5]].
Proof. vm_compute. repeat split. Qed.

Print Assumptions one_relation_four_spellings.
Print Assumptions a_test_is_another_direction.
Print Assumptions the_order_is_written_by_hand.
Print Assumptions either_argument_gets_shorter.
Print Assumptions one_context_per_path.
Print Assumptions run_time_words.
Print Assumptions reverse_on_request.
Print Assumptions more_accepted_programs.
```

`Sweep29.v`, the search for an accepted body that misbehaves. It
needs only the `FirstOrder` modules:

```coq
(* REVIEW-29, part 2. Every body of at most two operators, one inside the
   other, over the atoms below, for one declaration: a tuple in, which is the
   measure, and a tuple out. An operator is a choice, a sequence or a scoped
   equation.
   Compile after FirstOrderChecks.v. *)
Require Import FirstOrderChecks.
From Coq Require Import NArith.
Import ListNotations.

Definition slots := [0;1;2;3].
Definition slotPairs := flat_map (fun x => map (fun y => (x,y)) slots) slots.
Definition atoms : list goal :=
  [Done; Fail] ++ map nilAt slots
  ++ map (fun p => eqAt (fst p) (snd p)) (filter (fun p => negb (fst p =? snd p)) slotPairs)
  ++ map (fun p => Call Self [fst p; snd p]) slotPairs.
Definition slotTriples := flat_map (fun z => map (fun p => (z, p)) slotPairs) slots.
(* one more node around, or beside, a smaller body *)
Definition grow (small inner:list goal) : list goal :=
  flat_map (fun a => flat_map (fun b => [Either a b; Then a b]) inner) small
  ++ flat_map (fun c => map (Cons (fst c) (fst (snd c)) (snd (snd c))) inner) slotTriples.
Definition two := grow atoms atoms.
Definition three :=
  grow atoms two ++ flat_map (fun a => flat_map (fun b => [Either b a; Then b a]) atoms) two.
Definition bodies := atoms ++ two ++ three.

Definition inputs := [[]; [0]; [1]; [0;1]; [1;0]; [1;1;0]].
(* an answer with a tuple in both places *)
Definition asDeclared (e:event row) :=
  match e with Answer [Some (Tup _); Some (Tup _)] => true | _ => false end.
Definition runsWell g := forallb (fun xs => forallb asDeclared (oneResult [Def [] g] xs)) inputs.
Definition answers g :=
  existsb (fun xs => match oneResult [Def [] g] xs with [] => false | _ => true end) inputs.
Definition count {A} (l:list A) := fold_left (fun k _ => N.succ k) l 0%N.
(* accepted; accepted, yet a tested run faults, stops at the limit or returns
   something else than two tuples; refused; refused, yet every tested run is
   well behaved; of those, the ones with an answer *)
Definition tally (gs:list goal) :=
  fold_left (fun '(accepted, broken, refused, harmless, answering) g =>
    let well := runsWell g in
    if check [Def [unary] g]
    then (N.succ accepted, (if well then broken else N.succ broken), refused, harmless, answering)
    else if well
    then (accepted, broken, N.succ refused, N.succ harmless,
          (if answers g then N.succ answering else answering))
    else (accepted, broken, N.succ refused, harmless, answering))
  gs (0, 0, 0, 0, 0)%N.
Example no_accepted_body_misbehaves :
  (count atoms, count two, count three) = (34, 4488, 897600)%N /\
  tally bodies = (27813, 0, 874309, 100219, 2930)%N.
Proof. vm_compute. split; reflexivity. Qed.
Print Assumptions no_accepted_body_misbehaves.
```

`Starts29.v`, the answers to REVIEW-28 on the tuple relations:

```coq
(* REVIEW-29, part 3. The answers to REVIEW-28 on the tuple relations:
   private counts at the first lengths, and the structural check of a query.
   Compile after Review28Checks.v. *)
Require Import TupleStartQueries Review28Checks TupleCompositionChecks TupleRotate.
Require Import TupleCertificates TupleRecursiveChecks TupleRecursiveAgreement TuplePatternChecks.
Require Import ModeChecks ModeEvidence Review25Checks Review26Checks Review27Checks.
From Coq Require Import NArith.
Import ListNotations.

(* every tuple over the given values, up to the given length *)
Fixpoint tuplesUpTo (values:list nat) (n:nat) : list (list nat) :=
  match n with
  | 0 => [[]]
  | S k => tuplesUpTo values k ++
      flat_map (fun l => map (fun a => a::l) values)
        (filter (fun l => length l =? k) (tuplesUpTo values k))
  end.
Definition count {A} (l:list A) := fold_left (fun k _ => N.succ k) l 0%N.

(* ---------------------------------------------------------------- Finding 5
   A true promise that no list of first counts proves.

     R([], [0], [0])
     R([], [e; f], [f; e])
     R(a :: x, y, a :: z)  if  R(x, y, z)

   Split off a final 0, or the final two elements. There is no split of the
   empty tuple, one of [0], none of another single element, and from two
   elements on one, or two when the last element is 0. *)
Definition endLib := [unchanged; echo; cross; guard 0].
Definition ends := TuplesOf [back 0 1] [Pattern 1 1 End 3; Pattern 2 2 End 2].
Definition finalPart promise := Recur ends (copyAt 0) None (Some promise).
Definition atMost k := Between (Line 0 0) (Line k 0).
Definition firstCounts := tuplesUpTo [0;1;2] 3.
Example the_count_depends_on_a_value :
  map (fun xs => length (runRecursive endLib (finalPart safetyOnly) (Split xs)))
    [[]; [0]; [5]; [5;0]; [5;6]; [1;5;0]; [1;5;6]] = [0; 1; 0; 2; 1; 2; 1] /\
  certifyRecursive endLib (finalPart (atMost 2)) = Problem Inconclusive /\
  length firstCounts = 40 /\
  filter (fun counts => certifyStarts endLib (finalPart (atMost 2)) [] counts) firstCounts = [] /\
  (* the declaration itself is in order: a looser promise is proved *)
  certifyRecursive endLib (finalPart (Between (Line 0 0) (Line 0 1))) = exact 0.
Proof. vm_compute. repeat split. Qed.
(* The promise holds for every tuple. The proof uses the rule of the commit by hand. *)
Theorem at_most_two xs :
  guarantees Backward (boundsFor (atMost 2) (length xs))
    (runRecursive endLib (finalPart (atMost 2)) (Split xs)).
Proof.
  apply (start_later 2).
  - split; reflexivity.
  - intros [|a [|b [|c t]]] y H; simpl in H; try lia.
    + split; cbn; lia.
    + destruct a as [|a]; split; cbn; lia.
    + destruct b as [|b]; split; cbn; lia.
  - intros a [|b [|c t]] H; simpl in H; try lia.
    split; [apply Nat.le_0_l|].
    intros u E; inversion E; subst; destruct t; reflexivity.
Qed.

(* ---------------------------------------------------------------- Search 1
   Can a list of first counts let a broken public promise through? *)
Definition searchLib : list definition := [unchanged; atMostOne (to 0 1); atMostOne (to 1 0); same].
Definition loose := [fwd 0 2; back 0 2].
Definition stepRules : list (list clause) :=
  [[Pattern 0 0 Rest 0]; [Pattern 1 1 Rest 1]; [Pattern 1 1 End 3];
   [Pattern 0 0 Rest 0; Pattern 0 0 Rest 0]; [Pattern 1 1 Rest 1; Pattern 1 1 Rest 2]; []].
Definition baseRules : list (list clause) :=
  [[Pattern 0 0 Rest 0]; [Pattern 0 0 End 0]; [Pattern 1 1 Rest 1]; [];
   [Pattern 0 0 Rest 0; Pattern 0 0 Rest 0]; [Pattern 0 0 End 0; Pattern 1 1 Rest 3];
   [Pattern 1 1 End 1]; [Pattern 1 1 End 3; Pattern 1 1 Rest 1]].
Definition certifiedParts rules :=
  filter (fun d => ok (certifyTuples searchLib d)) (map (TuplesOf loose) rules).
Definition promises := map AtLeast [Line 0 0; Line 1 0; Line 1 1] ++
  flat_map (fun a => map (Between a) [Line 0 0; Line 1 0; Line 1 1; Line 2 2; Line 4 0])
    [Line 0 0; Line 1 0; Line 0 1].
Definition startLists :=
  [[]; [0]; [1]; [2]; [0;0]; [0;1]; [1;1]; [1;2]; [0;1;1]; [1;2;3]; [0;0;1]; [1;1;1]; [0;1;2]; [2;1]].
(* a declaration, its join counts and its split counts *)
Definition candidate := (recursive * list nat * list nat)%type.
Definition candidates : list candidate :=
  flat_map (fun b => flat_map (fun h => flat_map (fun r => flat_map (fun counts =>
    [(Recur b h (Some r) None, counts, @nil nat); (Recur b h None (Some r), @nil nat, counts)])
    startLists) promises) (certifiedParts stepRules)) (certifiedParts baseRules).
Definition within l (u:option nat) n :=
  (l <=? n) && match u with Some m => n <=? m | None => true end.
Definition fullyBound w (a:solution) :=
  match w, a with
  | Forward, Built z => forallb present z
  | Backward, Parts p m => forallb present p && forallb present m
  | _, _ => false
  end.
Definition requests :=
  flat_map (fun xs => [Join xs []; Join xs [0;7]; Split xs]) (tuplesUpTo [0;1;7] 4).
(* The run keeps the public promise, and its private count where one is listed. *)
Definition keeps (c:candidate) q :=
  let '(d, joinCounts, splitCounts) := c in
  match claimFor d (wayOf q) with
  | None => true
  | Some r =>
    let n := sizeOfCall q in
    let answers := runRecursive searchLib d q in
    forallb (fullyBound (wayOf q)) answers &&
    within (atSize (minimum r) n) (upperAt r n) (length answers) &&
    match nth_error (match wayOf q with Forward => joinCounts | Backward => splitCounts end) n with
    | Some k => length answers =? k
    | None => true
    end
  end.
Definition accepted :=
  filter (fun c => let '(d, js, ss) := c in certifyStarts searchLib d js ss) candidates.
(* candidates; accepted; accepted and not provable without the list; accepted and
   broken on a request *)
Example no_start_list_deceives :
  length requests = 363 /\
  (count candidates, count accepted,
   count (filter (fun c => let '(d, _, _) := c in negb (ok (certifyRecursive searchLib d))) accepted),
   count (filter (fun c => negb (forallb (keeps c) requests)) accepted))
  = (24192, 1143, 12, 0)%N.
Proof. vm_compute. split; reflexivity. Qed.

(* The lists that pass for the two relations of REVIEW-28, among all lists over
   0, 1 and 2 of up to three counts. A wrong list is refused, also on a
   declaration that needs none. *)
Example which_lists_pass :
  filter (fun counts => certifyStarts sameLib (lastOne atMostOneSplit) [] counts) firstCounts
    = [[0]; [0;1]; [0;1;1]] /\
  filter (fun counts => certifyStarts swapLib (lastTwo atMostOneSplit) [] counts) firstCounts
    = [[0;0]; [0;0;1]] /\
  (* "exactly one" is not a promise: the empty tuple has none *)
  certifyStarts sameLib (lastOne (exactlyLine oneAnswer)) [] [0] = false /\
  certifyStarts appendLib appendRel [1] [1;2] = true /\
  certifyStarts appendLib appendRel [1] [1;3] = false /\
  multiplicity (checkPlans [Started appendLib appendRel [1] [1;3]] [Invoke 0 Backward] 2)
    = Problem Inconclusive /\
  multiplicity (checkPlans [Ordinary appendEntry] [Invoke 0 Backward] 2) = exact 3.
Proof. vm_compute. repeat split. Qed.

(* ---------------------------------------------------------------- Search 2
   The structural check of a query against the analysis of REVIEW-28,
   on every query of up to four instructions over a table of two entries.
   Index 2 does not exist. *)
Definition instructions :=
  Exchange :: flat_map (fun i => [Invoke i Forward; Invoke i Backward]) [0;1;2].
Fixpoint queriesUpTo n : list query :=
  match n with
  | 0 => [[]]
  | S k => [] :: flat_map (fun p => map (fun i => i::p) instructions) (queriesUpTo k)
  end.
Definition table := [appendEntry; lastEntry].
Definition queries := queriesUpTo 4.
Definition refusedByShape p :=
  match shapeError (length table) Forward p with Some _ => true | None => false end.
Definition shapeWord (m:result) :=
  match m with Problem WrongShape | Problem Outside => true | _ => false end.
Definition brokenRow (rows:list solution) :=
  existsb (fun a => match a with Broken _ => true | _ => false end) rows.
(* queries; refused by the structural check; passed by it, yet the analysis
   reports a shape or a missing entry at some size; refused by it, though the
   analysis of REVIEW-28 accepted at some size; passed by it, yet a run has a
   broken row *)
Example structure_first :
  (count queries,
   count (filter refusedByShape queries),
   count (filter (fun p => negb (refusedByShape p) &&
     existsb (fun n => shapeWord (multiplicity (inferQuery table p n))) [0;1;2;3]) queries),
   count (filter (fun p => refusedByShape p &&
     existsb (fun n => ok (multiplicity (inferQuery table p n))) [0;1;2;3]) queries),
   count (filter (fun p => negb (refusedByShape p) &&
     existsb (fun xs => brokenRow (runQuery table p xs)) [[]; [1]; [1;2]; [1;2;3]]) queries))
  = (2801, 2740, 0, 374, 0)%N.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions the_count_depends_on_a_value.
Print Assumptions at_most_two.
Print Assumptions no_start_list_deceives.
Print Assumptions which_lists_pass.
Print Assumptions structure_first.
```
