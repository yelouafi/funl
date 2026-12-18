# Twenty-eighth review, of the answer to REVIEW-27 at ee7a070 and of composed calls at c8fb19f

A check of two commits.

`ee7a070` answers [REVIEW-27.md](REVIEW-27.md):

- the checker without search and with private hints: the rewritten
  [TupleRecursion.v](TupleRecursion.v), the comparison of two ranges in
  [TupleLines.v](TupleLines.v);
- the search for a witness, now separate:
  [TupleWitness.v](TupleWitness.v);
- the guarantees: [TupleCertificates.v](TupleCertificates.v);
- [Review27Checks.v](Review27Checks.v) and the replay
  [sweeps/Review27.sh](sweeps/Review27.sh).

`c8fb19f` adds queries that pass the answers of one call to the next:

- the length equation a relation can publish:
  [TupleLengths.v](TupleLengths.v);
- queries, their run and their checker:
  [TupleComposition.v](TupleComposition.v) and
  [TupleCompositionSound.v](TupleCompositionSound.v);
- rotate: [TupleRotate.v](TupleRotate.v), with more examples in
  [TupleCompositionChecks.v](TupleCompositionChecks.v);
- the note [TUPLE-COMPOSITION.md](TUPLE-COMPOSITION.md) and the Machine
  comparison [scripts/checked-recursive.ts](../../scripts/checked-recursive.ts).

Both record their decisions in
[docs/departures.md](../../docs/departures.md#relational-experiment),
under "Follow-up to Review 27" and "Composing recursive tuple calls".

The decisions recorded in `docs/departures.md` are the owner's. This
review takes them as given and checks that the Coq model does what they
say. `4bd8780` is still not reviewed, by the owner's choice. Its modules
are part of the build below and compile.

The short version:

- Both commits build under Coq 8.16.1 and 8.18.0 with no axiom.
- I found no soundness problem. A search over 110,160 declarations
  found no private hint that lets a broken public promise through. A
  search over 21,881 queries found no summary that a run breaks.
- Every finding of REVIEW-27 is answered. Checking a declaration no
  longer searches, so a clause that never runs cannot change the
  verdict. A true promise can be proved through a stronger private
  hint. The libraries of `RECURSIVE-TUPLES.md` are under the exactness
  theorems.
- What remains for the recursive relations: a natural true promise that
  no hint can prove (finding 1), and a false promise that reads
  "rejected" or "unproved" depending on which constant the program
  uses (finding 2).
- The composition is sound and narrow. An ill-formed query gets three
  different words (finding 3). A query is a pipeline on one value, not
  yet a language with variables (finding 4).

I adopted nothing. The tests are in the [appendix](#appendix-tests).
Coq checks every total.

## Verified

- **Build.** The recipe of the README passes under Coq 8.16.1 and under
  8.18.0: 164 modules, 882 statements reported as closed under the
  global context, no axiom, and the kernel check `coqchk` passes.
- **The notes' recipe and "try" blocks.** The relational modules build
  alone with the recipe of
  [RELATIONAL-TARGETS.md](RELATIONAL-TARGETS.md#try-the-checker). The
  blocks of `RECURSIVE-TUPLES.md` and `TUPLE-COMPOSITION.md` print what
  the notes say (Coq 8.18.0).
- **The Funl example of the composition note.** On the Machine,
  `rotate` of `(1,2,3)` completes with the four answers of the note, in
  its order.
- **The agent's replays.** `sweeps/Review27.sh` and `sweeps/Review26.sh`
  pass (Coq 8.18.0). See
  [the note on the replay](#the-replay-of-review-27).
- **The agent's Machine comparison.** 1,869 runs become Coq examples:
  1,547 runs of nine recursive relations and 322 runs of five composed
  queries. They compile and pass `coqchk` (Coq 8.18.0). The answers and
  their order are the Machine's.
- **Links.** The 301 relative links and anchors of the four notes, the
  replay file, the README and `docs/departures.md` resolve.
- **The record of the decisions.** Both blocks are implemented as
  written.
- **The notes against the Coq source.** Each claim that names a theorem
  or an example matches it. I found no sentence that says more than its
  theorem.

The tests of the appendix, at `c8fb19f`:

| Test                                |                 Size | Result                                                                                                                 |
| ----------------------------------- | -------------------: | ---------------------------------------------------------------------------------------------------------------------- |
| The single programs of the findings |           8 examples | Each verdict below is a closed Coq example. One theorem proves the count of the relation of finding 1 for every tuple. |
| Search for a hint that deceives     | 110,160 declarations | 2,116 accepted, 12 of them only thanks to the hint. None breaks its public promise on a tuple of up to four elements.  |
| Search for a broken summary         |       21,881 queries | 1,290 accepted at some size. None is broken on an input of up to three elements.                                       |

The two searches confirm that `published_safe` and `query_sound` say
what I read in them. The theorems themselves cover every input.

## What the commits change

### `ee7a070`: checking and searching are separate

- **Checking a declaration no longer searches.** `certifyRecursive`
  returns "verified" or "unproved", or the problem found by the
  preliminary checks: a component that fails its own check, no
  direction listed, or a step with clauses of unequal widths. No input
  is tried.
- **Searching is a diagnostic.** `diagnoseRecursive` runs the check.
  When it is unproved, it tries a list of requests in order and returns
  the first that breaks the public promise by the checker's estimate.
  The estimate reads a hidden numeric body through its interface, so it
  can pass over a request whose run does break the promise. It never
  returns one whose run does not. The default list has 192 requests
  and, by the owner's decision, is the same for every program. A caller
  can supply another list.
- **A private hint.** For each direction the author may give a second
  range, used as the induction hypothesis in place of the public
  promise. The checker proves the hint by induction and proves that it
  lies inside the promise at every length. Callers get the public
  promise only.
- **The relation "always, once" has a visible body.** The five
  libraries of `RECURSIVE-TUPLES.md` now have no hidden body. The tag
  example of the composition note still has one.

### `c8fb19f`: queries

A query is a list of instructions. It works on rows. A row holds one
whole tuple, or one pair of tuples.

| Instruction    | Takes   | Gives                                         |
| -------------- | ------- | --------------------------------------------- |
| split with `R` | a whole | one pair for each answer of `R` run backwards |
| exchange       | a pair  | the same pair, its two parts swapped          |
| join with `R`  | a pair  | one whole for each answer of `R` run forwards |

Rotate is: split with append, exchange, join with append.

Each relation publishes, for each listed direction, its public promise
and a flag. The flag says: the length of the whole is the sum of the
lengths of the two parts. The checker of queries reads only that. For a
query and an input length it returns a summary: the layout of the rows,
their combined length when it is known, and bounds on their number.

## What the new theorems say

In plain words, with nothing left out.

For `ee7a070`:

- **`published_safe`.** No hypothesis. For every hint, library,
  declaration and request: if the checker returns bounds, the run has
  no fault, every tuple it returns is fully bound, and the number of
  answers is within the bounds. The bounds are the public promise
  (`published_interface`).
- **`refines_spec`.** The comparison of a hint with a promise is the
  same as "every count the hint allows, the promise allows, at every
  length", provided the hint allows some count at every length. A hint
  that passed the induction does.
- **`transparent_with`.** When every numeric body is visible and the
  preliminary checks pass: a declaration with hints is accepted exactly
  when, for each direction, the hint passes the induction on the real
  counts and lies inside the promise. With no hint, the promise must
  pass the induction itself. A hint on a direction that is not listed
  is refused.
- **`diagnostic_acceptance`, `first_witness`, `witness_sound`.** The
  search never changes whether a declaration is accepted. The request
  it returns is the first of the list that breaks the public promise by
  the checker's estimate, whatever the hint. Its run has only fully
  bound answers and a count outside the promise.
- **`shared_reports`.** When every numeric body is visible and the
  preliminary checks pass on both sides: two declarations with the same
  promises, whose bases give the same number of answers on every tuple
  and whose steps give the same number on every tuple of one element,
  get the same report, witness included, for any list of requests and
  the same hints. `dead_stable` applies it to the clause that never
  runs, and `append_spellings_agree` to the two steps of append.
- **`exact_hidden_counts_insufficient`.** The exactness theorem cannot
  be extended to hidden bodies whose interface gives an exact count.
  Two hidden generators each answer once, one with 1 and one with 2. A
  caller that keeps only 1 has different counts.
- **`agreement_with`** and **`no_finite_upper`** are the theorems of
  REVIEW-27, restated for any hint.

For `c8fb19f`:

- **`length_sound`, `length_exact`.** Take a relation whose components
  are certified in a direction and whose step has clauses of equal
  widths. A certified declaration has both. If the flag of that
  direction is set, every answer in it satisfies the length equation.
  When every numeric body is also visible, the flag is set exactly when
  every answer does.
- **`query_sound`.** No hypothesis. For every table of relations, query
  and input: if the summary has bounds, every row of the run has the
  stated layout and only bound elements, no row is a fault, the number
  of rows is within the bounds, and when the summary states a combined
  length every row has it.
- **`branch_isolation`, `continue_each`.** Running a query on several
  rows gives the rows of running it on each, one after the other.
- **`run_sequence`, `analyze_sequence`.** Running, or checking, one
  query after another is running, or checking, the two as one.
- **`query_erasure`.** The run of a query does not depend on promises,
  tables of modes or hints.
- **`interface_only`.** Two tables with the same published interfaces
  get the same summary. This holds by definition: the checker receives
  the interfaces and nothing else.
- **`rotate_inferred`, `rotate_twice_inferred`.** For every `n`, the
  summary of rotate is exactly `n+1` wholes of length `n`, and of
  rotate twice exactly `(n+1)²`.
- **`rotate_verified`, `rotate_order`.** For every tuple of length `n`,
  the run of rotate has `n+1` answers, each a fully bound tuple of
  length `n`. The answer number `i` is the tuple without its first `i`
  elements, followed by them. The second uses what append returns, not
  only its promises.

## What happened to the findings of REVIEW-27

| Finding of REVIEW-27                                      | At `c8fb19f`                                                                                                                                                |
| --------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 1. Rejected or unproved, depending on a dead clause       | Answered. The check does not search. The search uses a list that does not depend on the program, and `dead_stable` proves the two spellings get one report. |
| 2. A true promise can stay unproved                       | Answered for this case. The hint "no answer" proves the public "at most one" (`private_proof_public_bound`). See finding 1 for where a hint does not reach. |
| 3. A declared numeric relation is judged by its interface | Unchanged, by the owner's decision. `exact_hidden_counts_insufficient` shows that an exact interface would not be enough either.                            |
| 4. The exactness theorems and the note's libraries        | Answered. `unchanged` has a visible body, and `visible_libraries` and `example_invariants` apply the theorems to the five libraries.                        |
| 5. Smaller points                                         | Unchanged. The note repeats the cost.                                                                                                                       |

## Findings

### 1. A natural true promise that no hint can prove

Split off the last element of a tuple.

```text
R([], [e], [e])
R(a :: x, y, a :: z)  if  R(x, y, z)
```

Splitting `[1;2;3]` gives one answer, `[1;2]` and `[3]`. Every
nonempty tuple has exactly one such split (`one_last_element`), and the
empty tuple has none. So "at most one split" is true.

| Promise            | Verdict                                |
| ------------------ | -------------------------------------- |
| at most one split  | unproved, with each of 272 hints tried |
| at most `n` splits | verified                               |

(`a_true_promise_no_hint_proves`.)

The cause: the count is 0 at length 0 and 1 from length 1 on. A hint is
a pair of lines in the length, like a promise. To pass the induction
from length 0 to length 1, the largest count must grow by one. A line
that grows by one there grows by one everywhere, and cannot stay under
"at most one". This rules out every line, not only the 272 tried.

REVIEW-27's example of a true promise left unproved needed a step that
answers twice. This one is the ordinary "all but the last, and the
last". The same holds for "the last two" (`the_last_two_as_well`).

It travels into queries. "Move the last element to the front" is: split
with this relation, exchange, join with append. On a tuple of three
elements the summary promises 0 to 3 answers. The run has one
(`the_loose_count_travels`).

### 2. A false promise is rejected or unproved, depending on the constant

Stop on a leading `c`, and step on a leading `c`.

```text
R([], c :: y, c :: y)
R(c :: x, y, c :: z)  if  R(x, y, z)
```

Promised "at most one split". This is false: splitting `[c;c]` gives
two. The verdict of the diagnostic (`the_constant_decides_the_word`):

| `c`       | Verdict                      |
| --------- | ---------------------------- |
| 0, 1 or 2 | rejected, with `Split [c;c]` |
| 3, 4 or 7 | unproved                     |

The cause: the 192 default requests are made of the values 0, 1, 2 and
3 only, and 3 is never repeated (`the_default_requests`). A witness
that needs another value twice is not on the list. `rejectAt` finds it
when a caller supplies `Split [7;7]`.

This is the consequence of a recorded decision, not a defect of its
implementation. In REVIEW-27 the list followed the program and a dead
clause changed the word. The owner decided that the default list does
not depend on the program. Now renaming a constant changes the word.
The note says so and shows the case of 7. Nothing wrong is said in
either case, and the check itself, without the search, gives "unproved"
for all six.

So the question for the owner is which of the two is the verdict: the
check, with two words and one answer per relation, or the diagnostic,
with three words and a line that some arbitrary choice must draw.

The joins of the list are also thinner than its splits: the first
tuple is empty, or one or two copies of one value. A false promise on
joins that needs three elements is unproved (`witness_depth_limits` in
`Review27Checks.v`).

### 3. An ill-formed query gets three words

"Split, then split again" hands a pair to a split. That is wrong
whatever the input. The summary depends on the first split
(`an_ill_formed_query_has_three_words`):

| The first split         | Summary                |
| ----------------------- | ---------------------- |
| always answers (append) | wrong shape            |
| may give no answer      | uncertain path         |
| is proved to give none  | accepted, with no rows |

In the third row the query goes on with a join on entry 7 of the table,
which does not exist. It is accepted too.

This is sound: with no row, nothing runs and nothing faults. It follows
the rule of the numeric layer, "only what is reached counts". The note
states the rule for a missing mode. But a layout and a table index are
known before any run, unlike a value. A front end would refuse both
outright, and then the same wrong query would get one word.

### 4. A query is a pipeline on one value

What the layer does, it proves well: rotate has `n+1` answers of length
`n` for every `n`, from the public promises alone. Three limits are
worth stating plainly. The note and the README list them as open.

- **One value per row.** A row is a whole or a pair. A split can only
  be followed by an exchange or a join. Nothing can be kept aside while
  another part goes through a call, so "split, transform the second
  part, split the first part again" cannot be written.
- **Isolation by construction.** `branch_isolation` holds because rows
  are immutable ground values, each processed alone. It is a fact about
  concatenating lists. It says nothing yet about answers that share a
  variable, which is where isolation would be at risk.
- **One combined length.** After a relation that inserts a tag, the
  length is `n+1` and the summary forgets it. The next split then has a
  smallest count and no largest (`growing` in
  `TupleCompositionChecks.v`). The lengths of the two parts are never
  known separately, so a join whose count grows with its first part
  gets the two ends of the range.

### 5. Smaller points

- **`interface_only` is true by definition.** Its content comes from
  reading it with `query_sound`: a caller's summary stays valid when an
  implementation is replaced by another with the same interface. The
  note's sentence is accurate.
- **A hint is refused, never ignored.** Five hints all give "unproved"
  (`what_a_hint_cannot_do`): one with no largest count for a promise
  that has one, one on a direction that is not listed, one whose
  smallest count is below the promise's, a true one for a false
  promise, and safety alone for a promise with a count. So a wrong hint
  can turn a provable promise into an unproved one. The note says so.

<a id="the-replay-of-review-27"></a>**The replay of REVIEW-27.**
`sweeps/Review27.sh` runs the search of REVIEW-27's appendix with one
change: the relation "always, once" stays declared in that library, so
the candidates are the ones I tested. `Outcomes27.v` computes each
outcome with one certification for all requests, and `cached_outcome`
proves that this is the outcome of my definition. The totals are those
of REVIEW-27: 10,993 accepted, 57,887 rejected with a real witness,
3,192 unproved, nothing else. The single examples whose values changed
are restated in `Review27Checks.v`. `sweeps/Review26.sh` passes
unchanged.

## For the owner

1. Finding 1: decide whether a hint may say more than a line, for
   instance its counts at the first few lengths and a line after them.
   That form would cover "the last element" and "the last two".
2. Finding 2: decide which is the verdict, the check or the diagnostic.
   If the diagnostic, a list built from the constants of the program
   would not change under renaming. It would reverse the decision that
   the list does not depend on the program, and it would change when an
   unrelated constant is added. Any list leaves some false promises
   unproved.
3. Finding 3: decide whether a wrong layout and an unknown relation are
   errors of the query itself, refused whether reached or not.
4. Finding 4: the README's first open question, keeping a part aside
   across calls, is the step that would make this a query language. It
   is also where isolation stops being free.
5. Still open from earlier reviews: the demand policy under `One`, and
   how widely to state the sharing guarantee.

## Not checked

- `4bd8780` beyond the fact that its modules compile.
- The agent's replays and Machine comparison under Coq 8.16.1.
- The replays of REVIEW-24 and REVIEW-25. The modules they exercise are
  unchanged by these commits and compile in the full build.
- The proofs inside the new modules beyond their statements and the
  fact that they compile with no axiom.
- The cost of the check. The note repeats the figures of REVIEW-27. I
  did not measure them again.
- Queries of more than four instructions, and inputs of more than three
  elements, by search.
- The Machine on the relation of finding 1 and on the queries of
  finding 3. They are checked in Coq only.
- The rewriter of Essential Verse. Its behaviour is taken from funl's
  documents.
- The README beyond its new paragraphs, its links and its build recipe.

## Appendix: tests

Run from the root of the repository:

````sh
proofdir=$(mktemp -d)
cp experiments/checked-core/Mode*.v experiments/checked-core/Review2[4567]Checks.v \
  experiments/checked-core/Tuple*.v "$proofdir/"
block() {
  awk -v wanted="$1" '/^```coq$/ { seen++; on = (seen == wanted); next }
    /^```$/ { on = 0 } on' experiments/checked-core/REVIEW-28.md
}
block 1 > "$proofdir/Probes28.v"
block 2 > "$proofdir/Hints28.v"
block 3 > "$proofdir/Queries28.v"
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
  coqc Probes28.v
  coqc Hints28.v
  coqc Queries28.v
  coqchk -bytecode-compiler yes -silent Probes28 Hints28 Queries28
)
````

It prints `Closed under the global context` for the modules of the
commit and for the three files, and nothing else when it succeeds. The
whole recipe takes about twenty minutes under either version of Coq.
Most of it is `Hints28.v`, ten minutes, and `coqchk`, which computes
the searches a second time.

`Probes28.v`, the single programs of the findings:

```coq
(* REVIEW-28, part 1. The single programs of the findings.
   Compile after TupleCompositionChecks.v. Every example is closed by computation. *)
Require Import TupleCertificates TupleRecursiveChecks TupleRecursiveAgreement TuplePatternChecks.
Require Import ModeChecks ModeEvidence Review25Checks Review26Checks Review27Checks.
Require Import TupleRotate TupleCompositionSound TupleCompositionChecks.
Import ListNotations.

(* ---------------------------------------------------------------- Finding 1
   Split off the last element.

     R([], [e], [e])
     R(a :: x, y, a :: z)  if  R(x, y, z)

   A nonempty tuple has exactly one such split, and the empty tuple has none. *)
Definition lastOne promise :=
  Recur (TuplesOf usual oneElement) (copyAt 0) None (Some promise).
Theorem one_last_element a zs :
  runRecursive sameLib (lastOne safetyOnly) (Split (zs ++ [a]))
  = [Parts (ground zs) [Some a]].
Proof.
  cbn [runRecursive]. induction zs as [|b zs IH]; [reflexivity|].
  cbn [app traverse]. rewrite IH. destruct zs; reflexivity.
Qed.
Example no_last_element_of_nothing :
  runRecursive sameLib (lastOne safetyOnly) (Split []) = [].
Proof. reflexivity. Qed.

Definition atMostOneSplit := Between (Line 0 0) oneAnswer.
Definition atMostLength := Between (Line 0 0) (Line 0 1).
(* Every hint made of two lines with coefficients up to 3, or one with no largest count. *)
Definition smallLines := flat_map (fun a => map (Line a) [0;1;2;3]) [0;1;2;3].
Definition smallHints := map AtLeast smallLines ++
  flat_map (fun l => map (Between l) smallLines) smallLines.
Definition provesWith hint :=
  ok (certifyWith (Using None (Some hint)) sameLib (lastOne atMostOneSplit)).
Example a_true_promise_no_hint_proves :
  certifyRecursive sameLib (lastOne atMostOneSplit) = Problem Inconclusive /\
  length smallHints = 272 /\
  length (filter provesWith smallHints) = 0 /\
  (* the search finds no witness, as there is none *)
  diagnoseRecursive sameLib (lastOne atMostOneSplit) = (Problem Inconclusive, None) /\
  (* what is proved: at most as many splits as elements *)
  certifyRecursive sameLib (lastOne atMostLength) = exact 0.
Proof. vm_compute. repeat split. Qed.

(* The last two elements, swapped, behave the same: one split from length 2 on. *)
Definition lastTwo promise := Recur onlyTwo (copyAt 0) None (Some promise).
Definition provesTwoWith hint :=
  ok (certifyWith (Using None (Some hint)) swapLib (lastTwo atMostOneSplit)).
Example the_last_two_as_well :
  runRecursive swapLib (lastTwo safetyOnly) (Split [1;2;3;4])
    = [Parts (ground [1;2]) (ground [4;3])] /\
  certifyRecursive swapLib (lastTwo atMostOneSplit) = Problem Inconclusive /\
  length (filter provesTwoWith smallHints) = 0 /\
  certifyRecursive swapLib (lastTwo atMostLength) = exact 0.
Proof. vm_compute. repeat split. Qed.

(* Composed: move the last element to the front. *)
Definition lastEntry := Implement sameLib (lastOne atMostLength) noHints.
Definition lastFirst := [Invoke 1 Backward; Exchange; Invoke 0 Forward].
Example the_loose_count_travels :
  inferQuery [appendEntry; lastEntry] lastFirst 3
    = Flow Forward (Some 3) (Bounds 0 (Some 3)) /\
  runQuery [appendEntry; lastEntry] lastFirst [1;2;3] = [Built (ground [3;1;2])].
Proof. vm_compute. repeat split. Qed.

(* What a hint does and does not do, on append. Each line is unproved. *)
Example what_a_hint_cannot_do :
  (* a hint with no largest count, for a promise that has one *)
  certifyWith (Using None (Some (AtLeast splits))) appendLib appendRel = Problem Inconclusive /\
  (* a hint for a direction that is not listed *)
  certifyWith (Using (Some (exactlyLine oneAnswer)) (Some (exactlyLine splits))) appendLib
    (Recur (copyAt 0) (copyAt 0) (forwardMode appendRel) None) = Problem Inconclusive /\
  (* a hint whose smallest count is below the promise's *)
  certifyWith (Using None (Some (Between oneAnswer splits))) appendLib appendRel
    = Problem Inconclusive /\
  (* a true hint for a false promise *)
  certifyWith allCuts appendLib falseSplit = Problem Inconclusive /\
  (* safety alone as a hint for a count *)
  certifyWith (Using (Some safetyOnly) None) appendLib appendRel = Problem Inconclusive.
Proof. vm_compute. repeat split. Qed.

(* ---------------------------------------------------------------- Finding 2
   One false promise, its constant renamed.

     R([], c :: y, c :: y)
     R(c :: x, y, c :: z)  if  R(x, y, z)

   promised "at most one split". Splitting [c; c] gives two. *)
Definition stopAndStepOn c := diagnoseRecursive [guard c] (stop 0).
Example the_constant_decides_the_word :
  stopAndStepOn 0 = (Problem CountViolation, Some (Split [0;0])) /\
  stopAndStepOn 1 = (Problem CountViolation, Some (Split [1;1])) /\
  stopAndStepOn 2 = (Problem CountViolation, Some (Split [2;2])) /\
  stopAndStepOn 3 = (Problem Inconclusive, None) /\
  stopAndStepOn 4 = (Problem Inconclusive, None) /\
  stopAndStepOn 7 = (Problem Inconclusive, None) /\
  (* the check alone says the same for all six *)
  map (fun c => certifyRecursive [guard c] (stop 0)) [0;1;2;3;4;7]
    = repeat (Problem Inconclusive) 6 /\
  length (runRecursive [guard 7] (stop 0) (Split [7;7])) = 2 /\
  rejectAt [guard 7] (stop 0) (Split [7;7]) = true.
Proof. vm_compute. repeat split. Qed.
(* The values the default requests are made of. *)
Definition valuesOf q :=
  match q with Join xs ys => xs ++ ys | Split zs => zs end.
Example the_default_requests :
  length defaultRequests = 192 /\
  nodup Nat.eq_dec (flat_map valuesOf defaultRequests) = [3; 2; 1; 0] /\
  (* no request holds the value 3 twice *)
  forallb (fun q => count_occ Nat.eq_dec (valuesOf q) 3 <=? 1) defaultRequests = true.
Proof. vm_compute. repeat split. Qed.

(* ---------------------------------------------------------------- Finding 3
   "Split, then split again" hands a pair to a split, whatever the input. *)
Definition splitTwice := [Invoke 0 Backward; Invoke 0 Backward].
Example an_ill_formed_query_has_three_words :
  (* the first split always answers *)
  multiplicity (inferQuery [appendEntry] splitTwice 2) = Problem WrongShape /\
  (* the first split may give no answer *)
  multiplicity (inferQuery [optionalCuts] splitTwice 2) = Problem UncertainPath /\
  (* the first split is proved to give none. Entry 7 does not exist. *)
  multiplicity (inferQuery [noCuts] (splitTwice ++ [Invoke 7 Forward]) 2) = exact 0 /\
  runQuery [noCuts] (splitTwice ++ [Invoke 7 Forward]) [1;2] = [].
Proof. vm_compute. repeat split. Qed.

Print Assumptions one_last_element.
```

`Hints28.v`, the search for a hint that deceives:

```coq
(* REVIEW-28, part 2. A search for a declaration that is accepted with a
   private hint and whose run breaks the public promise. Compile after
   Review27Checks.v. It takes about six minutes. *)
Require Import TupleRecursiveChecks TupleRecursiveAgreement TupleCertificates TuplePatternChecks.
Require Import ModeChecks Review25Checks Review26Checks Review27Checks NArith.
Import ListNotations.

Definition library : list definition :=
  [unchanged; atMostOne (to 0 1); atMostOne (to 1 0); same].
(* Components: six lists of clauses each, under one loose table of promises,
   keeping the ones the tuple checker certifies. *)
Definition looseTable := [fwd 0 2; back 0 2].
Definition stepClauses : list (list clause) :=
  [[Pattern 0 0 Rest 0]; [Pattern 1 1 Rest 1]; [Pattern 1 1 End 3];
   [Pattern 0 0 Rest 0; Pattern 0 0 Rest 0]; [Pattern 1 1 Rest 1; Pattern 1 1 Rest 2]; []].
Definition baseClauses : list (list clause) :=
  [[Pattern 0 0 Rest 0]; [Pattern 0 0 End 0]; [Pattern 1 1 Rest 1]; [];
   [Pattern 0 0 Rest 0; Pattern 0 0 Rest 0]; [Pattern 0 0 End 0; Pattern 1 1 Rest 3]].
Definition certified clauses :=
  filter (fun d => ok (certifyTuples library d)) (map (TuplesOf looseTable) clauses).

(* 18 public promises and 34 hints. *)
Definition publicPromises := map AtLeast [Line 0 0; Line 1 0; Line 1 1] ++
  flat_map (fun l => map (Between l) [Line 0 0; Line 1 0; Line 1 1; Line 2 2; Line 4 0])
    [Line 0 0; Line 1 0; Line 0 1].
Definition hintLines := [Line 0 0; Line 1 0; Line 0 1; Line 1 1; Line 2 0; Line 2 2].
Definition hintRanges := map AtLeast [Line 0 0; Line 1 0; Line 1 1; Line 2 2] ++
  flat_map (fun l => map (Between l) [Line 0 0; Line 1 0; Line 1 1; Line 2 2; Line 0 1]) hintLines.
(* Five placements: the hint on the one listed direction, on both of two,
   on the second of two, and on a direction that is not listed. *)
Definition declarations :=
  flat_map (fun b => flat_map (fun h => flat_map (fun r => flat_map (fun i =>
    [(Recur b h (Some r) None, Using (Some i) None);
     (Recur b h None (Some r), Using None (Some i));
     (Recur b h (Some r) (Some r), Using (Some i) (Some i));
     (Recur b h (Some r) (Some r), Using None (Some i));
     (Recur b h None (Some r), Using (Some i) None)])
    hintRanges) publicPromises) (certified stepClauses)) (certified baseClauses).

(* Requests: for every tuple of up to four elements over 0, 1 and 7, two
   joins and the split. A direction that is not listed has no promise to keep. *)
Fixpoint tuplesUpTo (values:list nat) (n:nat) : list (list nat) :=
  match n with
  | 0 => [[]]
  | S k => tuplesUpTo values k ++ flat_map (fun l => map (fun a => a::l) values)
      (filter (fun l => length l =? k) (tuplesUpTo values k))
  end.
Definition requests :=
  flat_map (fun xs => [Join xs []; Join xs [0;7]; Split xs]) (tuplesUpTo [0;1;7] 4).

(* What the public promise means, written again here without the checker's definitions. *)
Definition inRange l (u:option nat) n :=
  (l <=? n) && match u with Some m => n <=? m | None => true end.
Definition bound w (a:solution) :=
  match w, a with
  | Forward, Built z => forallb present z
  | Backward, Parts p m => forallb present p && forallb present m
  | _, _ => false
  end.
Definition keeps h d q :=
  match inferWith h library d q with
  | Problem _ => true
  | Bounds l u => let t := runRecursive library d q in
      forallb (bound (wayOf q)) t && inRange l u (length t)
  end.

Definition accepted :=
  filter (fun c => ok (certifyWith (snd c) library (fst c))) declarations.
Definition neededTheHint (c:recursive * hints) := negb (ok (certifyRecursive library (fst c))).
Definition breaksItsPromise (c:recursive * hints) :=
  negb (forallb (keeps (snd c) (fst c)) requests).

Example no_hint_lets_a_broken_promise_through :
  (N.of_nat (length (certified baseClauses)), N.of_nat (length (certified stepClauses)),
   N.of_nat (length declarations), N.of_nat (length accepted),
   N.of_nat (length (filter neededTheHint accepted)),
   N.of_nat (length (filter breaksItsPromise accepted)))
  = (6, 6, 110160, 2116, 12, 0)%N.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions no_hint_lets_a_broken_promise_through.
```

`Queries28.v`, the search for a broken summary:

```coq
(* REVIEW-28, part 3. A search for a query whose summary the run breaks.
   Compile after TupleCompositionChecks.v. It takes a quarter of a minute. *)
Require Import TupleRotate TupleCompositionSound TupleCompositionChecks TupleRecursiveChecks.
Require Import TuplePatternChecks ModeChecks Review25Checks Review26Checks Review27Checks NArith.
Import ListNotations.

(* Nine relations: append, append with two bases, the bit flip, a relation
   that inserts a tag (listed both ways), the stopping rule, a step that
   answers twice, a relation certified with a hint, append with a dead
   clause, and append with loose promises and precise hints. *)
Definition tagBothWays := Recur tag (copyAt 1)
  (Some (exactlyLine (Line 2 0))) (Some (Between (Line 0 0) (Line 1 1))).
Definition entries : list tupleEntry :=
  [appendEntry; Implement appendLib twiceAppend noHints; Implement bitLib mapBits noHints;
   Implement [pick Declared; unchanged] tagBothWays noHints;
   Implement alphabet (stop 1) noHints; Implement appendLib duplicateEach noHints;
   Implement appendLib silentTwice zeroJoin; paddedAppend;
   Implement appendLib looseAppend precise].
(* The published interfaces, computed once. *)
Definition table := Eval vm_compute in map publish entries.
Lemma the_table_is_published : table = map publish entries.
Proof. vm_compute. reflexivity. Qed.

(* Queries: every sequence of instructions over the given relations. *)
Definition instructionsOver (ids:list nat) :=
  Exchange :: flat_map (fun i => [Invoke i Forward; Invoke i Backward]) ids.
Fixpoint sequencesUpTo (steps:list instruction) n : list query :=
  match n with
  | 0 => [[]]
  | S k => [] :: flat_map (fun p => map (fun i => i::p) steps) (sequencesUpTo steps k)
  end.
Fixpoint tuplesUpTo (values:list nat) (n:nat) : list (list nat) :=
  match n with
  | 0 => [[]]
  | S k => tuplesUpTo values k ++ flat_map (fun l => map (fun a => a::l) values)
      (filter (fun l => length l =? k) (tuplesUpTo values k))
  end.
Definition inputs := tuplesUpTo [0;1;7] 3.

(* What a summary means, written again here without the checker's definitions:
   every row has the stated layout, only bound elements and the stated total
   length when one is stated, and the number of rows is within the bounds. *)
Definition bound w (a:solution) :=
  match w, a with
  | Forward, Built z => forallb present z
  | Backward, Parts p m => forallb present p && forallb present m
  | _, _ => false
  end.
Definition rowFits w (total:option nat) a :=
  bound w a && match total with Some k => totalLength a =? k | None => true end.
Definition respects (s:summary) (rows:list solution) :=
  match multiplicity s with
  | Problem _ => true
  | Bounds l u => forallb (rowFits (layout s) (size s)) rows && (l <=? length rows) &&
      match u with Some m => length rows <=? m | None => true end
  end.
Definition broken p :=
  existsb (fun xs => negb (respects (analyzeQuery table p (length xs)) (runQuery entries p xs)))
    inputs.
Definition acceptedAtSomeSize p :=
  existsb (fun n => ok (multiplicity (analyzeQuery table p n))) [0;1;2;3].
Definition report queries :=
  (N.of_nat (length queries), N.of_nat (length (filter acceptedAtSomeSize queries)),
   N.of_nat (length (filter broken queries))).

Example no_summary_is_broken :
  (* up to three instructions over the nine relations *)
  report (sequencesUpTo (instructionsOver (seq 0 9)) 3) = (7240, 665, 0)%N /\
  (* exactly four instructions over five of them *)
  report (filter (fun p => length p =? 4) (sequencesUpTo (instructionsOver [0;2;3;4;8]) 4))
    = (14641, 625, 0)%N.
Proof. vm_compute. split; reflexivity. Qed.
Print Assumptions no_summary_is_broken.
```
