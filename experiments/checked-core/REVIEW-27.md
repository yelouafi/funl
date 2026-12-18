# Twenty-seventh review, of the answer to REVIEW-26 at 6cadab3

A check of what `6cadab3` changes in the recursive tuples:

- the run and its safety: [TupleTraversal.v](TupleTraversal.v);
- the count check: [TupleLines.v](TupleLines.v) and
  [TupleInduction.v](TupleInduction.v);
- rejection with a witness: [TupleWitness.v](TupleWitness.v);
- the public checker and its guarantees: the rewritten
  [TupleRecursion.v](TupleRecursion.v) and
  [TupleCertificates.v](TupleCertificates.v);
- [Review26Checks.v](Review26Checks.v), the replay
  [sweeps/Review26.sh](sweeps/Review26.sh) and the Machine comparison
  [scripts/checked-recursive.ts](../../scripts/checked-recursive.ts);
- the rewritten note [RECURSIVE-TUPLES.md](RECURSIVE-TUPLES.md) and the
  "Follow-up to Review 26" in
  [docs/departures.md](../../docs/departures.md#relational-experiment).

[REVIEW-26.md](REVIEW-26.md) covers the commit before.

The decisions recorded in `docs/departures.md` are the owner's. This
review takes them as given and checks that the Coq model does what they
say. `4bd8780` is still not reviewed, by the owner's choice. Its modules
are part of the build below and compile.

The short version:

- The commit builds under Coq 8.16.1 and 8.18.0 with no axiom.
- I found no soundness problem. A search over 72,072 declarations found
  no accepted promise that a run breaks, and no rejection whose witness
  is not a real counterexample.
- Every finding of REVIEW-26 is answered. The two spellings of append
  get one verdict, a relation whose count doubles can be certified as
  safe, "exactly one split" is proved where it is true, and a false
  promise is rejected with an input that shows it.
- What remains is about the line between "rejected" and "unproved". A
  false promise gets one word or the other depending on a clause that
  never runs (finding 1). A true promise can stay unproved (finding 2).
  A numeric relation with a declared interface is judged by the
  interface (finding 3). The exactness theorems do not cover the note's
  own libraries as written (finding 4).

I adopted nothing. The tests are in the [appendix](#appendix-tests).
Coq checks every total.

## Verified

- **Build.** The recipe of the README passes under Coq 8.16.1 and under
  8.18.0: 158 modules, 846 statements reported as closed under the
  global context, no axiom, and the kernel check `coqchk` passes.
- **The run is unchanged.** The definitions of `traverse` and
  `runRecursive` are, character for character, those of `b95daf1`. Only
  the checker and the form of a promise changed.
- **The note's recipe and "try" blocks.** The relational modules build
  alone with the recipe of
  [RELATIONAL-TARGETS.md](RELATIONAL-TARGETS.md#try-the-checker). The
  block of that note and the block of `RECURSIVE-TUPLES.md` print what
  the notes say (Coq 8.18.0).
- **The agent's replay.** `sweeps/Review26.sh` passes (Coq 8.18.0). See
  [the note on the replay](#the-replay-of-review-26).
- **The agent's Machine comparison.** 1,291 runs of seven recursive
  relations become Coq examples. They compile and pass `coqchk`
  (Coq 8.18.0). The answers and their order are the Machine's.
- **Links.** The 261 relative links and anchors of the three notes, the
  replay file, the README and `docs/departures.md` resolve.
- **The record of the decisions.** The block "Follow-up to Review 26" is
  implemented as written.
- **The notes against the Coq source.** Each claim that names a theorem
  or an example matches it. I found no sentence that says more than its theorem.

The tests of the appendix, at `6cadab3`:

| Test                                |                Size | Result                                                                                                                                    |
| ----------------------------------- | ------------------: | ----------------------------------------------------------------------------------------------------------------------------------------- |
| The single programs of the findings |          9 examples | Each verdict below is a closed Coq example. Four theorems prove that the programs compared run alike, or that the general theorems apply. |
| Search for a wrong verdict          | 72,072 declarations | 10,993 accepted: none breaks its promise. 57,887 rejected: every witness really breaks the promise. 3,192 unproved. No other outcome.     |

In the search, a declaration is a base, a step, one promise and one
direction. Each accepted one is run on every join of a tuple of up to
three elements with four middle tuples, and on every split of a tuple
of up to four. The search confirms that `recursive_sound` and
`recursive_witness` say what I read in them. The theorems themselves
cover every input.

## What the commit changes

The family of relations is the one of REVIEW-26. `B` and `H` are tuple
relations of the earlier layer.

```text
R([], y, z)           if B(y, z)
R(a :: x, y, b :: z)  if H([a], [b]), R(x, y, z)
```

Joining takes `x` and `y` and returns `z`. Splitting takes `z` and
returns every pair `x`, `y`. With `B` and `H` both "the two tuples are
equal", this is append.

**A promise now has four forms**, for each direction:

| Written                | Promise                                                      |
| ---------------------- | ------------------------------------------------------------ |
| nothing                | The direction cannot be called.                              |
| safety only            | The run ends, has no fault, and every answer is fully bound. |
| at least `l(n)`        | Safety, and at least `l(n)` answers.                         |
| between `l(n)`, `u(n)` | Safety, and at least `l(n)` and at most `u(n)` answers.      |

`l` and `u` are lines `a + b·n`, and `n` is the length of the tuple the
direction consumes.

**Safety needs no count.** It follows from the two components being
certified in that direction.

**A count is checked as an induction step**, on the inputs the recursion
really gives its components:

- `H` is judged on tuples of one element, the only ones it receives;
- when splitting, the base and the step are judged on the same rest of
  the tuple, so "the base succeeds on a leading 1, the step on a leading
  0" is seen as "at most one of the two";
- the clauses of `B` and `H` are read, whatever interval is written on
  them. A numeric relation they call is read through its interface when
  it is declared, and through its body when it is transparent.

**There are three verdicts.** Verified. Rejected, with a request whose
run breaks the promise. Unproved, when the induction step fails and no
sampled request breaks the promise.

## What the new theorems say

In plain words, with nothing left out.

- **`recursive_sound`.** No hypothesis, no fuel. For every request: if
  the checker returns bounds, the run has no fault, every tuple it
  returns is fully bound, and the number of answers is within the
  bounds. A bound with no largest count promises only the smallest.
- **`safe_from_components`.** If the base and the step are certified in
  a direction, every run in that direction has no fault and only fully
  bound answers. No count is assumed.
- **`recursive_witness`, `recursive_counterexample`.** When the checker
  rejects a count, it returns a request. That request is in a listed
  direction, its run has only fully bound answers, and the number of
  answers is outside the promise. Once the components are certified, a
  rejection of a count always comes with such a request.
- **`reject_at_sound`, `transparent_rejection`.** `rejectAt` tests a
  request the caller supplies. `true` means the run on that request
  breaks the promise. When every numeric body is visible, `rejectAt` is
  `true` exactly when the request breaks the promise.
- **`transparent_certificate`.** When every numeric body is visible and
  the preliminary checks pass (a direction is listed, the clauses of the
  step have equal widths, both components are certified in each listed
  direction): a declaration is accepted exactly when each listed promise
  passes the induction on the real counts. At length 0, the promise must
  contain the base's count: for every middle tuple when joining, on the
  empty tuple when splitting. For the step, let `b` be the number of
  answers of the base on the tuple `a :: t` when splitting (0 when
  joining), `h` the number of answers of the step on `a`, and `n` the
  length of `t`. It asks for `l(n+1) ≤ b + h·l(n)` and
  `b + h·u(n) ≤ u(n+1)`. This is not "every true promise is accepted".
  See finding 2.
- **`recursive_count_coherence`.** Same conditions. Two declarations
  with the same promises, whose bases give the same number of answers
  on every tuple and whose steps give the same number on every tuple of
  one element, are both accepted or both not accepted. It does not say
  that the one not accepted gets the same word.
- **`line_spec`.** Comparing two lines at one length, and their slopes,
  is the same as comparing them at that length and every greater one.
  This is what lets one case stand for all longer tuples. A case that
  stands for one length is compared at that length only.
- **`doubling_traces`, `beats_every_line`, `no_finite_upper`.** For
  append with a step that answers twice: joining gives `2^n` answers
  and splitting `2^(n+1) − 1`. Every line is exceeded at some length,
  so no promise with a largest count is accepted, in either direction.
- **`same_profiles`, `exclusive_stop`.** Two bases with the same set of
  possible counts at every length, of which one gives a relation with
  at most one split and the other does not. A check by length alone
  could not tell them apart.
- **`recursive_agreement`** is unchanged in what it says: if both
  directions are accepted, `z` is returned by joining `x` and `y` as
  many times as the pair `x`, `y` is returned by splitting `z`. It now
  also holds for promises with no largest count.

## What happened to the findings of REVIEW-26

| Finding of REVIEW-26                                  | At `6cadab3`                                                                                                                                                                        |
| ----------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 1. The spelling of a component can decide the verdict | Answered. Both steps of append verify the exact counts (`the_head_is_checked_on_singletons`). A base promised "0 to 1" no longer weakens the result. See finding 4 for the theorem. |
| 2. A relation whose count doubles gets no certificate | Answered. It is certified for safety, and for "at least `n+1`" splits. All 30 relations of my generated test are certified for safety in both directions.                           |
| 3. A count that depends on more than the length       | Answered for this case. "Exactly one split" is proved for the base that accepts only the empty rest (`one_split_is_proved`).                                                        |
| 4. A false promise reads "unproved"                   | Answered for small witnesses. "Exactly one split" for append is rejected with `Split [1]`. See finding 1 for the rest.                                                              |
| 5. Smaller points                                     | Unchanged, and the notes say so.                                                                                                                                                    |

Of the 71,280 candidate promises of REVIEW-26's search, 5,044 are now
accepted, against 628.

## Findings

### 1. A false promise is rejected or unproved, depending on a clause that never runs

Take append with a step that answers twice.

```text
R([], y, y)
R(a :: x, y, b :: z)  if  (b = a | b = a),  R(x, y, z)
```

Splitting a tuple of length `n` gives `2^(n+1) − 1` answers: 1, 3, 7,
15, 31. Two false promises (`a_false_promise_has_two_words`):

| Promise           | First fails at | Verdict                                     |
| ----------------- | -------------- | ------------------------------------------- |
| at most 14 splits | length 3       | rejected, with `Split [1;2;0]` (15 answers) |
| at most 15 splits | length 4       | unproved                                    |

The cause: when the induction step fails, the checker tries a fixed set
of small requests. When splitting, they go up to one element more than
the widest pattern of the base, and at least three elements. When
joining, the first tuple has at most two elements. A false promise that
first fails further out reads unproved. The same example shows it for
joins: "at most 3 answers" is rejected with a join of two elements, and
"at most 4" is unproved.

So the spelling of the base moves the line. Add to the base a clause
that reads three elements and never succeeds.

```text
R([], y, y)
R([], [p, q, r], [s, t, u])  if  fail
```

`the_two_bases_run_alike` proves that the two relations give the same
answers on every request. "At most 15 splits" is now rejected, with
`Split [1;2;3;0]` and its 31 answers
(`a_dead_clause_changes_the_word`).

Nothing wrong is ever said: a rejection always has a real witness, and
unproved claims nothing. `rejectAt` also lets a caller submit
`Split [1;2;3;0]` and get the rejection in both spellings. The note
says that samples can only disprove. But the owner asked that one
program not get two verdicts, and here the word depends on a clause
that cannot run. `recursive_count_coherence` does not cover this: it
speaks of acceptance only.

### 2. A true promise can stay unproved

A relation whose base never succeeds has no answer when joining,
whatever its step. "At most one answer" is true of it
(`silent_twice`, `silent_once`). The verdict depends on the step
(`a_true_promise_is_unproved`):

| Step               | "At most one answer when joining" |
| ------------------ | --------------------------------- |
| copies the element | verified                          |
| answers twice      | unproved                          |

The cause: the promise is used as its own induction hypothesis. "If the
rest has at most one answer and the step answers twice, the whole has
at most two", and two is more than one. The stronger promise "no
answer" proves itself: twice nothing is nothing.

The note gives this example. `transparent_certificate` describes
exactly this rule, and the two relations differ in their components, so
no theorem is contradicted. It is the usual limit of an induction on a
fixed statement, and it is where a reader will meet "unproved" on a
correct program.

### 3. A numeric relation with a declared interface is judged by the interface

This follows the owner's decision that such bodies stay private. Two
examples show what it costs.

The stopping rule of the note: stop on a leading 1, step on a leading 0.

```text
R([], 1 :: y, 1 :: y)
R(0 :: x, y, 0 :: z)  if  R(x, y, z)
```

It has at most one split. That is proved while the two guards have
visible bodies. With the same guards declared "0 to 1 answers" it is
unproved, and the variant that stops and steps on 0, which gives two
splits of `[0;0]`, is unproved too and no longer rejected
(`a_hidden_guard_hides_the_stopping_rule`). An interface says how many
answers, not on which values.

Append with the step `a = b`, the equality declared
(`a_declared_interval_decides`):

| Interface of the equality     | Exact counts of append |
| ----------------------------- | ---------------------- |
| exactly one answer            | verified               |
| 0 to 1 answers (true, looser) | unproved               |

So finding 1 of REVIEW-26 is closed for tuple clauses and for visible
numeric bodies. For a declared numeric relation the written interval
still decides, by design.

### 4. The exactness theorems do not cover the note's libraries as written

`transparent_certificate`, `recursive_count_coherence` and
`transparent_rejection` ask for a library in which every numeric body is
visible. The four libraries of the note each hold the declared relation
`unchanged`, "always, once" (`the_libraries_of_the_note`). So for
append, for its two spellings,
for the swapped rest and for the bit flip, the verdicts are computed
examples. The general theorems do not apply to them.

They do apply elsewhere:

- to the stopping rule as it stands (`the_stopping_rule_is_covered`);
- to append once `unchanged` has a visible body.
  `append_spellings_agree` then proves, from
  `recursive_count_coherence`, that the two spellings of the step get
  the same verdict for every pair of promises.

The note states the condition, so nothing is overclaimed. The gap is
small: a declared relation whose interface is exact loses nothing in
the computed examples, and the theorem could say so.

### 5. Smaller points

- **A component is still judged on every tuple.** The step `a = b`
  promised "exactly one answer" is false on the empty tuple, which the
  recursion never gives it. The declaration is rejected, with no
  request (`a_component_is_judged_on_every_tuple`). The note says that
  a failed component has its own report.
- **Cost grows with the number of different constants.** With a base
  that reads two elements, certifying takes 0.4 s with 8 more constants
  in the library and 7.5 s with 16 (`sixteen_constants`).
- **The family is still fixed syntax.** A recursive relation cannot be
  called from a query, a tuple pattern or another recursive relation.
  The note says so.

<a id="the-replay-of-review-26"></a>**The replay of REVIEW-26.**
`sweeps/Review26.sh` runs the appendix of REVIEW-26 with two changes.
The comparison with the Machine's counts reads the largest count as
optional. The search certifies each candidate once and reuses the
result for every request (`same_inference` proves the lookup equal to
`inferRecursive`). Both are fair. The single examples whose values
changed are restated in `Review26Checks.v`. Its totals: the 2,760
Machine runs agree, every accepted range contains every count of the
Machine, 22 of the 30 relations have an accepted range with a largest
count, the 8 others are the ones with a step that can answer twice, and
all 30 are certified for safety.

## For the owner

1. Finding 1: decide whether the search for a witness should look to a
   depth that does not depend on the clauses, or whether "unproved may
   be false" is recorded as it is. Any fixed depth leaves some false
   promises unproved.
2. Finding 2 is a limit to record. A way to state a stronger promise
   for the induction than the one published would remove this case.
3. Finding 3 follows a decision. It would change only if an interface
   could say on which values a relation succeeds.
4. Finding 4: either give `unchanged` a visible body, which would bring
   the four libraries of the note under the theorems, or state the
   theorems for declared relations with an exact interface.
5. Still open from earlier reviews: the demand policy under `One`, and
   how widely to state the sharing guarantee. The README lists
   composing a split with another goal as open.

## Not checked

- `4bd8780` beyond the fact that its modules compile.
- The agent's replay and Machine comparison under Coq 8.16.1.
- The replays of REVIEW-24 and REVIEW-25. The modules they exercise are
  unchanged by this commit and compile in the full build.
- The proofs inside the new modules beyond their statements and the
  fact that they compile with no axiom, except `TupleInduction.v`.
- Bases that read more than three elements, steps with a clause wider
  than two, and libraries with more than nine numeric relations.
- The Machine on the relations of finding 1. They are compared in Coq
  only.
- The rewriter of Essential Verse. Its behaviour is taken from funl's
  documents.
- The README beyond its new paragraphs, its links and its build recipe.

## Appendix: tests

Run from the root of the repository:

````sh
proofdir=$(mktemp -d)
cp experiments/checked-core/Mode*.v experiments/checked-core/Review2[456]Checks.v \
  experiments/checked-core/Tuple*.v "$proofdir/"
block() {
  awk -v wanted="$1" '/^```coq$/ { seen++; on = (seen == wanted); next }
    /^```$/ { on = 0 } on' experiments/checked-core/REVIEW-27.md
}
block 1 > "$proofdir/Probes27.v"
block 2 > "$proofdir/Search27.v"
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
  coqc TupleWitness.v
  coqc TupleRecursion.v
  coqc TupleCertificates.v
  coqc TupleRecursiveAgreement.v
  coqc TupleRecursiveChecks.v
  coqc Review26Checks.v
  coqc Probes27.v
  coqc Search27.v
  coqchk -bytecode-compiler yes -silent Probes27 Search27
)
````

It prints `Closed under the global context` for the modules of the
commit and for the two files, and nothing else when it succeeds. The
whole recipe takes about forty minutes under either version of Coq: two
for the modules of the commit, a quarter of a minute for `Probes27.v`,
seventeen for `Search27.v`, and as long again for `coqchk`, which
computes the search a second time.

`Probes27.v`, the single programs of the findings:

```coq
(* REVIEW-27, part 1. The single programs of the findings.
   Compile after Review26Checks.v. Every example is closed by computation. *)
Require Import TupleCertificates TupleRecursiveChecks TupleRecursiveAgreement TuplePatternChecks.
Require Import ModeChecks ModeEvidence Review25Checks Review26Checks.
Import ListNotations.

(* ---------------------------------------------------------------- Finding 1
   A false promise is rejected or unproved, depending on how far the default
   search looks, and that follows the widest pattern of the base.

   The step has two answers for each element (twoHeads). Joining a tuple of
   length n gives 2^n answers and splitting gives 2^(n+1) - 1. *)
Definition never := Def Transparent
  [Spec [true;true;true;false;false;false] 0 (Some 0);
   Spec [false;false;false;true;true;true] 0 (Some 0)] Fail.
Definition deadLib := [unchanged; never].
(* The same base with one more clause, three elements wide, that never succeeds. *)
Definition paddedBase := TuplesOf [fwd 1 1; back 1 1]
  [Pattern 0 0 Rest 0; Pattern 3 3 End 1].
Definition atMostSplits base u :=
  Recur base twoHeads None (Some (Between oneAnswer (Line u 0))).
Definition atMostJoins u :=
  Recur (copyAt 0) twoHeads (Some (Between oneAnswer (Line u 0))) None.
Definition splitsOf d zs := length (runRecursive deadLib d (Split zs)).
Definition joinsOf d xs := length (runRecursive deadLib d (Join xs [])).

Example a_false_promise_has_two_words :
  (* "at most 14 splits" fails at length 3, inside the search *)
  diagnoseRecursive deadLib (atMostSplits (copyAt 0) 14)
    = (Problem CountViolation, Some (Split [1;2;0])) /\
  splitsOf (atMostSplits (copyAt 0) 14) [1;2;0] = 15 /\
  (* "at most 15 splits" first fails at length 4, outside it *)
  diagnoseRecursive deadLib (atMostSplits (copyAt 0) 15) = (Problem Inconclusive, None) /\
  splitsOf (atMostSplits (copyAt 0) 15) [1;2;3;0] = 31 /\
  rejectAt deadLib (atMostSplits (copyAt 0) 15) (Split [1;2;3;0]) = true /\
  (* the same when joining: "at most 3" fails at length 2, "at most 4" at length 3 *)
  diagnoseRecursive deadLib (atMostJoins 3) = (Problem CountViolation, Some (Join [1;1] [])) /\
  joinsOf (atMostJoins 3) [1;1] = 4 /\
  diagnoseRecursive deadLib (atMostJoins 4) = (Problem Inconclusive, None) /\
  joinsOf (atMostJoins 4) [1;1;1] = 8.
Proof. vm_compute. repeat split. Qed.

Example a_dead_clause_changes_the_word :
  certifyTuples deadLib paddedBase = exact 0 /\
  diagnoseRecursive deadLib (atMostSplits (copyAt 0) 15) = (Problem Inconclusive, None) /\
  diagnoseRecursive deadLib (atMostSplits paddedBase 15)
    = (Problem CountViolation, Some (Split [1;2;3;0])).
Proof. vm_compute. repeat split. Qed.

Lemma the_dead_clause_never_answers w xs u :
  offerBase deadLib (atMostSplits paddedBase u) w xs
  = offerBase deadLib (atMostSplits (copyAt 0) u) w xs.
Proof. destruct w; destruct xs as [|a [|b [|c [|e t]]]]; reflexivity. Qed.
Theorem the_two_bases_run_alike u q :
  runRecursive deadLib (atMostSplits paddedBase u) q
  = runRecursive deadLib (atMostSplits (copyAt 0) u) q.
Proof.
  destruct q as [xs ys|xs]; cbn [runRecursive].
  - induction xs as [|a xs IH]; cbn [traverse];
      [apply the_dead_clause_never_answers|]. rewrite IH. reflexivity.
  - induction xs as [|a xs IH]; cbn [traverse];
      [apply the_dead_clause_never_answers|].
    rewrite IH, the_dead_clause_never_answers. reflexivity.
Qed.

(* ---------------------------------------------------------------- Finding 2
   A true promise can stay unproved. The base never succeeds, so joining has
   no answer, whatever the step. "At most one answer" is true of both. *)
Definition silent step :=
  Recur (TuplesOf [fwd 0 0] []) step (Some (Between (Line 0 0) oneAnswer)) None.
Example a_true_promise_is_unproved :
  diagnoseRecursive appendLib (silent twoHeads) = (Problem Inconclusive, None) /\
  diagnoseRecursive appendLib (silent (copyAt 0)) = (exact 0, None).
Proof. vm_compute. repeat split. Qed.
Theorem silent_twice xs y : runRecursive appendLib (silent twoHeads) (Join xs y) = [].
Proof.
  cbn [runRecursive]. induction xs as [|a xs IH]; [reflexivity|].
  cbn [traverse]. rewrite IH. reflexivity.
Qed.
Theorem silent_once xs y : runRecursive appendLib (silent (copyAt 0)) (Join xs y) = [].
Proof.
  cbn [runRecursive]. induction xs as [|a xs IH]; [reflexivity|].
  cbn [traverse]. rewrite IH. reflexivity.
Qed.

(* ---------------------------------------------------------------- Finding 3
   A numeric relation with a declared interface is judged by the interface. *)
(* The stopping rule of the note, with the two guards declared. *)
Definition hiddenGuard n := Def Declared [io 0 1; oi 0 1] (to n n).
Definition hiddenAlphabet := [hiddenGuard 0; hiddenGuard 1].
Example a_hidden_guard_hides_the_stopping_rule :
  (* stop on 1, step on 0: at most one split, proved while the guards are visible *)
  diagnoseRecursive alphabet (stop 1) = (exact 0, None) /\
  diagnoseRecursive hiddenAlphabet (stop 1) = (Problem Inconclusive, None) /\
  (* stop on 0, step on 0: two splits of [0;0], rejected only while visible *)
  diagnoseRecursive alphabet (stop 0) = (Problem CountViolation, Some (Split [0;0])) /\
  diagnoseRecursive hiddenAlphabet (stop 0) = (Problem Inconclusive, None) /\
  (* what the interfaces alone support *)
  certifyRecursive hiddenAlphabet
    (Recur (starts 1) (starts 0) None (Some (Between (Line 0 0) splits))) = exact 0.
Proof. vm_compute. repeat split. Qed.
(* Append with "a = b" as its step, the equality declared with two interfaces. *)
Definition declaredEqual l := Def Declared [io l 1; oi l 1; ii 0 1] (Eq x y).
Definition appendOver modes := Recur (copyAt 0) (TuplesOf usual oneElement)
  (Some (fst modes)) (Some (snd modes)).
Definition exactCounts := (exactlyLine oneAnswer, exactlyLine splits).
Definition looseCounts := (Between (Line 0 0) oneAnswer, Between oneAnswer splits).
Example a_declared_interval_decides :
  certifyRecursive [unchanged; declaredEqual 1] (appendOver exactCounts) = exact 0 /\
  diagnoseRecursive [unchanged; declaredEqual 0] (appendOver exactCounts)
    = (Problem Inconclusive, None) /\
  certifyRecursive [unchanged; declaredEqual 0] (appendOver looseCounts) = exact 0.
Proof. vm_compute. repeat split. Qed.

(* ---------------------------------------------------------------- Finding 4
   The exactness theorems ask for a library whose bodies are all visible. *)
Example the_libraries_of_the_note :
  map visible appendLib = [Declared] /\
  map visible sameLib = [Declared; Transparent] /\
  map visible swapLib = [Declared; Transparent; Transparent] /\
  map visible bitLib = [Transparent; Transparent; Declared] /\
  map visible alphabet = [Transparent; Transparent].
Proof. vm_compute. repeat split. Qed.
(* They apply to the stopping rule as it stands. *)
Example the_stopping_rule_is_covered :
  ok (certifyRecursive alphabet (stop 1)) = true <-> claimsHold alphabet (stop 1).
Proof. apply transparent_certificate; [repeat constructor|reflexivity]. Qed.
(* They apply to append once the relation "always, once" has a visible body:
   the two spellings of the step get the same verdict for every pair of promises. *)
Definition openUnit := Def Transparent [Spec [] 1 (Some 1)] Skip.
Definition openLib := [openUnit; same].
Definition copyStep f b := Recur (copyAt 0) (copyAt 0) f b.
Definition elementStep f b := Recur (copyAt 0) (TuplesOf usual oneElement) f b.
Theorem append_spellings_agree f b :
  ok (prerequisites openLib (copyStep f b)) = true ->
  ok (certifyRecursive openLib (copyStep f b))
  = ok (certifyRecursive openLib (elementStep f b)).
Proof.
  intro P. apply recursive_count_coherence.
  - repeat constructor.
  - exact P.
  - repeat constructor.
  - destruct f, b; try discriminate; vm_compute; reflexivity.
  - intros []; reflexivity.
  - intros w r _. split; [reflexivity|]. intro a. destruct w; reflexivity.
Qed.

(* ------------------------------------------------------------ Smaller points *)
(* A component whose promise is false only where the recursion never looks:
   "a = b" promised exactly one answer, false on the empty tuple. *)
Example a_component_is_judged_on_every_tuple :
  diagnoseRecursive sameLib
    (appendBy [fwd 1 1; back 1 1] (Some (exactlyLine oneAnswer)) None)
  = (Problem CountViolation, None).
Proof. vm_compute. reflexivity. Qed.
(* Cost. The base of swappedSuffix reads two elements. With 16 more constants
   in the library this line takes several seconds, with 8 a fraction of one. *)
Definition moreConstants n := swapLib ++ map guard (seq 0 n).
Example sixteen_constants :
  certifyRecursive (moreConstants 16) swappedSuffix = exact 0.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions the_two_bases_run_alike.
Print Assumptions silent_twice.
Print Assumptions silent_once.
Print Assumptions the_stopping_rule_is_covered.
Print Assumptions append_spellings_agree.
```

`Search27.v`, the search:

```coq
(* REVIEW-27, part 2. A search for a declaration that the recursive checker
   accepts and whose run breaks the promise, and for a rejection whose witness
   does not break it. Compile after Review26Checks.v. It takes about twenty
   minutes. *)
Require Import TupleCertificates TupleRecursiveChecks TupleRecursiveAgreement TuplePatternChecks.
Require Import ModeChecks Review25Checks Review26Checks NArith.
Import ListNotations.

(* Nine numeric relations. Three have a declared interface: pick, and the last two. *)
Definition twiceEqual := Def Transparent [io 2 2; oi 2 2; ii 0 2] (Or (Eq x y) (Eq x y)).
Definition hiddenStep := Def Declared [io 0 1; oi 0 1; ii 0 1] (to 0 1).
Definition hiddenEqual := Def Declared [io 1 1; oi 1 1; ii 0 1] (Eq x y).
Definition library : list definition :=
  [unchanged; atMostOne (to 0 1); atMostOne (to 1 0); same; twiceEqual;
   pick Declared; cross; hiddenStep; hiddenEqual].

(* Components: every list of clauses under every table of promises, keeping
   the ones the tuple checker certifies. *)
Definition tables : list (list contract) :=
  [[fwd 1 1; back 1 1]; [fwd 0 1; back 0 1]; [fwd 0 2; back 0 2]; [fwd 2 2; back 2 2];
   [Spec [true;false] 0 None; Spec [false;true] 0 None]].
Definition stepClauses : list (list clause) :=
  [[Pattern 0 0 Rest 0]; [Pattern 1 1 Rest 1]; [Pattern 1 1 End 3]; [Pattern 1 1 Rest 4];
   [Pattern 0 0 End 0]; [Pattern 1 1 Rest 1; Pattern 1 1 Rest 2];
   [Pattern 0 0 Rest 0; Pattern 1 1 End 3];
   (* a clause two elements wide never fits the one element a step receives *)
   [Pattern 2 2 Rest 6; Pattern 1 1 Rest 3]; [Pattern 1 1 End 7]; [Pattern 1 1 End 8]].
Definition baseClauses : list (list clause) :=
  [[Pattern 0 0 Rest 0]; [Pattern 0 0 End 0]; [Pattern 1 1 Rest 1]; [Pattern 0 1 Rest 5];
   [Pattern 0 0 Rest 0; Pattern 0 0 Rest 0]; [Pattern 0 0 End 0; Pattern 1 1 Rest 3];
   (* bases that read two elements, or stop at one exact length *)
   [Pattern 2 2 Rest 6]; [Pattern 2 2 End 6; Pattern 1 1 Rest 2];
   [Pattern 1 1 End 1; Pattern 2 2 Rest 6]; [Pattern 1 1 Rest 7];
   [Pattern 0 0 End 0; Pattern 1 1 End 8; Pattern 2 2 End 6]].
Definition certified clauses := filter (fun d => ok (certifyTuples library d))
  (flat_map (fun r => map (fun t => TuplesOf t r) tables) clauses).

(* Promises: 9 with no largest count (the first is safety alone) and 30 with one. *)
Definition lines := flat_map (fun a => map (Line a) [0;1;2]) [0;1;2].
Definition ranges := map AtLeast lines ++
  flat_map (fun l => map (Between l) [Line 0 0; Line 1 0; Line 1 1; Line 2 1; Line 0 2; Line 2 2])
    [Line 0 0; Line 1 0; Line 1 1; Line 0 1; Line 2 2].
Definition declarations := flat_map (fun b => flat_map (fun h => flat_map (fun r =>
  [(Recur b h (Some r) None, Forward); (Recur b h None (Some r), Backward)]) ranges)
  (certified stepClauses)) (certified baseClauses).

(* Requests: every join of a tuple of up to three elements over 0, 1 and 7
   with four middle tuples, and every split of a tuple of up to four. *)
Fixpoint tuplesUpTo (values:list nat) (n:nat) : list (list nat) :=
  match n with
  | 0 => [[]]
  | S k => tuplesUpTo values k ++ flat_map (fun l => map (fun a => a::l) values)
      (filter (fun l => length l =? k) (tuplesUpTo values k))
  end.
Definition requests w :=
  match w with
  | Forward => flat_map (fun xs => map (Join xs) [[]; [0]; [1;7]; [0;1;7]]) (tuplesUpTo [0;1;7] 3)
  | Backward => map Split (tuplesUpTo [0;1;7] 4)
  end.

(* What a promise means, written again here without the checker's definitions. *)
Definition inRange l (u:option nat) n :=
  (l <=? n) && match u with Some m => n <=? m | None => true end.
Definition bound w (a:solution) :=
  match w, a with
  | Forward, Built z => forallb present z
  | Backward, Parts p m => forallb present p && forallb present m
  | _, _ => false
  end.
Definition keeps d q :=
  match inferRecursive library d q with
  | Problem _ => true
  | Bounds l u => let t := runRecursive library d q in
      forallb (bound (wayOf q)) t && inRange l u (length t)
  end.

(* 0: accepted, and the promise holds on every request.
   1: accepted, and some request breaks it.
   2: rejected, and the witness is in a listed direction, has only fully bound
      answers and a count outside the promise.
   3: rejected, and the witness is not such a request.
   4: unproved.
   5: anything else. *)
Definition outcome (c:recursive * way) : nat :=
  let '(d,w) := c in
  match diagnoseRecursive library d with
  | (Bounds _ _, _) => if forallb (keeps d) (requests w) then 0 else 1
  | (Problem CountViolation, Some q) =>
      match claimFor d (wayOf q) with
      | None => 3
      | Some r => let t := runRecursive library d q in
          if forallb (bound (wayOf q)) t &&
             negb (inRange (atSize (minimum r) (sizeOfCall q)) (upperAt r (sizeOfCall q)) (length t))
          then 2 else 3
      end
  | (Problem Inconclusive, None) => 4
  | _ => 5
  end.
Definition tally :=
  let outcomes := map outcome declarations in
  map (fun k => N.of_nat (length (filter (Nat.eqb k) outcomes))) [0;1;2;3;4;5].

Example no_accepted_promise_is_broken_and_every_witness_is_real :
  (N.of_nat (length (certified baseClauses)), N.of_nat (length (certified stepClauses)),
   N.of_nat (length declarations), tally)
  = (33, 28, 72072, [10993; 0; 57887; 0; 3192; 0])%N.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions no_accepted_promise_is_broken_and_every_witness_is_real.
```
