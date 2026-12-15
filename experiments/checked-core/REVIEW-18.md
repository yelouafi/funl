# Eighteenth review, of the model at c26ab39

A check of [REVIEW-17-RESPONSE.md](REVIEW-17-RESPONSE.md) with
[INTERFACE.md](INTERFACE.md), [ORDERED-ANSWERS.md](ORDERED-ANSWERS.md),
the revised [DISCIPLINE.md](DISCIPLINE.md) and twenty-two new modules.
[REVIEW.md](REVIEW.md) to [REVIEW-17.md](REVIEW-17.md) cover the earlier
models.

The push does two things. It gives the four-class judgment of `c7e06bc`
(the baseline, `CheckedCore`) a finite interface with a decidable
equality. It adds a second checker (the candidate, `OrderedCore`) that
reads the same interface a second way and knows the class of the first
answer a consumer sees. The evaluator, the frozen checker and the baseline
judgment are unchanged.

The short version:

- The response is accurate. No theorem claims more than its statement, and
  nothing unsound was found in either checker.
- The candidate is a real gain in coherence. In a family of 1,742 small
  programs, the pairs with equal runs and different verdicts go from 3,340
  to 8.
- The candidate is defined by its algorithm. It has no rules yet, so it is
  not ready to be the definition.
- The equality of interfaces is proved decidable, and the procedure does
  not finish on small pairs that contain a call.
- There is one new source of "same runs, different verdict", present in
  both checkers: a collector rounds the class of its answer.
- Three new choices are the owner's. The documents mark them, and the
  five of REVIEW-17, as provisional.

Every Coq claim below that is not already in the model is in the appendix
unless the text says otherwise.

## Verified

- The ninety-five modules compile under Coq 8.16.1. `coqchk -silent`
  passes on each. All 575 `Print Assumptions` report `Closed under the
  global context`, 76 of them new. There is no `Admitted` and no axiom.
- Every module that existed at `c7e06bc` is byte-identical.
- `npm run test:checked-core` reports 131 exact matches and 4 expected
  differences, as the response says.
- Under Coq 8.18.0 one proof needs a one-line change (finding 7). With
  it, the ninety-five modules compile there too.
- The appendix below compiles under Coq 8.16.1 and under 8.18.0, with
  19 closed `Print Assumptions`. `coqchk` passes on it.

## The response is accurate

Each row of the two tables is as strong as its prose. Notes on scope, none
of which is an overclaim:

- `checkSame_iff` decides `sameTables`, which quantifies over every
  consumer table, including intervals no expression produces. The response
  says so.
- `no_fixed_probes` is about the baseline. Its two searches are equal in
  the candidate at both observations (`probes_witness_collapses`), as the
  response anticipates. Whether a fixed list of probes suffices for the
  candidate is open.
- `ordered_retains` has no validity premise, where `retains_typings`
  needed one. That is a small improvement the response does not claim.
- The approval counts, 438 to 444 of 868 and 834 to 870 of 1,925, are
  `approval_counts` in the model.

Findings 4 and 5 of REVIEW-17 are answered. `ClassUnfold.unfolding_preserves`
is now a theorem, and the seven extra laws are in `coherence23` and in
`ordered_coherence`. The five choices of finding 1 are marked provisional
in DISCIPLINE.md and in [docs/departures.md](../../docs/departures.md),
which keeps the model under "Separate research model".

## The two questions of the response

**1. A pair that the observations distinguish and no source client can.**
I found none. For the first observation there are 16 possible fronts per
class of input, so 65,536 demands, and every one is the first observation
of a closed source consumer (`demands_realised`, exhaustive). A difference
at the first observation is therefore always visible to `One (Then e c)`
for some source `c`. For the full observation I have only an argument: the
two ends of an interval are computed independently, so an inconsistent
interval should not separate what consistent ones do not. Rows with a
maximum of zero were not examined.

**2. A useful ordering law that fails after a filter, a binder or a
call.** The natural laws about `One` hold, for every `a`, `b`, contract
and context, with their run halves:

| Law                                     | Typing             | Runs              |
| --------------------------------------- | ------------------ | ----------------- |
| `One (Then a (One b)) = One (Then a b)` | `first_then_first` | `then_first_runs` |
| `One (Or (One a) b) = One (Or a b)`     | `first_or_first`   | `or_first_runs`   |
| `One (Or a (One b)) = One (Or a b)`     | `first_or_first_r` | `or_first_runs_r` |

Two laws with equal runs do fail, after a filter, after a call and under a
binder. The cause is not order. It is finding 3, and it says what to add:
a finer category at a collector, not a longer sequence.

## What improved

- **Same runs, same verdict.** The family of REVIEW-17 extended with `One`
  over every binary term of one operator has 1,742 expressions and 16,946
  pairs with equal runs on the fingerprint. The baseline tables differ on
  3,340 of them. The candidate differs on 8. No pair in the family is
  equal for the baseline and different for the candidate
  (`ordered_search`, a test). The 8 all involve `Each` or an element
  taken from a tuple, which is the tuple limit.
- **Finding 4 of REVIEW-17.** `mixedViaFirst` and `mixedAnswers` have
  equal candidate interfaces (`mixed_filter` in the model, and
  `decision_small`).
- **The interface is data.** `interface_correct`, `compile_context` and
  `report_typing` make the map of REVIEW-17 a finite object that composes
  without the source. This holds whatever becomes of the equality
  procedure.
- **Nothing lost,** as a theorem (`ordered_retains`).

## Findings

### 1. The equality procedure does not finish on small pairs

`checkSame` and `orderedEqual` are correct by `checkSame_iff` and
`orderedEqual_iff`. In practice:

| Pair                                                           | Result        |
| -------------------------------------------------------------- | ------------- |
| Two literals swapped in `Or`                                   | 3 s           |
| Three literals regrouped in `Or`                               | 11 s          |
| Two free locals swapped in `Or`                                | 37 s          |
| Three free locals regrouped in `Or`                            | none in 100 s |
| `Or Input Self` against `Or Self Input`                        | none in 60 s  |
| `Then Self Input` against `Then Self (Or Input (Fail Number))` | none in 60 s  |
| The same after `Each`                                          | none in 60 s  |
| `Or (Or Input Self) Inc` against `Or Input (Or Self Inc)`      | none in 300 s |
| A call followed by an `Or`, under `B 2 (Some 3)` and larger    | none in 100 s |

Of 26 pairs in one run, 9 did not finish in 100 s. The row of 300 s is a
single instance of `orAssoc`, which `coherence` proves for all operands.
The timings are not in the appendix. `decision_small` has six pairs that do
finish.

The response claims no efficiency bound, so this is not an overclaim. It
is a question of proportion. The decision is about 525 lines in
`CircuitDecision`, `CountObservation` and `FiniteObservation`. It buys the
statement "equality of interfaces is decidable" and no procedure one can
run. The representation and composition theorems do not depend on it.

### 2. The candidate has no rules

`OrderedTyped q G x e claim` is defined as: the circuit interpretation
accepts on every matching assignment. The response says so. The
consequences:

- `checkOrdered_exact` states that two algorithms agree, the shared
  analysis and the circuit interpretation. It is not a completeness
  theorem against an independent definition, as `decide_typing` is for
  the baseline.
- A rejection has no explanation other than the computation. For the
  baseline, a rejection means no derivation exists.
- `ordered_sound` is unaffected. It relates the interpretation to the
  evaluator directly.

A judgment in the style of `Derive`, with a front beside each effect and
one rule per case of `scan`, looks direct: priority for `Or`,
possibilities for `Cases`, repetition for a call. I did not attempt it,
and "looks direct" is an argument on paper. Until it exists the baseline
is the only one of the two with a definition a person can read.

### 3. A collector rounds the class of its answer

A category is one of seven: four exact classes and three shapes. It
cannot say "zero or the empty tuple". Let

```
d      := Cases s Input (Cases s Input t0)
client := Then FilterNum (Cases s Input bad)
```

`d` answers `0` on the inputs 0 and 1 and the empty tuple on every larger
number. It always gives exactly one answer, so `One d` and `d` have the
same runs (`one_d_runs`). The client is safe on `0` and on a tuple and
faults on a positive number. Then (`collector_rounding`):

|                       | Baseline | Candidate |
| --------------------- | -------- | --------- |
| `Then d client`       | accepted | accepted  |
| `Then (One d) client` | rejected | rejected  |

Without `One`, the consumer is consulted separately on the zero answer
and on the tuple answer. `One` first joins the two into a category, which
is `Group Any`, and the consumer is then consulted on a positive number
that never arrives.

The same rounding breaks `One (Then (One a) b) = Then (One a) (One b)`,
which has equal runs for every `a` and `b`, after a call and under a
binder (`rounding_after_call`). It also keeps one spelling of an
undemanded fault rejected (`still_rejected`).

This is not depth, order, call agreement or tuple length. It is a fifth
place where precision stops, and unlike the others it has no short rule a
programmer could be told: wrapping an expression of one answer in `One`
changes the verdict. A category that is a set of the four classes, fifteen
instead of seven, would join exactly at a collector and would make this
instance equal. That is a suggestion on paper. Its effect on the laws, on
the circuits and on cost was not examined.

### 4. Order sharpens one side of a pair

`One (Or n1 t0)` and `One (Or viaEach t0)`, where `viaEach` takes the
only element of `[1]`, have equal runs and equal baseline tables. Before a
client that faults on zero (`order_introduces`):

|                       | Baseline | Candidate |
| --------------------- | -------- | --------- |
| `One (Or n1 t0)`      | rejected | accepted  |
| `One (Or viaEach t0)` | rejected | rejected  |

The baseline was coherent here by being imprecise on both. The candidate
knows the first answer is the literal, which is positive, and knows only
"a number" about the element. The pair is outside the family of the
search, which is why the count of such pairs there is zero. The cause is
the tuple limit and not a defect of the ordering. It is the effect
REVIEW-17 described for depth: precision that stops somewhere creates a
boundary where there was none.

### 5. Three choices are the owner's

| Choice                                                       | In the candidate         |
| ------------------------------------------------------------ | ------------------------ |
| Is the first-answer reading part of the definition?          | Yes                      |
| Is code after a guaranteed first answer inside `One` exempt? | Yes                      |
| Are there two judgments side by side?                        | Yes, by separate imports |

ORDERED-ANSWERS.md calls the second "a provisional policy about demanded
code", and DISCIPLINE.md lists the status of the design. Neither presents
the candidate as adopted. I adopted none of the three.

The second choice is stated uniformly, which REVIEW-15 asked for
(`demand_table`):

- Under `One`, an alternative is checked only if the earlier ones may
  finish normally without an answer for that consumer. A cutoff counts as
  stopping.
- `One (Or Self bad)` is accepted under a contract of exactly one answer
  or of at least one, and rejected under optional, zero and many. The
  evaluator agrees: `Cut` on a call that cuts, `Wrong` on a call that
  finishes empty, the answer otherwise.
- A first answer that is discarded inside `One` demands the fault, and
  the run is `Wrong`.
- `All`, `AssertOne`, a bare `Or` and the producer of `LetIn` still check
  everything.

Spellings where the fault is never reached and the program is still
rejected are in `still_rejected`: two cases deep, tuple length, and the
rounding of finding 3.

### 6. The first answer is nearly all the order this core can ask about

Beyond the first answer, the only way to ask about order in this core is
to collect with `All` and take the tuple apart. The classes of elements
are unknown, so the question lands on the tuple limit
(`beyond_first_answer`). The same question asked two ways
(`first_by_head`):

| Program                                                 | Runs | Candidate |
| ------------------------------------------------------- | ---- | --------- |
| `One (Or 0 1)`, then five on zero and a fault otherwise | `5`  | accepted  |
| `All (Or 0 1)`, the head, then the same test            | `5`  | rejected  |

So the candidate closes the part of the order limit that this core can
express without tuples. Sequences longer than one would buy nothing here
until elements have classes.

### 7. One proof depends on the version of Coq

`ClassCircuit.materialized` fails under Coq 8.18.0 at line 187 with "No
such goal": `auto` closes the goal that 8.16.1 leaves for
`rewrite IHn. reflexivity.` Replacing that line with
`all: try (rewrite IHn; reflexivity).` compiles under both versions and
does not change the statement. The README pins 8.16.1, so this is a note
on portability. The earlier modules have compiled under both versions in
every review.

## The limits, in one list

| Limit of REVIEW-17        | Baseline                                                  | Candidate                                            |
| ------------------------- | --------------------------------------------------------- | ---------------------------------------------------- |
| Depth                     | unchanged                                                 | unchanged                                            |
| Order                     | unchanged                                                 | first answer per consumer known, the rest is limit 4 |
| Agreement between calls   | unchanged                                                 | unchanged                                            |
| Tuple length and elements | unchanged                                                 | unchanged, all 8 separated pairs                     |
| Interface                 | finite and composable, equality decidable and impractical | the same                                             |
| Rounding at a collector   | present (new, finding 3)                                  | present                                              |

## For the owner

1. Decide whether the first-answer reading becomes the definition. If it
   does, it needs rules first (finding 2). Until then the baseline is the
   definition and the candidate is a sound checker beside it.
2. Decide the position on code after a guaranteed first answer inside
   `One` (finding 5).
3. Decide what to do about rounding at a collector (finding 3). It is
   the one remaining rejection in this round that has no rule a programmer
   could be told.
4. The equality procedure can stay as a theorem, or go. Nothing else
   depends on it.

Depth, agreement between calls and tuple precision are where REVIEW-17
left them.

## Not checked

- The README, beyond its build list.
- An ordered counterpart of `no_fixed_probes`.
- The rules proposed in finding 2 and the categories proposed in
  finding 3. Both are arguments on paper.
- Question 1 for the full observation, and rows with a maximum of zero.
- Instances of the laws on which the equality procedure did not finish.
- `ordered_search` compares runs by a fingerprint and is a test.
- The timings of finding 1 come from one machine and are not in the
  appendix.
- The appendices of the earlier reviews were not rebuilt. No module they
  import changed.

## Appendix: checks

```coq
(* Appendix of REVIEW-18. Compile after the model modules of c26ab39.
   Statements proved by vm_compute are tests of the executable checkers on
   the stated terms. Lemmas with quantifiers are proofs. About two and a
   half minutes, nearly all of it in the module Search, which is a test. *)
Require Core Safety StreamBounds Discipline Principal DisciplineChecks Review12Checks
  Review15Checks CheckedCore ContractLaws PathLaws ClassEquations ConsumerBoundary.
Require OrderedCore OrderedCheck OrderedInterface OrderedLaws OrderedSound.
From Coq Require List Bool Arith.

(* ------------------------------------------------------------------ *)
(* Findings 2 to 6 and the two questions of the response.              *)
Module Repros.
Import Core Safety DisciplineChecks Review12Checks Review15Checks CheckedCore.
Import ContractLaws PathLaws ClassEquations ConsumerBoundary.
Import OrderedCore OrderedCheck OrderedInterface OrderedLaws OrderedSound.
Import List Bool Arith. Import ListNotations.

Definition bad := DisciplineChecks.fault.
Definition n1 := Lit (Num 1). Definition z0 := Lit (Num 0). Definition t0 := Lit (Tup []).
Definition optNum : spec := (Number, optional).
Definition okO q e r := checkOrdered q [] Number e r.
Definition okB q e r := checkAnnotation q [] Number e r.

(* ---- 4(c): two ordering laws that DO hold, for all a, b and contracts. *)
Lemma first_then_first q a b : sameOrdered q (One (Then a (One b))) (One (Then a b)).
Proof.
  intros G x. cbn [ordered]. unfold firstCircuit, seqRows. rewrite !scan_wire.
  rewrite (scan_ext _ (fun y => scan (feedCircuit (frontEffect (scan (ordered q b G y) firstRow))) firstRow)
    (fun y => scan (ordered q b G y) firstRow)) by (intro y; apply first_again).
  apply alike_refl.
Qed.
Lemma first_or_first q a b : sameOrdered q (One (Or (One a) b)) (One (Or a b)).
Proof.
  intros G x. cbn [ordered scan]. unfold firstCircuit. cbn [scan]. rewrite first_again. apply alike_refl.
Qed.
Lemma first_or_first_r q a b : sameOrdered q (One (Or a (One b))) (One (Or a b)).
Proof.
  intros G x. cbn [ordered scan]. unfold firstCircuit. cbn [scan]. rewrite first_again. apply alike_refl.
Qed.

(* ---- 4(a),(c): a collector rounds the class of its answer to one of
   seven categories. d gives exactly one answer, 0 or (), so One d and d
   run alike; the client is safe on 0 and () and faults on a positive. *)
Definition d := Cases s Input (Cases s Input t0).
Definition client := Then FilterNum (Cases s Input bad).
Lemma one_d_runs : runsSame (One d) d.
Proof. intros call env [[|[|n]]|xs]; reflexivity. Qed.
Example collector_rounding :
  okO oneNum (Then d client) optNum = true /\ okO oneNum (Then (One d) client) optNum = false /\
  okB oneNum (Then d client) optNum = true /\ okB oneNum (Then (One d) client) optNum = false /\
  sharedSummary oneNum [] Number (One d) = Stream (Group Any) single.
Proof. vm_compute. repeat split. Qed.
(* the same rounding breaks One (Then (One a) b) = Then (One a) (One b),
   which has equal runs for every a and b, after a call and under a binder *)
Definition pick := Cases s z0 t0.
Example rounding_after_call :
  okO oneNum (Then (Then (One Self) (One pick)) client) optNum = true /\
  okO oneNum (Then (One (Then (One Self) pick)) client) optNum = false /\
  okO oneNum (Then (LetIn (One Self) (One (Then (Var 0) pick))) client) optNum = true /\
  okO oneNum (Then (One (LetIn (One Self) (Then (Var 0) pick))) client) optNum = false.
Proof. vm_compute. repeat split. Qed.

(* ---- 4(b): equal runs, equal baseline tables at the root, different
   ordered verdicts.  Order sharpens one side only. *)
Definition viaEach := Then (Lit (Tup [1])) Each.
Definition posOnly := Cases s bad Input.
Lemma introduced_runs : runsSame (One (Or n1 t0)) (One (Or viaEach t0)).
Proof. intros call env v; reflexivity. Qed.
Example order_introduces :
  infer oneNum (One (Or n1 t0)) [] = infer oneNum (One (Or viaEach t0)) [] /\
  okB oneNum (Then (One (Or n1 t0)) posOnly) oneNum = false /\
  okB oneNum (Then (One (Or viaEach t0)) posOnly) oneNum = false /\
  okO oneNum (Then (One (Or n1 t0)) posOnly) oneNum = true /\
  okO oneNum (Then (One (Or viaEach t0)) posOnly) oneNum = false.
Proof. split; [reflexivity|vm_compute; repeat split]. Qed.

(* operational halves of the three laws above *)
Lemma first_bind_first s f : first (bind s (fun v => first (f v))) = first (bind s f).
Proof.
  induction s; try reflexivity. cbn [bind]. destruct (f v); cbn [first append]; auto.
Qed.
Lemma then_first_runs a b : runsSame (One (Then a (One b))) (One (Then a b)).
Proof. intros call env x. cbn [evalIn]. apply first_bind_first. Qed.
Lemma or_first_runs a b : runsSame (One (Or (One a) b)) (One (Or a b)).
Proof. intros call env x. cbn [evalIn]. destruct (evalIn call env a x); reflexivity. Qed.
Lemma or_first_runs_r a b : runsSame (One (Or a (One b))) (One (Or a b)).
Proof.
  intros call env x. cbn [evalIn]. induction (evalIn call env a x); cbn [append first]; try reflexivity.
  destruct (evalIn call env b x); reflexivity.
Qed.

(* ---- 1: the witness of no_fixed_probes does not survive the ordered
   reading: the two searches are equal at both observations. *)
Lemma probes_witness_collapses q n : sameOrdered q (leftSearch n) (rightSearch n).
Proof.
  intros G x. unfold rightSearch, leftSearch, select.
  cbn [ordered compile seqRows wire firstCircuit scan]. unfold firstCircuit, z, p.
  cbn [ordered compile scan priority firstRow classify frontEffect feedCircuit wire].
  apply alike_sym, alike_single.
Qed.

(* ---- 5: undemanded code under One (tests). T = accepted at the claim. *)
Definition zeroNum : spec := (Number, zero).
Definition acc q e := okO q e oneNum.
Example demand_table :
  (* One (Or Input fault): accepted; bare Or, All, AssertOne of it rejected *)
  acc oneNum (One (Or Input bad)) = true /\ acc oneNum (Or Input bad) = false /\
  okO oneNum (All (Or Input bad)) (Tuple,single) = false /\ acc oneNum (AssertOne (Or Input bad)) = false /\
  (* a call first: accepted iff the contract excludes an empty normal finish *)
  acc oneNum (One (Or Self bad)) = true /\ acc (Number,nonempty) (One (Or Self bad)) = true /\
  acc optNum (One (Or Self bad)) = false /\ acc zeroNum (One (Or Self bad)) = false /\
  acc (Number,many) (One (Or Self bad)) = false /\
  evalIn (fun _ => Cut) [] (One (Or Self bad)) (Num 0) = Cut /\
  evalIn (fun _ => Done) [] (One (Or Self bad)) (Num 0) = Wrong /\
  evalIn (fun v => ret v) [] (One (Or Self bad)) (Num 0) = ret (Num 0) /\
  (* contexts around the hidden fault *)
  acc oneNum (Then (One (Or Input bad)) Inc) = true /\
  acc oneNum (One (Then (Or Input bad) Input)) = true /\
  okO oneNum (All (One (Or Input bad))) (Tuple,single) = true /\
  acc oneNum (AssertOne (One (Or Input bad))) = true /\
  acc oneNum (LetIn (One (Or Input bad)) (Var 0)) = true /\
  acc oneNum (One (LetIn (Or Input bad) (Var 0))) = true /\
  acc oneNum (LetIn Input (One (Or (Var 0) bad))) = true /\
  acc oneNum (LetIn (Or Input bad) (One (Var 0))) = false /\
  acc oneNum (One (Or (Then Self FilterNum) bad)) = true /\
  acc (Any,single) (One (Or (Then Self FilterNum) bad)) = false /\
  acc oneNum (One (Or (Then (Lit (Tup [1])) Each) bad)) = true /\
  acc oneNum (One (Cases s (Or Input bad) (Or Input bad))) = true /\
  acc oneNum (One (Then (Or Input Input) (Or Input bad))) = true /\
  (* the first answer is discarded inside One: the fault is demanded *)
  okO oneNum (One (Then (Or Input bad) (Fail Number))) (Number,zero) = false /\
  run 1 (One (Then (Or Input bad) (Fail Number))) (Num 0) = Wrong.
Proof. vm_compute. repeat split. Qed.

(* Spellings of "the fault is never demanded" that are still rejected.
   Every run below returns an answer without touching the fault. *)
Definition N := Fail Number.
Definition deep := Or (Cases s N (Cases s Input N)) (Cases s Input (Cases s N Input)).
Definition keepZeroOrEmpty :=
  Or (Then FilterNum (Cases s Input N)) (Then (All FilterNum) (TupleCases s (Lit (Num 9)) (Fail Tuple))).
Definition vs := [Num 0; Num 1; Num 2; Num 3; Num 7].
Definition noWrong e := forallb (fun v => match run 1 e v with Give _ Done => true | _ => false end) vs.
Example still_rejected :
  (* depth: which arm answers depends on the predecessor's predecessor *)
  acc oneNum (One (Or deep bad)) = false /\ noWrong (One (Or deep bad)) = true /\
  (* rounding at a collector: d answers 0 or (), the client answers on both *)
  acc oneNum (One (Or (Then d keepZeroOrEmpty) bad)) = true /\
  acc oneNum (One (Or (Then (One d) keepZeroOrEmpty) bad)) = false /\
  noWrong (One (Or (Then (One d) keepZeroOrEmpty) bad)) = true /\
  (* tuple length: the literal tuple is nonempty, All hides nothing here *)
  acc oneNum (One (Or (Then (All Input) (TupleCases s N (Var 0))) bad)) = true /\
  acc oneNum (One (Or (Then (Lit (Tup [3])) (TupleCases s N (Then Input (TupleCases s (Var 0) N)))) bad)) = false /\
  noWrong (One (Or (Then (Lit (Tup [3])) (TupleCases s N (Then Input (TupleCases s (Var 0) N)))) bad)) = true.
Proof. vm_compute. repeat split. Qed.

(* ---- 6: order questions the candidate cannot answer (tests). The head
   of All (1 | 0) is always positive; All (One ..) loses even a single class. *)
Definition headPos := TupleCases s N (Then (Var 0) (Cases s bad Input)).
Example beyond_first_answer :
  okO oneNum (Then (One (Or n1 z0)) (Cases s bad Input)) oneNum = true /\
  okO oneNum (Then (All (Or n1 z0)) headPos) oneNum = false /\
  run 1 (Then (All (Or n1 z0)) headPos) (Num 0) = ret (Num 0) /\
  okO oneNum (Then (All (One (Or n1 z0))) headPos) oneNum = false /\
  (* an assertion over an ordered choice needs the whole search *)
  okO oneNum (AssertOne (Then (Or n1 (Or t0 t0)) FilterNum)) oneNum = true /\
  okO oneNum (One (Cases s n1 (Cases s z0 t0))) (Any,single) = true.
Proof. vm_compute. repeat split. Qed.

(* ---- 2: the decision procedure where it does finish (tests; the
   timings and time-outs are in T19.log and T19b.log). *)
Example decision_small :
  checkSame oneNum (Then (Lit (Num 0)) Inc) (Then (Lit (Tup [1])) Each) = false /\
  orderedEqual oneNum (Then (Lit (Num 0)) Inc) (Then (Lit (Tup [1])) Each) = false /\
  checkSame oneNum mixedViaFirst mixedAnswers = false /\
  orderedEqual oneNum mixedViaFirst mixedAnswers = true /\
  checkSame oneNum (Or Input Inc) (Or Inc Input) = true /\
  orderedEqual oneNum (Or Input Inc) (Or Inc Input) = false.
Proof. vm_compute. repeat split. Qed.

(* ---- 4(d): every demand (one of 16 fronts per input class, 65536 in
   all) is the first observation of a closed source consumer (a test,
   exhaustive over demands). So a difference at the first observation is
   never confined to consumers that no expression can produce. *)
Definition maybe a := Then n1 (Cases s N (Cases s a N)).
Definition choose a b := Then n1 (Cases s N (Cases s a b)).
Definition numC := Then n1 (Cases s N Input).
Definition tupC := Then (Lit (Tup [0])) (TupleCases s N Input).
Definition sureOnes := [z0; n1; t0; Lit (Tup [0]); numC; tupC; choose numC tupC].
Definition sources := [Fail Number; bad] ++ flat_map (fun c => [c; maybe c]) sureOnes.
Definition select4 cZ cP cE cC :=
  LetIn Input (Or (Then FilterNum (Cases s cZ cP))
    (Then (All FilterNum) (TupleCases s (Then (Var 0) (TupleCases s cE cC)) (Fail Tuple)))).
Definition frontOf c x := scan (ordered oneNum c [] x) firstRow.
Definition front_ok a b := if front_eq a b then true else false.
Example demands_realised :
  map (fun c => frontOf c Zero) sources = fronts /\
  forallb (fun cZ => forallb (fun cP => forallb (fun cE => forallb (fun cC =>
    let c := select4 cZ cP cE cC in
    front_ok (frontOf c Zero) (frontOf cZ Zero) && front_ok (frontOf c Pos) (frontOf cP Zero) &&
    front_ok (frontOf c Empty) (frontOf cE Zero) && front_ok (frontOf c Cons) (frontOf cC Zero))
    sources) sources) sources) sources = true.
Proof. vm_compute. repeat split. Qed.

Print Assumptions first_then_first.
Print Assumptions first_or_first.
Print Assumptions first_or_first_r.
Print Assumptions then_first_runs.
Print Assumptions or_first_runs.
Print Assumptions or_first_runs_r.
Print Assumptions one_d_runs.
Print Assumptions collector_rounding.
Print Assumptions rounding_after_call.
Print Assumptions introduced_runs.
Print Assumptions order_introduces.
Print Assumptions probes_witness_collapses.
Print Assumptions demand_table.
Print Assumptions still_rejected.
Print Assumptions beyond_first_answer.
Print Assumptions decision_small.
Print Assumptions demands_realised.
End Repros.

(* ------------------------------------------------------------------ *)
(* The search behind "What improved". A test: runs are compared by a
   fingerprint of calls, locals and inputs.                            *)
Module Search.
Import Core Safety StreamBounds Discipline Principal DisciplineChecks Review12Checks CheckedCore.
Import OrderedCore OrderedCheck.
Import List Arith Bool.
Import ListNotations.

Fixpoint nats_beq (a b : list nat) :=
  match a,b with [],[] => true | x::r,y::t => (x =? y) && nats_beq r t | _,_ => false end.
Definition value_beq a b :=
  match a,b with Num x,Num y => x =? y | Tup x,Tup y => nats_beq x y | _,_ => false end.
Fixpoint trace_beq a b :=
  match a,b with
  | Done,Done | Cut,Cut | Wrong,Wrong => true
  | Give v r, Give w t => value_beq v w && trace_beq r t
  | _,_ => false
  end.
Definition bounds_beq a b :=
  (lo a =? lo b) && match hi a, hi b with Some x,Some y => x =? y | None,None => true | _,_ => false end.
Definition atom_beq (a b : atom) :=
  match a,b with Zero,Zero | Pos,Pos | Empty,Empty | Cons,Cons => true | _,_ => false end.
Definition shape_beq (a b : shape) :=
  match a,b with Number,Number | Tuple,Tuple | Any,Any => true | _,_ => false end.
Definition cat_beq c d :=
  match c,d with Exact a,Exact b => atom_beq a b | Group t,Group u => shape_beq t u | _,_ => false end.
Definition effect_beq p r :=
  match p,r with
  | Unproved,Unproved | Silent,Silent => true
  | Stream c a,Stream d b => cat_beq c d && bounds_beq a b
  | _,_ => false
  end.
Definition old_beq p r :=
  match p,r with
  | StreamBounds.Unproved,StreamBounds.Unproved | StreamBounds.Silent,StreamBounds.Silent => true
  | StreamBounds.Stream c a,StreamBounds.Stream d b => shape_beq c d && bounds_beq a b
  | _,_ => false
  end.
Fixpoint list_beq {A} (f : A -> A -> bool) (a b : list A) :=
  match a,b with [],[] => true | x::r,y::t => f x y && list_beq f r t | _,_ => false end.

Definition leaves : list expr :=
  [Input; Lit (Num 0); Lit (Num 2); Lit (Tup []); Lit (Tup [1]); N; FilterNum; Inc; Each; Self;
   Var 0; AddVar 0; ConsVar 0].
Definition unary := [One; All; AssertOne].
Definition binary := [Or; Then; LetIn; Cases s; TupleCases s].
Definition level1 :=
  flat_map (fun u => map u leaves) unary ++
  flat_map (fun b => flat_map (fun x => map (b x) leaves) leaves) binary.
Definition family := leaves ++ level1.

Definition onNum (f : nat -> trace) : value -> trace :=
  fun v => match v with Num n => f n | Tup _ => Done end.
(* calls legal for (Any, many); the run fingerprint is contract-free *)
Definition calls : list (value -> trace) :=
  [ onNum (fun _ => Done); onNum (fun _ => Cut); onNum (fun n => ret (Num n));
    onNum (fun n => match n with 0 => ret (Tup [3]) | S m => Give (Num m) (Give (Num 0) Done) end);
    onNum (fun n => Give (Tup []) (Give (Num (S n)) Cut));
    (fun v => match v with Num n => ret (Num 1) | Tup _ => Wrong end) ].
Definition vals := [Num 0; Num 1; Num 2; Num 3; Tup []; Tup [0]; Tup [2;0]; Tup [1;2;3]].
Definition runsOf e : list trace :=
  flat_map (fun call => flat_map (fun l => map (fun x => evalIn call [l] e x) vals) vals) calls.
Definition atoms := [Zero;Pos;Empty;Cons].
Definition shapes := [Number;Tuple;Any].
Definition QQ : list spec := [(Any,optional);(Number,many);(Number,zero);(Number,single);(Tuple,single)].
Definition tabF : table := Table (Stream (Exact Zero) single) (Stream (Exact Pos) single) Silent Silent.
Definition tabC : table := Table Silent (Stream (Exact Pos) single) (Stream (Exact Empty) (B 2 (Some 2))) Unproved.
Definition tabs := [emit; tabF; tabC].
Definition newOf e : list effect :=
  flat_map (fun q => flat_map (fun g => flat_map (fun k => map (infer q e [g] k) atoms) tabs) atoms) QQ.
Definition publicOf e : list effect :=
  flat_map (fun q => flat_map (fun g => map (fun x => summaryOf q [g] x e) shapes) shapes) QQ.
Definition oldF : StreamBounds.consumer := fun t => match t with Number => StreamBounds.emit Number | Tuple => StreamBounds.Silent | Any => StreamBounds.scale optional (StreamBounds.emit Number) end.
Definition oldC : StreamBounds.consumer := fun t => match t with Number => StreamBounds.Stream Number optional | Tuple => StreamBounds.Unproved | Any => StreamBounds.Unproved end.
Definition oldOf e : list summary :=
  flat_map (fun q => flat_map (fun g => flat_map (fun k => map (fun x => transfer q e [g] x k) shapes)
    [StreamBounds.emit; oldF; oldC]) shapes) QQ.
Record print := Print { ix : nat; runs : list trace; olds : list summary; news : list effect; pubs : list effect }.
Definition prints := map (fun ie => Print (fst ie) (runsOf (snd ie)) (oldOf (snd ie)) (newOf (snd ie)) (publicOf (snd ie)))
  (combine (seq 0 (List.length family)) family).
(* all ordered pairs i<j satisfying a condition: count and the first few *)
Fixpoint tails {A} (l : list A) : list (A * list A) :=
  match l with [] => [] | x :: r => (x,r) :: tails r end.
Definition search (cond : print -> print -> bool) (ps : list print) :=
  fold_left (fun acc xr =>
    fold_left (fun acc y => if cond (fst xr) y then (S (fst acc), if fst acc <? 60 then (ix (fst xr), ix y) :: snd acc else snd acc) else acc)
      (snd xr) acc) (tails ps) (0, []).
Definition sameRuns a b := list_beq trace_beq (runs a) (runs b).
Definition sameOld a b := list_beq old_beq (olds a) (olds b).
Definition sameNew a b := list_beq effect_beq (news a) (news b).
Definition samePub a b := list_beq effect_beq (pubs a) (pubs b).

Definition front_beq a b :=
  match a,b with
  | Unsafe,Unsafe | Miss,Miss => true
  | Hit c s,Hit d t => cat_beq c d && Bool.eqb s t
  | _,_ => false
  end.
Definition cell_beq (a b : cell) := effect_beq (fst a) (fst b) && front_beq (snd a) (snd b).
Definition kF : consumers := Four (tabF Zero, Hit (Exact Zero) true) (tabF Pos, Hit (Exact Pos) true) (Silent,Miss) (Silent,Miss).
Definition kC : consumers := Four (Silent,Miss) (Stream (Exact Pos) single, Hit (Exact Pos) false)
  (Stream (Exact Empty) (B 2 (Some 2)), Hit (Exact Empty) true) (Unproved,Unsafe).
Definition kons := [initial; kF; kC].
Definition ordOf e : list cell :=
  flat_map (fun q => flat_map (fun g => flat_map (fun k => map (atRow (analyze q e [g] k)) atoms) kons) atoms) QQ.
Definition opubOf e : list effect :=
  flat_map (fun q => flat_map (fun g => map (fun x => sharedSummary q [g] x e) shapes) shapes) QQ.
Record print2 := Print2 { ix2 : nat; runs2 : list trace; news2 : list effect; pubs2 : list effect;
  ords2 : list cell; opubs2 : list effect }.
Definition prints2 (fam : list expr) := map (fun ie => let e := snd ie in
  Print2 (fst ie) (runsOf e) (newOf e) (publicOf e) (ordOf e) (opubOf e))
  (combine (seq 0 (List.length fam)) fam).
Definition search2 (cond : print2 -> print2 -> bool) (ps : list print2) :=
  fold_left (fun acc xr =>
    fold_left (fun acc y => if cond (fst xr) y then (S (fst acc), if fst acc <? 12 then (ix2 (fst xr), ix2 y) :: snd acc else snd acc) else acc)
      (snd xr) acc) (tails ps) (0, []).
Definition sRuns a b := list_beq trace_beq (runs2 a) (runs2 b).
Definition sNew a b := list_beq effect_beq (news2 a) (news2 b).
Definition sPub a b := list_beq effect_beq (pubs2 a) (pubs2 b).
Definition sOrd a b := list_beq cell_beq (ords2 a) (ords2 b).
Definition sOpub a b := list_beq effect_beq (opubs2 a) (opubs2 b).
(* second family: One over every one-operator binary term, and a filtered first *)
Definition level1b := flat_map (fun b => flat_map (fun x => map (b x) leaves) leaves) binary.
Definition family2 := family ++ map One level1b.
Definition report2 fam :=
  let ps := prints2 fam in
  (List.length fam,
   fst (search2 sRuns ps),
   search2 (fun a b => sRuns a b && negb (sNew a b)) ps,
   search2 (fun a b => sRuns a b && negb (sOrd a b)) ps,
   search2 (fun a b => sRuns a b && sNew a b && negb (sOrd a b)) ps,
   search2 (fun a b => sRuns a b && negb (sNew a b) && sOrd a b) ps,
   fst (search2 (fun a b => sRuns a b && negb (sOpub a b)) ps),
   (* equal interfaces, different runs: baseline and ordered *)
   fst (search2 (fun a b => negb (sRuns a b) && sNew a b) ps),
   fst (search2 (fun a b => negb (sRuns a b) && sOrd a b) ps)).
Record tally := T { same : nat; dNew : nat; dOrd : nat; dPubO : nat;
  introduced : list (nat*nat); repaired : list (nat*nat); both : list (nat*nat) }.
Definition push (p : nat*nat) l := if List.length l <? 40 then p :: l else l.
Definition onePass (ps : list print2) :=
  fold_left (fun acc xr =>
    fold_left (fun acc y => let x := fst xr in
      if sRuns x y then
        let n := sNew x y in let o := sOrd x y in let p := (ix2 x, ix2 y) in
        T (S (same acc)) (if n then dNew acc else S (dNew acc)) (if o then dOrd acc else S (dOrd acc))
          (if sOpub x y then dPubO acc else S (dPubO acc))
          (if n && negb o then push p (introduced acc) else introduced acc)
          (if negb n && o then push p (repaired acc) else repaired acc)
          (if negb n && negb o then push p (both acc) else both acc)
      else acc) (snd xr) acc) (tails ps) (T 0 0 0 0 [] [] []).
(* (expressions, pairs with equal runs, of those: separated by the baseline
   tables, separated by the candidate, separated by the candidate's public
   summaries, equal for the baseline and separated by the candidate, and
   the pairs separated by both) *)
Example ordered_search :
  (let t := onePass (prints2 family2) in
   (List.length family2, same t, dNew t, dOrd t, dPubO t, introduced t, both t))
  = (1742, 16946, 3340, 8, 6, [],
     [(1230, 1232); (1086, 1126); (387, 1230); (346, 1191); (281, 1126); (281, 1086);
      (241, 1126); (241, 281)]) /\
  map (fun i => nth i family2 Input) [241; 281; 346; 387; 1086; 1126; 1191; 1230; 1232] =
  [Then (Lit (Num 0)) Inc; Then (Lit (Tup [1])) Each; Then Self Each; Then (ConsVar 0) (Var 0);
   One (Then (Lit (Num 0)) Inc); One (Then (Lit (Tup [1])) Each); One (Then Self Each);
   One (Then (ConsVar 0) Each); One (Then (ConsVar 0) (Var 0))].
Proof. vm_compute. repeat split. Qed.
Print Assumptions ordered_search.
End Search.

(* ------------------------------------------------------------------ *)
(* The first answer of a search, asked for in two ways: by One, and by
   collecting and taking the head. Same runs. The candidate knows the
   class of the first answer only through One.                         *)
Module Further.
Import Core Safety StreamBounds ContractLaws PathLaws Review12Checks DisciplineChecks OrderedCore.
Import List Arith Bool.
Import ListNotations.
Definition bad := DisciplineChecks.fault.
Definition z := Lit (Num 0).
Definition n1 := Lit (Num 1).
Definition five := Lit (Num 5).
Definition okO e := checkOrdered oneNum [] Number e oneNum.
Definition viaOne := Then (One (Or z n1)) (Cases s five bad).
Definition viaAll := Then (All (Or z n1)) (TupleCases s N (Then (Var 0) (Cases s five bad))).
Theorem first_by_head :
  runsSame viaOne viaAll /\ (forall call env x, evalIn call env viaOne x = ret (Num 5)) /\
  checkAnnotation oneNum [] Number viaOne oneNum = false /\
  okO viaOne = true /\ okO viaAll = false.
Proof. split; [intros call env x; reflexivity|]. split; [reflexivity|]. vm_compute. repeat split. Qed.
Print Assumptions first_by_head.
End Further.
```
