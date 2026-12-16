# Twenty-first review, of the model at 262ebd7

A check of three commits: `73480d5`, "Prove principal rows from the rules
and characterize when sharing preserves typing", and `bd61fa8` and
`262ebd7`, which add [REVIEW-20-RESPONSE.md](REVIEW-20-RESPONSE.md).
[REVIEW.md](REVIEW.md) to [REVIEW-20.md](REVIEW-20.md) cover the earlier
models. The owner confirmed `SetTyped` as the reference judgment after
REVIEW-20, and the note at the top of that review records it.

The push does five things. It proves from the rules alone that every row
has exactly one result. It adds six collector laws to the 26. It proves
that sharing the result of a collector keeps every typing, and that the
copied example of REVIEW-20 must be rejected by any checker that reads
only the current interface. It answers the open point about inconsistent
contracts. And the response explains the method of the checker with
pseudocode and examples. No checker changed.

The short version:

- The response is accurate, and nothing unsound was found.
- Findings 1 to 4 of REVIEW-20 are each answered by a theorem.
- "An expression written twice" now has a rule, a proved direction and a
  proved reason. The theorems cover less than the rule does, in two
  ways that finding 2 names.
- One candidate law that the last sweep left open is a law. The appendix
  proves it.
- The documents record as made two more choices that REVIEW-20 left to
  the owner.

Every Coq claim below that is not already in the model is in the appendix
unless the text says otherwise.

> **Owner note, added after the review.** The owner has confirmed two
> choices. The rules together with the functions of `setReading` are the
> definition of the type system. Independent analysis of repeated
> expressions is an accepted limit of this version. The wording of the
> documents on both points stands, and items 1 and 2 of "For the owner"
> are settled. Items 3 and 4 are still open. The text of the review is
> otherwise as first pushed.

## Verified

- The 125 modules compile under Coq 8.16.1 and under Coq 8.18.0. All 718
  `Print Assumptions` report `Closed under the global context` in both
  builds, 38 of them new. There is no `Admitted` and no axiom.
- The README's command `coqchk -bytecode-compiler yes -silent` passes
  under 8.16.1 on its 32 listed modules. Their dependencies are all 125
  modules.
- Of the modules that existed at `da7990c`, five changed:
  `OrderedRules.v`, `PublicContexts.v`, `ReadingSound.v`,
  `SetCollectors.v` and `SetCore.v`. Each change adds lemmas, reorders
  them or shortens a proof. No earlier statement changed.
- The Coq blocks of the response and of [SHARING.md](SHARING.md) compile
  and give the stated results.
- The README's optional recipe extracts the appendix of REVIEW-20. It
  compiles against the new model under both versions, with 17 closed
  `Print Assumptions`, and `coqchk` passes on it under 8.16.1.
- `npm run test:checked-core` reports 131 exact matches and 4 expected
  differences.
- The appendix below compiles under Coq 8.16.1 and under 8.18.0, with
  16 closed `Print Assumptions`, in about five minutes.
  `coqchk -bytecode-compiler yes -silent` passes on it.

## The response is accurate

| Claim of the response                                                       | Lemma                                                                                 | Read as stated |
| --------------------------------------------------------------------------- | ------------------------------------------------------------------------------------- | -------------- |
| One result for every row, proved before the solver                          | `row_exists`, `row_unique`, `intrinsic_principal`                                     | yes            |
| A reading that allows every trace types nothing                             | `vacuous_public`, `vacuous_types_nothing`                                             | yes            |
| The copied example must be rejected at exactly one                          | `same_flipped`, `same_mix`, `forced_rejection`, `copied_rejected`                     | yes, finding 1 |
| Sharing keeps runs and every approval, in any context                       | `shareable_collector`, `share_then`, `share_let`, `share_local`, `sharing_in_context` | yes, finding 2 |
| A producer of several answers, or one that is cut, breaks it                | `multi_answer_order`, `single_is_insufficient`                                        | yes            |
| Typings agree in every context exactly when interfaces are equal            | `raw_typing_characterization`                                                         | yes            |
| Verdicts agree exactly when the contract is invalid or interfaces are equal | `all_public_verdicts`                                                                 | yes            |
| Six collector laws, in both directions and in every context                 | `collector_cases`, `collector_tuple_cases`, `coherence32`                             | yes            |
| Schema 16 holds only under a condition                                      | `schema16_is_conditional`, `when_misses_agree`, `both_instances`                      | yes            |
| Schemas 20 and 21 are not laws, because runs differ                         | `schema20_capture`, `schema21_input`                                                  | yes            |

Two details. `intrinsic_principal` depends on `Judge`, the fields of the
reading and the four side functions of the rules, and on no solver and no
circuit. This was checked by listing its dependencies, and the list is
not in the appendix. And the account of the last sweep is faithful:
schemas 20 and 21 had no instance with equal runs and different results,
and the response says only that their runs can differ.

## What improved

- **Finding 1 of REVIEW-20.** Existence and uniqueness of a row are now
  theorems about the rules. The solver constructs a derivation, and
  uniqueness says it is the one.
- **Finding 2.** `raw_typing_characterization` needs no valid contract,
  and `all_public_verdicts` gives the exact condition for verdicts. The
  wording of docs/departures.md is corrected.
- **Finding 3.** The model now holds the examples of equal interfaces
  with different values, different order, and a fault on one side.
- **Finding 4.** The limit has a rule, "produce the answer once", a
  proved direction, and a proved reason for the rejection.
- **The list of laws.** `One (Cases t a b) = Cases t (One a) (One b)`
  was proposed in REVIEW-20. The model proves it for all three collectors
  and for `TupleCases`.
- **The two failures of schema 16.** `when_misses_agree` classifies
  them: the two sides agree only if a second call to `Self` gives
  nothing whenever the first does. They belong to "written twice".

## Findings

### 1. What the forced rejection shows

`forced_rejection` has two hypotheses. `sound` asks very little: the
claim holds at depth one on numbers. `stable` asks a great deal: the
verdict is the same for any two programs with equal interfaces. A checker
with that property cannot tell `Lit (Num 1)` from `Lit (Num 2)`.

The second hypothesis is needed. "Exactly one answer at depth one on
every number" is sound in the sense of the theorem and accepts `copied`
(`sound_checker_accepts_copied`), and it is not stable
(`semantic_not_stable`).

So the theorem says that the rejection belongs to the interface and not
to the algorithm: no cleverer solver over the same fifteen sets and four
input classes can accept `copied`. The response, SHARING.md and the
README all keep the qualifier, and all are accurate. Two limits of the
statement are worth a sentence in SHARING.md:

- It is about one program. Nothing says that every rejection of a copied
  spelling is forced in this way.
- The witness rests on depth. `d` and `flipped` differ only between the
  input 1 and larger inputs (`d_table`), and both are positive. A finer
  partition of inputs would separate this pair. The response names that
  option, and SHARING.md asks the right questions of it.

### 2. The sharing theorems cover less than the rule

The rule a programmer can be told is: bind a search once, and read the
local wherever its answer is needed. The checker follows the class of the
input and of each local. It does not follow the class of an expression
that appears twice. The theorems of [SetSharing.v](SetSharing.v) are
narrower than that rule in two ways.

**The producer need not be a collector.** `shareable` holds for `Input`,
for a literal, for a `Cases` of shareable branches and for a `Then` of
two shareable expressions (`shareable_input`, `shareable_lit`,
`shareable_cases`, `shareable_then`). So `d` itself is shareable
(`shareable_d`), and the arrow holds for it in every context
(`plain_sharing`):

```text
Or (Then d b) (Then d c)   →   Then d (Or b c)
```

The copied form is rejected at `(Any, single)` and the shared form is
accepted (`plain_copy_rejected`). The model states the premise for `One`,
`AssertOne` and `All` only. The documents say "collector" where the
condition is `shareable`: at most one answer, never followed by a cut,
and rows built from single reads and joins of cases. I did not prove
closure under `Var`, `Fail`, `TupleCases` or `LetIn`.

**The copy need not sit under `Or`.** Take
`uses = Or (Then (Var 0) keepNum) (Then (Var 1) keepEmpty)`, which reads
two locals:

| Spelling                       | Runs  | At `(Any, single)` |
| ------------------------------ | ----- | ------------------ |
| `LetIn P (LetIn (Var 0) uses)` | equal | accepted           |
| `LetIn P (LetIn P uses)`       | equal | rejected           |

This holds for `P = d` and for `P = One d` (`twice_runs`,
`twice_verdicts`). No arrow of the model covers it. The opening rule of
SHARING.md, "If two alternatives need the same answer, produce it once",
is about alternatives, and this example has the copy in a binding.

A sweep of 27 sharing schemas over the pool of REVIEW-20 (`sharing_sweep`,
a test) gives the same picture. Each pair is a shared and a copied
spelling. "Rows" counts pairs with equal runs and different internal
results, "verdicts" those with a different public verdict on one of 24
claims, and "reverse" those where the copied spelling is accepted for a
claim and the shared one is not.

| Schema                                                       | Equal runs                 | Rows          | Verdicts    | Reverse |
| ------------------------------------------------------------ | -------------------------- | ------------- | ----------- | ------- |
| `Then P (Or b c)`, `P` under `One`, `AssertOne`, `All`, none | 1,344, 1,344, 1,344, 993   | 81, 19, 0, 12 | 16, 8, 0, 6 | 0       |
| `LetIn P (Or b c)`, the same four                            | 1,344, 1,344, 1,344, 1,025 | 53, 0, 0, 0   | 0           | 0       |
| `LetIn P (Or b (Var 0))`, the same four                      | 441, 441, 441, 326         | 27, 0, 0, 3   | 0           | 0       |
| Three alternatives, under `One` and none                     | 2,625, 1,861               | 313, 48       | 72, 21      | 0       |
| `P` moved through `Cases` or `TupleCases`                    | 960, 912, 268              | 0             | 0           | 0       |
| Shared in both branches of a `Cases`                         | 1,344                      | 78            | 16          | 0       |
| Bound twice, under `One`, `AssertOne`, `All`, none           | 81, 81, 80, 61             | 7, 3, 0, 1    | 4, 2, 0, 1  | 0       |
| Under an outer `One`, an outer `All`                         | 1,344, 1,344               | 63, 0         | 53, 0       | 0       |
| A consumer after the choice                                  | 1,344                      | 81            | 16          | 0       |
| Two producers shared at once                                 | 1,344                      | 63            | 0           | 0       |
| The `Then` form against the bound form                       | 1,077                      | 0             | 0           | 0       |

Three readings of the table:

- Sharing never lost a verdict, in any schema, with or without a
  collector.
- Every difference of verdict is the copied spelling rejected where the
  shared one is accepted, and most instances contain `Self`.
- The zeros of the `LetIn` rows are weak evidence. The consumers of the
  pool read the local without filtering it, so no instance there is like
  `bound`.

In the rows with no collector, some pairs have equal runs only on the
sampled calls.

### 3. What `intrinsic_principal` settles and what it leaves

It settles that the rules determine one row without any algorithm. It
leaves two things as they were:

- To know which row, a reader still evaluates functions: the operations
  of `setReading` and the four side functions of the rules. The
  documents now call the rules with those functions the definition
  (finding 5).
- The theorem is used nowhere else. The facts about acceptance,
  `set_rules`, `derivable_iff`, `set_interchange` and so
  `copied_rejected`, still pass through `solveRows`. That is sound,
  since `judge_exact` joins the two. It means the proofs about the
  judgment are still proofs about the solver's output.

### 4. The explanation in the response

I found no false sentence. The two tables about `FilterNum` match the
checker, including the verdicts not shown: `One (Then candidates
FilterNum)` is rejected at zero answers and `Then (One candidates)
FilterNum` at one. The pair `() | 0 | 42` and `() | 42 | 0` has the same
summary at the identity consumer, first answer included, and different
first answers after the filter. `candidates k = append (k EmptyTuple)
(k Positive)` is what the rules for `Or` and a literal give. The sentence
about `JThen` matches the rule.

The paragraph on the guarantee is right clause by clause
(`guarantee_shape`):

| Trace                            | Claim       | Meets |
| -------------------------------- | ----------- | ----- |
| a cut before any answer          | exactly one | yes   |
| two answers, then a cut          | exactly one | no    |
| one answer, then a cut           | exactly two | yes   |
| one answer, then a normal finish | exactly two | no    |
| a fault                          | exactly one | no    |

Two points where a reader who knows Haskell may be misled:

- **The word "continuation".** Here `k` is a table with four entries,
  from the class of an answer to a summary. It is not a function from a
  value to a computation. The pseudocode has the right type,
  `Class -> Summary`, and one sentence saying that it is finite, and
  that this is why the analysis is, would help.
- **The conditions of the guarantee.** It holds for an input of the
  declared shape, locals of the declared classes, and calls that respect
  the call contract. The paragraph gives the last one only in its
  sentence on recursion.

### 5. The documents record two more of the owner's choices as made

| Choice left to the owner by REVIEW-20                         | Wording at `262ebd7`                                                                                                                                                                                                                             |
| ------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| Whether rules with operations as functions are the definition | "We are keeping `Judge` together with the operations of `setReading` as its definition" (response). "The definition consists of the rules with the operations of `setReading`" (ANSWER-SETS.md). The README and docs/departures.md say the same. |
| Whether "written twice" is an accepted limit                  | "We accept independent analysis of repeated expressions as a documented limit of this version" (response). "This is an explicit limit of the static model. Whether to track equations between results remains open" (docs/departures.md).        |
| Contract shapes                                               | "The public contracts still use three shapes and an interval" (response)                                                                                                                                                                         |
| The demand policy under `One`                                 | "remains provisional" (response, ANSWER-SETS.md, docs/departures.md)                                                                                                                                                                             |

Both choices are reasonable and reversible. I report the wording and do not judge whether the owner
agreed. The reference judgment is confirmed, and the documents are right
about it.

The owner has since confirmed the first two rows (see the owner note at
the top). The last two rows are as the table says.

### 6. A law the sweep left open, and proportion

- **Schema 19 is a law.** `Then (Cases t a b) c` and
  `Cases t (Then a c) (Then b c)` have equal runs and equal interfaces
  for all operands and contracts (`then_over_cases_runs`,
  `then_over_cases`). `Cases` binds no local and passes the answers on,
  so the capture that breaks schemas 20 and 21 does not arise. The
  response is silent on it. It could join the list.
- **Duplicates.** [Review20Checks.v](Review20Checks.v) repeats most of
  the appendix of REVIEW-20 under the same names.
  `sharing_preserves_typing` and `assert_sharing_preserves_typing` are
  instances of `sharing_in_context`. `set_typing_sound` through circuits
  still duplicates `set_typing_direct`.
- **The older checkers.** The comment in [SetCases.v](SetCases.v) is
  right that the earlier readings need not keep the six new laws. For
  `One` and `AssertOne` over `Cases`, the four-class and the
  seven-category rows differ in 21 of 441 instances each. This figure is
  not in the appendix.
- **The equality procedure** is as it was.

## The limits, in one list

| Limit                       | Rule a programmer can be told                       | State at `262ebd7`                              |
| --------------------------- | --------------------------------------------------- | ----------------------------------------------- |
| Depth                       | only zero and positive are told apart               | unchanged                                       |
| Tuple length and elements   | only empty and non-empty are told apart             | unchanged                                       |
| An expression written twice | bind a search once and read the local               | direction and reason proved, cover in finding 2 |
| Contracts                   | a claim is a shape and an interval                  | unchanged                                       |
| Order                       | only the class of the first answer is known         | unchanged                                       |
| Cutoff                      | a typing does not say where a run that is cut stops | unchanged                                       |

I found no pair with equal runs and different verdicts outside the first
five. That is the result of this sweep and of the earlier searches. It
is not a theorem.

## For the owner

1. Confirm or reverse: the rules with the functions of `setReading` are
   the definition (finding 5). Settled: confirmed by the owner.
2. Confirm or reverse: independent analysis of repeated expressions is an
   accepted limit of this version (finding 5). Settled: confirmed by the
   owner.
3. Decide whether the sharing guarantee should be stated for `shareable`
   producers and for a second binding, or stay at collectors under `Or`
   (finding 2).
4. Contract shapes and the demand policy under `One` are where REVIEW-19
   left them.

## Not checked

- Closure of `shareable` under `Var`, `Fail`, `TupleCases` and `LetIn`,
  and a general arrow for the second binding.
- Whether every rejection of a copied spelling is forced by a pair with
  equal interfaces.
- Whether the six new laws change a public verdict of the older
  checkers. One instance in six contexts showed none.
- The soundness search of REVIEW-19 was rerun on the 1,742 expressions
  with no failure. The rerun is not in the appendix.
- `sharing_sweep` compares runs by a fingerprint and is a test.
- `setEqual` to completion, and checker timings.
- The README, beyond its opening, its build list and the two optional
  recipes.
- The appendices of the reviews before REVIEW-20 were not rebuilt.

## Appendix: checks

```coq
(* Appendix of REVIEW-21. Compile after the model modules of 262ebd7.
   Lemmas with quantifiers are proofs. Statements proved by computation
   are tests of the executable checkers on the stated terms. About five
   minutes, nearly all of it in the module Sharing, which is a test. *)
Require Core Safety StreamBounds Discipline Principal DisciplineChecks Review12Checks
  Review18Checks CheckedCore ContractLaws PathLaws.
Require SetCore SetSharing SharingBoundary.
From Coq Require List Bool Arith Lia.

(* ------------------------------------------------------------------ *)
(* Findings 1 to 3.                                                     *)
Module Findings.
Import Core Safety StreamBounds ContractLaws PathLaws DisciplineChecks Review12Checks Review18Checks.
Import SetCore SetSharing SharingBoundary.
Import List Bool Arith Lia. Import ListNotations. Import Repros.

(* ---- 1b. forced_rejection needs "stable". The semantic checker "meets
   the claim at depth one on every number" is sound in the theorem's
   sense and accepts copied. So the limit is a limit of checkers whose
   verdict is a function of the set interface, not of sound checkers. *)
Definition semantic (e : expr) := forall n, meets (Any,single) (run 1 e (Num n)).
Lemma one_answer v : meets (Any,single) (ret v).
Proof. unfold meets, good, counted. cbn. repeat split; auto; try lia; intros []. Qed.
Theorem sound_checker_accepts_copied :
  (forall e, semantic e -> forall n, meets (Any,single) (run 1 e (Num n))) /\ semantic copied.
Proof. split; [auto|]. intros [|[|n]]; apply one_answer. Qed.
Theorem semantic_not_stable q :
  ~ (forall e f, sameSet q e f -> semantic e -> semantic f).
Proof.
  intro S. exact (forced_rejection q semantic (proj1 sound_checker_accepts_copied) S
    (proj2 sound_checker_accepts_copied)).
Qed.

(* ---- 1c. shareable is wider than collectors. Input, literals, locals
   and case splits of shareable expressions qualify, so d itself does. *)
Lemma shares_read x : shares (Read x).
Proof. intros f g F G. cbn [wire]. apply improves_both; apply improves_refl; [apply F|apply G]. Qed.
Lemma shares_reject : shares Reject.
Proof. intros f g F G. split; intros; exact I. Qed.
Lemma shareable_input : shareable Input.
Proof. split; [intros; exact eq_refl|intros q G x; apply shares_read]. Qed.
Lemma shareable_lit v : shareable (Lit v).
Proof. split; [intros; exact eq_refl|intros q G x; apply shares_read]. Qed.
Lemma shareable_cases t a b : shareable a -> shareable b -> shareable (Cases t a b).
Proof.
  intros [RA SA] [RB SB]. split.
  - intros call env [[|n]|xs]; cbn [evalIn]; [apply RA|apply RB|exact I].
  - intros q G x. destruct x; cbn [setCircuit]; auto using shares_branch, shares_reject.
Qed.
Lemma shareable_d : shareable d.
Proof. unfold d. repeat apply shareable_cases; try apply shareable_input; apply shareable_lit. Qed.
(* The one-way guarantee therefore holds with no collector at all. *)
Theorem plain_sharing b c C : context C ->
  runsSame (C (Then d (Or b c))) (C (Or (Then d b) (Then d c))) /\
  (forall q G x r, SetTyped q G x (C (Or (Then d b) (Then d c))) r ->
                   SetTyped q G x (C (Then d (Or b c))) r).
Proof.
  intro X. destruct (sharing_in_context _ _ C (share_then d b c shareable_d) X) as [R [_ [T _]]].
  split; [exact R|exact T].
Qed.
Example plain_copy_rejected :
  okS oneNum (Then d (Or keepNum keepEmpty)) (Any,single) = true /\
  okS oneNum (Or (Then d keepNum) (Then d keepEmpty)) (Any,single) = false.
Proof. vm_compute. split; reflexivity. Qed.

(* Sequencing two shareable expressions is shareable too. *)
Lemma improves_chain a b c : normalized b -> improves a b -> improves b c -> improves a c.
Proof.
  intros N [A1 A2] [B1 B2]. split; intros k h K.
  - eapply precise_trans; [apply A1,better_refl|apply B1,K].
  - eapply precise_trans; [apply A2; intro y; apply precise_refl|apply B2,K].
Qed.
Lemma shares_wire c j : normalized c -> (forall y, normalized (j y)) ->
  shares c -> (forall y, shares (j y)) -> shares (wire c j).
Proof.
  intros NC NJ SC SJ f g F G. rewrite !wire_assoc.
  eapply improves_chain; [| |apply (SC (fun y => wire (j y) f) (fun y => wire (j y) g));
    intro y; apply wire_normal; auto].
  - apply wire_normal; [exact NC|]. intro y. cbn [normalized]. split; apply wire_normal; auto.
  - apply improves_wire; [apply improves_refl,NC|]. intro y. cbn [wire] in *. apply (SJ y f g F G).
Qed.
Lemma shareable_then a b : shareable a -> shareable b -> shareable (Then a b).
Proof.
  intros [RA SA] [RB SB]. split.
  - intros call env x. cbn [evalIn]. specialize (RA call env x).
    destruct (evalIn call env a x) as [| | |v t]; cbn; auto. subst t. cbn.
    specialize (RB call env v). destruct (evalIn call env b v); cbn; auto.
    subst. reflexivity.
  - intros q G x. cbn [setCircuit]. apply shares_wire; auto using set_normal.
Qed.

(* ---- 3. "Written twice" with no Or and no proved arrow: the second
   binding repeats the search instead of reading the first local. Same
   runs; the verdict is lost. Collector and plain versions. *)
Definition uses2 := Or (Then (Var 0) keepNum) (Then (Var 1) keepEmpty).
Definition readOnce P := LetIn P (LetIn (Var 0) uses2).
Definition readTwice P := LetIn P (LetIn P uses2).
Lemma twice_runs : runsSame (readOnce d) (readTwice d) /\ runsSame (readOnce (One d)) (readTwice (One d)).
Proof. split; intros call env [[|[|n]]|xs]; reflexivity. Qed.
Example twice_verdicts :
  okS oneNum (readOnce d) (Any,single) = true /\ okS oneNum (readTwice d) (Any,single) = false /\
  okS oneNum (readOnce (One d)) (Any,single) = true /\ okS oneNum (readTwice (One d)) (Any,single) = false.
Proof. vm_compute. repeat split. Qed.

(* ---- 2. The guarantee paragraph of the response, on small traces. *)
Example guarantee_shape :
  meets (Number,single) Cut /\                               (* cutoff before the first answer *)
  ~ meets (Number,single) (Give (Num 0) (Give (Num 0) Cut)) /\ (* a prefix over the upper bound *)
  meets (Number, B 2 (Some 2)) (Give (Num 0) Cut) /\         (* lower bound waived by a cutoff *)
  ~ meets (Number, B 2 (Some 2)) (ret (Num 0)) /\            (* but not by a normal finish *)
  ~ meets (Number,single) Wrong.
Proof.
  unfold meets, good, counted. cbn. repeat split; auto; try lia; try (intros []);
    intro H; cbn in H; intuition (try discriminate; try lia).
Qed.
(* d and flipped as the documents describe them. *)
Example d_table :
  map (fun n => run 1 d (Num n)) [0;1;2;3] = [ret (Num 0); ret (Num 0); ret (Tup []); ret (Tup [])] /\
  map (fun n => run 1 flipped (Num n)) [0;1;2;3] = [ret (Num 0); ret (Tup []); ret (Num 0); ret (Num 0)].
Proof. split; reflexivity. Qed.

Print Assumptions sound_checker_accepts_copied.
Print Assumptions semantic_not_stable.
Print Assumptions shareable_input.
Print Assumptions shareable_lit.
Print Assumptions shareable_cases.
Print Assumptions shareable_d.
Print Assumptions shareable_then.
Print Assumptions plain_sharing.
Print Assumptions plain_copy_rejected.
Print Assumptions twice_runs.
Print Assumptions twice_verdicts.
Print Assumptions guarantee_shape.
Print Assumptions d_table.

(* ---- 6. Schema 19 of REVIEW-20, which no instance of the sweep
   refuted, is a law: a consumer moves through a numeric case split.
   Runs and interfaces, for all operands and contracts. *)
Lemma then_over_cases_runs t a b c :
  runsSame (Then (Cases t a b) c) (Cases t (Then a c) (Then b c)).
Proof. intros call env [[|n]|xs]; reflexivity. Qed.
Lemma then_over_cases q t a b c :
  sameSet q (Then (Cases t a b) c) (Cases t (Then a c) (Then b c)).
Proof. intros G x. destruct x; cbn [setCircuit seqRows wire]; apply alike_refl. Qed.
Print Assumptions then_over_cases_runs.
Print Assumptions then_over_cases.
End Findings.

(* ------------------------------------------------------------------ *)
(* The harness of the earlier reviews.                                  *)
Module H.
Import Core Safety StreamBounds Discipline Principal DisciplineChecks Review12Checks CheckedCore.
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
End H.
Module H20.
Import Core Safety StreamBounds Discipline Principal DisciplineChecks Review12Checks CheckedCore H.
Import SetCore.
Import List Arith Bool.
Import ListNotations.

Definition front_beq a b :=
  match a,b with
  | Unsafe,Unsafe | Miss,Miss => true
  | Hit c s,Hit d t => cat_beq c d && Bool.eqb s t
  | _,_ => false
  end.
Definition cell_beq (a b : cell) := effect_beq (fst a) (fst b) && front_beq (snd a) (snd b).
Definition part_beq a b := match a,b with Low,Low | High,High | Pair,Pair => true | _,_ => false end.
Definition classes_beq a b :=
  match a,b with
  | Nums p,Nums q | Tups p,Tups q => part_beq p q
  | Mixed p q,Mixed r s => part_beq p r && part_beq q s
  | _,_ => false end.
Definition total_beq a b :=
  match a,b with
  | Unknown,Unknown | Quiet,Quiet => true
  | Out s m,Out t n => classes_beq s t && bounds_beq m n
  | _,_ => false end.
Definition first_beq a b :=
  match a,b with
  | Risk,Risk | Absent,Absent => true
  | Found s m,Found t n => classes_beq s t && Bool.eqb m n
  | _,_ => false end.
Definition views_beq (a b : views) := total_beq (fst a) (fst b) && first_beq (snd a) (snd b).

Definition kF : consumers := Four (tabF Zero, Hit (Exact Zero) true) (tabF Pos, Hit (Exact Pos) true) (Silent,Miss) (Silent,Miss).
Definition kC : consumers := Four (Silent,Miss) (Stream (Exact Pos) single, Hit (Exact Pos) false)
  (Stream (Exact Empty) (B 2 (Some 2)), Hit (Exact Empty) true) (Unproved,Unsafe).
Definition kons := [initial; kF; kC].
Definition sF : four views := Four (identityView Zero) (identityView Pos) (Quiet,Absent) (Quiet,Absent).
Definition sC : four views := Four (Quiet,Absent) (Out (Nums High) single, Found (Nums High) false)
  (Out (Tups Low) (B 2 (Some 2)), Found (Tups Low) true) (Unknown,Risk).
Definition skons := [pack identityView; sF; sC].
Definition ordOf e : list cell :=
  flat_map (fun q => flat_map (fun g => flat_map (fun k => map (atRow (analyze q e [g] k)) atoms) kons) atoms) QQ.
Definition setOf e : list views :=
  flat_map (fun q => flat_map (fun g => flat_map (fun k => map (atRow (analyzeSets q e [g] k)) atoms) skons) atoms) QQ.
Definition opubOf e : list effect :=
  flat_map (fun q => flat_map (fun g => map (fun x => sharedSummary q [g] x e) shapes) shapes) QQ.
Definition spubOf e : list effect :=
  flat_map (fun q => flat_map (fun g => map (fun x => setSummary q [g] x e) shapes) shapes) QQ.
Record print3 := Print3 { ix3 : nat; runs3 : list trace; ords3 : list cell; sets3 : list views;
  opubs3 : list effect; spubs3 : list effect }.
Definition prints3 (fam : list expr) := map (fun ie => let e := snd ie in
  Print3 (fst ie) (runsOf e) (ordOf e) (setOf e) (opubOf e) (spubOf e))
  (combine (seq 0 (List.length fam)) fam).
Definition level1b := flat_map (fun b => flat_map (fun x => map (b x) leaves) leaves) binary.
Definition family2 := H.family ++ map One level1b.
Record tally := T { same : nat; dOrd : nat; dSet : nat; dPubO : nat; dPubS : nat;
  introduced : list (nat*nat); repaired : list (nat*nat); both : list (nat*nat) }.
Definition push (p : nat*nat) l := if List.length l <? 40 then p :: l else l.
Definition onePass (ps : list print3) :=
  fold_left (fun acc xr =>
    fold_left (fun acc y => let x := fst xr in
      if list_beq trace_beq (runs3 x) (runs3 y) then
        let n := list_beq cell_beq (ords3 x) (ords3 y) in
        let o := list_beq views_beq (sets3 x) (sets3 y) in let p := (ix3 x, ix3 y) in
        T (S (same acc)) (if n then dOrd acc else S (dOrd acc)) (if o then dSet acc else S (dSet acc))
          (if list_beq effect_beq (opubs3 x) (opubs3 y) then dPubO acc else S (dPubO acc))
          (if list_beq effect_beq (spubs3 x) (spubs3 y) then dPubS acc else S (dPubS acc))
          (if n && negb o then push p (introduced acc) else introduced acc)
          (if negb n && o then push p (repaired acc) else repaired acc)
          (if negb n && negb o then push p (both acc) else both acc)
      else acc) (snd xr) acc) (tails ps) (T 0 0 0 0 0 [] [] []).

(* Does a trace meet a claim?  Boolean version of meets. *)
Definition shape_ok (t : shape) v :=
  match t, v with Any,_ => true | Number,Num _ => true | Tuple,Tup _ => true | _,_ => false end.
Fixpoint walk (t : shape) s (n : nat) : option (nat * bool) :=
  match s with
  | Done => Some (n,true) | Cut => Some (n,false) | Wrong => None
  | Give v r => if shape_ok t v then walk t r (S n) else None
  end.
Definition meetsb (r : spec) s :=
  match walk (fst r) s 0 with
  | None => false
  | Some (n,complete) =>
      (match hi (snd r) with Some h => n <=? h | None => true end) &&
      (if complete then lo (snd r) <=? n else true)
  end.
End H20.

(* ------------------------------------------------------------------ *)
(* The pool of operands of REVIEW-20.                                   *)
Module Pool.
Import Core Safety DisciplineChecks Review12Checks CheckedCore H H20 SetCore.
Import List Arith Bool. Import ListNotations.
Definition bad := DisciplineChecks.fault.
Definition n1 := Lit (Num 1). Definition z0 := Lit (Num 0). Definition t0 := Lit (Tup []). Definition t1 := Lit (Tup [0]).
Definition d := Cases s Input (Cases s Input t0).
Definition pick := Cases s z0 t0.
Definition pool : list expr :=
  [Input; z0; n1; t0; t1; Fail Number; Self; d; pick; Or z0 t0; Or t0 n1; Var 0; Each; Inc; FilterNum;
   Or Input bad; bad; Or Self t0; Then Self pick; AddVar 0; Or (Then Self (Fail Number)) Input].
Definition a2 (f : expr -> expr -> expr * expr) : list (expr * expr) :=
  flat_map (fun a => map (fun b => f a b) pool) pool.
End Pool.

(* ------------------------------------------------------------------ *)
(* Finding 2: a sweep of 27 sharing schemas. A test. Each pair is
   (shared, copied). Runs are compared by the fingerprint of REVIEW-20.
   Per schema: instances; instances with equal runs; of those, different
   internal set results; different public verdicts on 24 claims; and
   "reverse", where some claim is accepted for the copied spelling and
   rejected for the shared one.                                         *)
Module Sharing.
Import Core Safety DisciplineChecks Review12Checks CheckedCore H H20 SetCore Pool.
Import List Arith Bool. Import ListNotations.
Definition keepNum := FilterNum.
Definition keepEmpty := Then (All FilterNum) (TupleCases s t0 (Fail Tuple)).
Definition cons3 : list expr := [Input; pick; FilterNum; Or z0 t0; Self; Var 0; keepNum; keepEmpty].
Definition b3 (f : expr -> expr -> expr -> expr * expr) : list (expr * expr) :=
  flat_map (fun a => flat_map (fun b => map (fun c => f a b c) cons3) cons3) pool.
Definition small : list expr := [Input; pick; keepNum; keepEmpty; Var 0].
Definition b4 (f : expr -> expr -> expr -> expr -> expr * expr) : list (expr * expr) :=
  flat_map (fun a => flat_map (fun b => flat_map (fun c => map (fun e => f a b c e) small) small) small) pool.
Definition agree2 : list expr :=
  [Or (Then (Var 0) keepNum) (Then (Var 1) keepEmpty); Then (Var 1) (AddVar 0);
   Or (Var 0) (Var 1); Then (Var 0) (Cases s (Var 1) (Fail Number))].
Definition twice (K : expr -> expr) :=
  flat_map (fun a => map (fun c => (LetIn (K a) (LetIn (Var 0) c), LetIn (K a) (LetIn (K a) c))) agree2) pool.
Definition idK (e : expr) := e.
Definition thenS K := b3 (fun a b c => (Then (K a) (Or b c), Or (Then (K a) b) (Then (K a) c))).
Definition letS K := b3 (fun a b c => (LetIn (K a) (Or b c), Or (LetIn (K a) b) (LetIn (K a) c))).
Definition locS K := a2 (fun a b => (LetIn (K a) (Or b (Var 0)), Or (LetIn (K a) b) (K a))).
Definition schemas : list (nat * list (expr * expr)) :=
  [ (101, thenS One); (102, thenS AssertOne); (103, thenS All); (104, thenS idK);
    (111, letS One); (112, letS AssertOne); (113, letS All); (114, letS idK);
    (121, locS One); (122, locS AssertOne); (123, locS All); (124, locS idK);
    (131, b4 (fun a b c e => (Then (One a) (Or b (Or c e)), Or (Then (One a) b) (Or (Then (One a) c) (Then (One a) e)))));
    (132, b4 (fun a b c e => (Then a (Or b (Or c e)), Or (Then a b) (Or (Then a c) (Then a e)))));
    (141, b3 (fun a b c => (LetIn (One a) (Cases s b c), Cases s (LetIn (One a) b) (LetIn (One a) c))));
    (142, b3 (fun a b c => (LetIn (One a) (TupleCases s b c), TupleCases s (LetIn (One a) b) (LetIn (One a) c))));
    (143, b3 (fun a b c => (Then (One a) (Cases s b c), Cases s (Then (One a) b) (Then (One a) c))));
    (144, b3 (fun a b c => (Cases s (Then (One a) (Or b c)) (Then (One a) (Or b c)),
                            Cases s (Or (Then (One a) b) (Then (One a) c)) (Or (Then (One a) b) (Then (One a) c)))));
    (151, b3 (fun a b c => (Then (One a) (Or b c), LetIn (One a) (Or (Then (Var 0) b) (Then (Var 0) c)))));
    (152, b3 (fun a b c => (LetIn (One a) (Then (One Inc) (Or (Var 0) (Or b c))),
              Or (LetIn (One a) (Then (One Inc) (Var 0))) (Or (LetIn (One a) (Then (One Inc) b)) (LetIn (One a) (Then (One Inc) c))))));
    (161, twice One); (162, twice AssertOne); (163, twice All); (164, twice idK);
    (171, b3 (fun a b c => (Then (One a) (Then (Or b c) Input), Or (Then (One a) (Then b Input)) (Then (One a) c))));
    (172, b3 (fun a b c => (One (Then (One a) (Or b c)), One (Or (Then (One a) b) (Then (One a) c)))));
    (173, b3 (fun a b c => (All (Then (One a) (Or b c)), All (Or (Then (One a) b) (Then (One a) c))))) ].
Definition claims : list spec :=
  flat_map (fun t => map (fun b => (t, b))
    [zero; single; optional; many; B 0 (Some 2); B 1 None; B 2 (Some 2); B 1 (Some 2)]) shapes.
Definition verdicts e : list bool := flat_map (fun p => map (certifies p) claims) (spubOf e).
(* some claim holds for the copied spelling and not for the shared one *)
Fixpoint loses (sh co : list bool) := match sh,co with
  | x::xs, y::ys => (negb x && y) || loses xs ys | _,_ => false end.
Record tally := T { inst : nat; eqrun : nat; dset : nat; dverdict : nat; reverse : nat;
  wset : list (expr*expr); wrev : list (expr*expr) }.
Definition sweep2 (l : list (expr * expr)) :=
  fold_left (fun acc ab => let a := fst ab in let b := snd ab in
    if list_beq trace_beq (runsOf a) (runsOf b) then
      let va := verdicts a in let vb := verdicts b in
      let ds := negb (list_beq views_beq (setOf a) (setOf b)) in
      let dv := negb (list_beq Bool.eqb va vb) in
      let rv := loses va vb in
      T (S (inst acc)) (S (eqrun acc)) (if ds then S (dset acc) else dset acc)
        (if dv then S (dverdict acc) else dverdict acc) (if rv then S (reverse acc) else reverse acc)
        (if ds && negb dv && (List.length (wset acc) <? 2) then ab :: wset acc else wset acc)
        (if rv && (List.length (wrev acc) <? 4) then ab :: wrev acc else wrev acc)
    else T (S (inst acc)) (eqrun acc) (dset acc) (dverdict acc) (reverse acc) (wset acc) (wrev acc))
    l (T 0 0 0 0 0 [] []).
Definition report n := match find (fun l => fst l =? n) schemas with
  | Some l => Some (sweep2 (snd l)) | None => None end.
Definition summary := map (fun l => (fst l,
  let t := sweep2 (snd l) in (inst t, eqrun t, dset t, dverdict t, reverse t))) schemas.
Example sharing_sweep : summary =
  [(101, (1344, 1344, 81, 16, 0)); (102, (1344, 1344, 19, 8, 0)); (103, (1344, 1344, 0, 0, 0));
   (104, (1344, 993, 12, 6, 0)); (111, (1344, 1344, 53, 0, 0)); (112, (1344, 1344, 0, 0, 0));
   (113, (1344, 1344, 0, 0, 0)); (114, (1344, 1025, 0, 0, 0)); (121, (441, 441, 27, 0, 0));
   (122, (441, 441, 0, 0, 0)); (123, (441, 441, 0, 0, 0)); (124, (441, 326, 3, 0, 0));
   (131, (2625, 2625, 313, 72, 0)); (132, (2625, 1861, 48, 21, 0)); (141, (1344, 960, 0, 0, 0));
   (142, (1344, 912, 0, 0, 0)); (143, (1344, 268, 0, 0, 0)); (144, (1344, 1344, 78, 16, 0));
   (151, (1344, 1077, 0, 0, 0)); (152, (1344, 1344, 63, 0, 0)); (161, (84, 81, 7, 4, 0));
   (162, (84, 81, 3, 2, 0)); (163, (84, 80, 0, 0, 0)); (164, (84, 61, 1, 1, 0));
   (171, (1344, 1344, 81, 16, 0)); (172, (1344, 1344, 63, 53, 0)); (173, (1344, 1344, 0, 0, 0))].
Proof. vm_cast_no_check (eq_refl summary). Qed.
Print Assumptions sharing_sweep.
End Sharing.
```
