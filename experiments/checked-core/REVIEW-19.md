# Nineteenth review, of the model at 2080700

A check of [REVIEW-18-RESPONSE.md](REVIEW-18-RESPONSE.md) with
[ANSWER-SETS.md](ANSWER-SETS.md), the revised
[ORDERED-ANSWERS.md](ORDERED-ANSWERS.md) and nineteen new modules, pushed
as `2eac912` and `2080700`. [REVIEW.md](REVIEW.md) to
[REVIEW-18.md](REVIEW-18.md) cover the earlier models.

The push adds a third checker, `checkSets` in `SetCore`. It reads the
interface as the first-answer checker of `c26ab39` does, with an answer
category that is any nonempty set of the four classes, fifteen instead of
seven. It also gives both ordered checkers an inductive judgment, `Judge`.
The evaluator, the frozen checker, the four-class baseline and
`checkOrdered` are unchanged.

The short version:

- The response is accurate. No theorem claims more than its statement, and
  nothing unsound was found.
- Rounding at `One` and `AssertOne` is closed, and more generally than the
  response claims. A collector around a producer proved to give exactly
  one answer changes nothing, as a theorem.
- The rules are a restatement of the solver over an unconstrained record.
  They make a verdict computable by hand. They are not yet a definition
  that is independent of the algorithm.
- Rounding remains where a contract speaks: at a call, at a public claim
  and at `All`.
- There are now three checkers where one would do.

Every Coq claim below that is not already in the model is in the appendix
unless the text says otherwise.

## Verified

- The 114 modules compile under Coq 8.16.1. `coqchk -silent` passes on
  each. All 640 `Print Assumptions` report `Closed under the global
  context`, 65 of them new. There is no `Admitted` and no axiom.
- Of the modules that existed at `c26ab39`, only `ClassCircuit.v` changed,
  and only in the proof of `materialized`.
- `npm run test:checked-core` reports 131 exact matches and 4 expected
  differences, as the response says.
- Under Coq 8.18.0 one new proof needs a change (finding 6). With it, the
  114 modules compile there too.
- The appendix below compiles under Coq 8.16.1 and under 8.18.0, with
  23 closed `Print Assumptions`. `coqchk -bytecode-compiler yes -silent`
  passes on it. Without the bytecode compiler, `coqchk` ran out of memory
  on the searches of the appendix at 15 GB.

## The response is accurate

Each claim is as strong as its prose:

- `set_decision` and `ordered_decision` are equivalences with the validity
  of both contracts, so for valid contracts a rejection does rule out a
  derivation.
- "A unique pair of observations per row" is `judge_exact`.
- `set_judgment_sound` asks of the consumer what the prose says, and its
  conclusion covers both observations.
- `exact_consumers`, `source_demand` and `no_fixed_sets` say what the
  response says. In `no_fixed_sets` the separating client depends on the
  list, as stated.
- The figures of [SetBattery.v](SetBattery.v) are `search_comparison` in
  the model, and `set_search` reproduces them with an independent
  harness.

No behaviour changed that the response does not mention.

## The two questions of the response

**1. Can a producer whose whole result proves exactly one answer still
change a client's typing when wrapped in `One`?** No, and it is a theorem.

- `single_take`: for any circuit whose fixed multipliers are consistent
  and not zero, if the whole result is `Out s single`, then `takeSet c`
  and `c` are `alike`. That is both observations at every consumer.
- `one_answer_collectors`: for a valid contract, on every row where `a`
  is proved to give exactly one answer, `One a`, `AssertOne a` and `a`
  have the same interface.

So the law "`One a = a` when `a` gives one answer" holds wherever the
checker can count to one, with no inner `One` required. `push_first` is
the special case where the count comes from a collector. A test agrees
(`collectors_of_one_answer`): over 1,614 producers that mix classes and 32
clients that tell every subset of the classes apart, wrapping a producer
proved single changes a verdict in 1,941 of 104,224 cases under the seven
categories and in none under the sets. On the full family of 22,284
producers the figures are 2,544 of 875,616 and none. The full run is not
in the appendix.

Where the checker cannot count to one, `One` still changes verdicts, and
only towards precision (`one_sharpens_count`): a search that answers at
most once at run time and is counted as zero to two is capped by `One`.

**2. Can two interfaces differ only at a full consumer that no source
client can express?** I found none. The argument is the one of REVIEW-18:
lower ends, upper ends and sets are computed independently, and a row
with a maximum of zero behaves as a silent row except for a set that also
appears at valid rows. What is missing is a proof that a source client
realises every consistent full table. `source_demand` does this for the
first observation only.

## What improved

- **Finding 3 of REVIEW-18.** `Then (One d) client` is accepted, with the
  spellings after a call, under a binder and with `TupleCases`
  (`one_answer_spellings`, and `exact_at_collector` in the model).
- **A definition to point at.** `Judge` exists and both checkers are
  proved to decide it. Finding 2 below says how far that goes.
- **Soundness.** Row by row against the evaluator, on both observations:
  no failure on 12,420 targeted terms and on the 1,742 of REVIEW-18,
  under 11 contracts, 16 pairs of classes and 9 legal calls
  (`targeted_sound`, `family_sound`). On random closed programs of depth
  five, no accepted claim is violated (`random_sound`). The run of 6,000
  programs accepts 462,763 claims with no violation and is not in the
  appendix. All of these are tests.
- **Nothing lost,** as a theorem (`set_retains`, `set_retains_baseline`).
- **Finding 7 of REVIEW-18** is fixed in `ClassCircuit.v`.

## Findings

### 1. The rules restate the solver

`Judge` has one clause per constructor and is parametric in a record of
ten operations, `reading`. Three facts place it:

- **Every row has a derivation** (`judge_total`). A fault is a result,
  `badRow`, and not a missing rule. A rejection exists only where the
  result is compared with the public claim.
- **The record is unconstrained.** A reading whose every operation
  returns the same thing derives that incrementing a tuple gives one
  number (`any_reading_derives`, `junk_is_unsound`). `judge_exact` and
  `derivable_iff` hold for that reading too.
- **Soundness is not by induction on the rules.** `set_judgment_sound`
  rewrites with `judge_exact` and then uses the circuits.

So the meaning is in the operations of `setReading`: `addFirst`,
`joinFirst`, `scaleViews`, `giveSet`, `firstOut`, `assertOut`, `gather`.
The clauses say which operation applies where.

What this buys is real. The judgment is deterministic, so a programmer
can compute any row by hand, and "no derivation" has a meaning. There is
no subsumption inside a derivation, and none is needed, because each row
is principal.

What REVIEW-18 asked for is partly there. A reader still has to open the
operations to learn what a rule says, and nothing states what a reading
must satisfy. Either of two things would close it: the judgment written
for the sets alone, with the operations spelled out in the rules, or laws
for a reading with soundness proved from the laws by induction on
`Judge`.

### 2. Rounding remains where a contract speaks

The sets live inside one checked expression. Three places still round
(`rounding_remains`, `contract_rounds`):

| Place          | Example                                                             | Verdict  |
| -------------- | ------------------------------------------------------------------- | -------- |
| None           | `Then d client`, under a contract `(Any, single)`                   | accepted |
| A call         | `Then Self client`, where the body `d` meets that contract          | rejected |
| A public claim | `client` checked alone at an input of shape `Any`                   | rejected |
| `All`          | the head of `All (One (Or 1 0))`, then a client that faults on zero | rejected |

A contract names one of three shapes. A body that answers `0` or the
empty tuple can only promise `Any`, so every caller must allow a positive
number. Writing the body in place of the call is accepted, in agreement
with `set_unfolding_preserves`, which goes one way.

This is the interface limit of REVIEW-17 seen at a call, and it is a rule
a programmer can be told: across a call, only the shape and the count of
the contract are known. It is listed here because the response's "the
interface retains the information a client needs" is true of the internal
interface and not of a contract. Whether contracts should say more is the
owner's choice.

### 3. The sets sharpen one side of a pair

As order did in REVIEW-18. Two instances, both with equal runs:

|                                      | Seven categories | Fifteen sets |
| ------------------------------------ | ---------------- | ------------ |
| `Then (One d) client`                | rejected         | accepted     |
| `Then (One (Then d relabel)) client` | rejected         | rejected     |
| `Then (One dElement) client`         | rejected         | rejected     |

`relabel` returns its input through `All` and `Each` (`sets_introduce`).
`dElement` is `d` with its inner zero written as the only element of
`[0]` (`sets_sharpen_one_side`). The cause in both is the tuple limit. In
the family of the search no pair changes in either direction
(`set_search`): 16,946 pairs with equal runs, 8 separated by each reading,
the same 8.

### 4. Three checkers where one would do

`set_retains` proves that the sets accept every typing of the seven
categories. More laws hold for the sets, and the cost is the same:

| Term                     | `checkOrdered` | `checkSets` |
| ------------------------ | -------------- | ----------- |
| Nested `LetIn`, six deep | 0.05 s         | 0.04 s      |
| Eight deep               | 0.77 s         | 0.72 s      |
| Ten deep                 | 12.5 s         | 10.6 s      |
| A chain of 200 calls     | instant        | instant     |

The timings are not in the appendix. The cost in nested bindings is still
4ⁿ, and at ten deep it is several times the 1.8 s of the baseline in
REVIEW-17.

If the first-answer reading is kept, the seven categories are a
comparison and no longer a candidate. The generic record of `Judge`
serves two readings, of which one would remain. The equality procedure is
still a theorem that no checker invokes, as the response says.

### 5. What is settled by the response and what is not

- The demand policy under `One` is stated by `JOr` and `set_suffix` and
  remains provisional. I adopted nothing.
- [docs/departures.md](../../docs/departures.md) describes the set
  variant as "a proposed static discipline for the separate model".
- The README now directs a reader to the sets first. It does not say
  which of the three checkers is the definition, and that is correct
  while the choice is open.

### 6. One proof depends on the version of Coq

`OrderedRules.solved` fails under Coq 8.18.0 at line 128. There
`try solve [destruct x; constructor; auto; reflexivity]` closes the goal
for `Cases`, so the four bullets that follow are applied to the wrong
goals. Replacing the four bullets by four lines of the form
`all: try solve [...]`, with the same tactics, compiles under both
versions and does not change the statement. The response says 8.18 was
not rerun. The README pins 8.16.1, so this is a note on portability, as
finding 7 of REVIEW-18 was.

## The limits, in one list

| Limit                              | Seven categories | Fifteen sets                      |
| ---------------------------------- | ---------------- | --------------------------------- |
| Depth                              | unchanged        | unchanged (`limits_unchanged`)    |
| Order beyond the first answer      | unchanged        | unchanged                         |
| Agreement between calls            | unchanged        | unchanged                         |
| Tuple length and elements          | unchanged        | unchanged, the cause of finding 3 |
| Equality of interfaces             | impractical      | impractical, reused by `setEqual` |
| Rounding at `One` and `AssertOne`  | present          | closed (`single_take`)            |
| Rounding at a call, a claim, `All` | present          | present (finding 2)               |

## For the owner

1. Decide which checker is the definition. The sets accept everything the
   seven categories accept, at the same cost.
2. Decide whether the rules as they stand are the definition, or whether
   one of the two steps of finding 1 comes first.
3. Decide whether a contract keeps to three shapes. That is what keeps
   finding 2 open.
4. The demand policy under `One` is still to be confirmed or reversed.

Depth, agreement between calls and tuple precision are where REVIEW-17
left them.

## Not checked

- The README, beyond its build list and its opening.
- Question 2 beyond the argument given.
- A family of two operators.
- The timings of `setEqual`. The response concedes the timeout.
- The searches compare runs by a fingerprint or against a fixed pool of
  legal calls, and are tests.
- The timings of finding 4 come from one machine.
- The appendices of the earlier reviews were not rebuilt. No module they
  import changed in its statements.

## Appendix: checks

```coq
(* Appendix of REVIEW-19. Compile after the model modules of 2080700.
   Lemmas with quantifiers are proofs. Statements proved by vm_compute are
   tests of the executable checkers on the stated terms. About a quarter
   of an hour, nearly all of it in the modules Sound, Search, Sweep and
   Random, which are tests. *)
Require Core Sizes Safety StreamBounds Discipline Principal DisciplineChecks Review12Checks
  Review18Checks CheckedCore ContractLaws PathLaws ContractPaths.
Require OrderedInclusion SetCore SetCollectors SetRefinement SetLaws.
From Coq Require List Bool Arith NArith Lia.

(* ------------------------------------------------------------------ *)
(* Findings 1 to 4: collectors of one answer, the rules, what the sets
   introduce, where rounding remains.                                  *)
Module Findings.
Import Core Safety Sizes DisciplineChecks Review12Checks CheckedCore ContractLaws PathLaws.
Import OrderedInclusion SetCore SetCollectors SetRefinement SetLaws.
Import List Bool Arith Lia. Import ListNotations.

(* A circuit that is quiet at the identity consumer is quiet everywhere. *)
Lemma quiet_everywhere c : full c = Quiet -> alike c Stop.
Proof.
  unfold full. induction c; cbn [see addViews joinViews scaleViews fst]; intro H.
  - destruct x; discriminate.
  - apply alike_refl.
  - discriminate.
  - destruct (fst (see c1 identityView)) eqn:A, (fst (see c2 identityView)) eqn:B; try discriminate.
    destruct (IHc1 eq_refl) as [P Q], (IHc2 eq_refl) as [R S].
    split; intro k; cbn [evalCircuit scan]; rewrite ?P,?Q,?R,?S; reflexivity.
  - destruct (fst (see c1 identityView)) eqn:A, (fst (see c2 identityView)) eqn:B; try discriminate.
    destruct (IHc1 eq_refl) as [P Q], (IHc2 eq_refl) as [R S].
    split; intro k; cbn [evalCircuit scan]; rewrite ?P,?Q,?R,?S; reflexivity.
  - destruct (fst (see c identityView)) eqn:A; try discriminate.
    destruct (IHc eq_refl) as [P Q]. split; intro k; cbn [evalCircuit scan]; rewrite ?P,?Q; reflexivity.
Qed.


(* Every fixed multiplier in the circuit is a consistent, nonzero interval. *)
Definition sane b := match hi b with Some h => lo b <= h /\ 0 < h | None => True end.
Fixpoint tidy c : Prop :=
  match c with
  | Scale n a => sane n /\ tidy a
  | Both a b | Branch a b => tidy a /\ tidy b
  | _ => True
  end.
Lemma sane_full c : tidy c -> forall s b, full c = Out s b -> sane b.
Proof.
  unfold full. induction c; cbn [tidy see addViews joinViews scaleViews fst]; intros N s b H.
  - destruct x; injection H as _ <-; cbn; lia.
  - discriminate.
  - discriminate.
  - destruct N as [N1 N2].
    destruct (fst (see c1 identityView)) as [| |s1 b1] eqn:A, (fst (see c2 identityView)) as [| |s2 b2] eqn:B;
      try discriminate; cbn [addOut] in H; try (injection H as _ <-); eauto.
    specialize (IHc1 N1 _ _ eq_refl). specialize (IHc2 N2 _ _ eq_refl).
    unfold sane, plus in *. cbn [lo hi]. destruct (hi b1), (hi b2); cbn; auto; lia.
  - destruct N as [N1 N2].
    destruct (fst (see c1 identityView)) as [| |s1 b1] eqn:A, (fst (see c2 identityView)) as [| |s2 b2] eqn:B;
      try discriminate; cbn [joinOut] in H; injection H as _ <-.
    + specialize (IHc2 N2 _ _ eq_refl). unfold sane, hull, zero in *. cbn [lo hi lift2]. destruct (hi b2); cbn; auto; lia.
    + specialize (IHc1 N1 _ _ eq_refl). unfold sane, hull, zero in *. cbn [lo hi lift2]. destruct (hi b1); cbn; auto; lia.
    + specialize (IHc1 N1 _ _ eq_refl). specialize (IHc2 N2 _ _ eq_refl).
      unfold sane, hull in *. cbn [lo hi]. destruct (hi b1), (hi b2); cbn; auto; lia.
  - destruct N as [N1 N2]. destruct (fst (see c identityView)) as [| |s1 b1] eqn:A; try discriminate.
    injection H as _ <-. specialize (IHc N2 _ _ eq_refl).
    unfold sane, times, upperProduct in *. cbn [lo hi].
    destruct (hi n) as [[|h]|], (hi b1) as [[|m]|]; cbn; auto; try lia; try nia.
Qed.

Lemma both_stop a : alike (Both a Stop) a.
Proof. split; intro k; cbn [evalCircuit scan]; [destruct (evalCircuit a k); reflexivity|apply priority_right]. Qed.
Lemma stop_both a : alike (Both Stop a) a.
Proof. split; intro k; cbn [evalCircuit scan]; [destruct (evalCircuit a k); reflexivity|reflexivity]. Qed.

(* Question 1 of the response, at the level of one row: if the whole
   result proves exactly one answer, taking the first changes nothing,
   at either observation and for every consumer. *)
Theorem single_take c : tidy c -> forall s, full c = Out s single -> alike (takeSet c) c.
Proof.
  induction c; cbn [tidy]; intros N s H.
  - unfold takeSet. destruct x; apply alike_single.
  - discriminate.
  - discriminate.
  - destruct N as [N1 N2]. unfold full in H. cbn [see addViews fst] in H.
    destruct (fst (see c1 identityView)) as [| |s1 b1] eqn:A, (fst (see c2 identityView)) as [| |s2 b2] eqn:B;
      try discriminate; cbn [addOut] in H.
    + pose proof (quiet_everywhere c1 A) as Q.
      assert (E : alike (Both c1 c2) c2) by (eapply alike_trans; [apply alike_both; [exact Q|apply alike_refl]|apply stop_both]).
      rewrite (alike_take _ _ E). eapply alike_trans; [apply (IHc2 N2 s (eq_trans B H))|apply alike_sym, E].
    + pose proof (quiet_everywhere c2 B) as Q.
      assert (E : alike (Both c1 c2) c1) by (eapply alike_trans; [apply alike_both; [apply alike_refl|exact Q]|apply both_stop]).
      rewrite (alike_take _ _ E). eapply alike_trans; [apply (IHc1 N1 s (eq_trans A H))|apply alike_sym, E].
    + exfalso. pose proof (sane_full c1 N1 _ _ A) as S1. pose proof (sane_full c2 N2 _ _ B) as S2.
      injection H as _ H. unfold sane, plus, single in *. destruct b1 as [l1 [h1|]], b2 as [l2 [h2|]]; cbn in *;
        try discriminate; inversion H. match goal with X : Some _ = Some _ |- _ => injection X as X end. lia.
  - destruct N as [N1 N2]. unfold full in H. cbn [see joinViews fst] in H.
    destruct (fst (see c1 identityView)) as [| |s1 b1] eqn:A, (fst (see c2 identityView)) as [| |s2 b2] eqn:B;
      try discriminate; cbn [joinOut] in H; try (exfalso; inversion H as [[X Y]]; revert Y; unfold hull, zero, single; cbn; intro Y; inversion Y; lia).
    pose proof (sane_full c1 N1 _ _ A) as S1. pose proof (sane_full c2 N2 _ _ B) as S2.
    injection H as _ H.
    assert (b1 = single /\ b2 = single) as [-> ->].
    { unfold sane, hull, single in *. destruct b1 as [l1 [h1|]], b2 as [l2 [h2|]]; cbn in *; try discriminate.
      inversion H. repeat match goal with X : Some _ = Some _ |- _ => injection X as X end. split; f_equal; try f_equal; lia. }
    eapply alike_trans; [apply take_branch|]. apply alike_branch; [apply (IHc1 N1 s1 A)|apply (IHc2 N2 s2 B)].
  - destruct N as [N1 N2]. unfold full in H. cbn [see scaleViews fst] in H.
    destruct (fst (see c identityView)) as [| |s1 b1] eqn:A; try discriminate.
    pose proof (sane_full c N2 _ _ A) as S1. injection H as _ H.
    assert (n = single /\ b1 = single) as [-> ->].
    { unfold sane, times, upperProduct, single in *. destruct n as [l0 [h0|]], b1 as [l1 [h1|]]; cbn in *;
        try destruct h0; try destruct h1; try discriminate; inversion H; repeat match goal with X : Some _ = Some _ |- _ => injection X as X end; split; f_equal; try f_equal; nia. }
    rewrite (alike_take _ _ (alike_single c)).
    eapply alike_trans; [apply (IHc N2 s1 A)|apply alike_sym, alike_single].
Qed.

Definition saneEffect p := match p with Stream _ b => sane b | _ => True end.
Lemma feed_tidy p : saneEffect p -> tidy (feedCircuit p).
Proof. destruct p as [| |[x|[| |]] b]; cbn; tauto. Qed.
Lemma wire_tidy c f : tidy c -> (forall x, tidy (f x)) -> tidy (wire c f).
Proof. induction c; cbn [wire tidy]; intuition. Qed.
Lemma deliver_tidy p : match p with Out _ n => sane n | _ => True end -> tidy (deliver p).
Proof. destruct p as [| |s n]; try exact (fun H => H). parts s; cbn; tauto. Qed.
Lemma take_tidy c : tidy (takeSet c).
Proof. apply deliver_tidy. destruct (headView c) as [| |s []]; cbn; auto; lia. Qed.
Lemma assert_tidy c : tidy (assertSet c).
Proof.
  apply deliver_tidy. destruct (full c) as [| |s b]; cbn [assertOut]; auto.
  destruct (subcount b single); cbn; auto; lia.
Qed.
Lemma gather_sane p : saneEffect (gather p).
Proof.
  destruct p as [| |c b]; cbn [gather saneEffect]; auto; [cbn; lia|].
  destruct (subtype (coarse c) Number); cbn; auto; lia.
Qed.
Lemma reply_sane q : valid q = true -> saneEffect (reply q).
Proof.
  unfold valid, reply, claimOf. destruct q as [t [l [[|h]|]]]; cbn; auto.
  intro H. apply Nat.leb_le in H. lia.
Qed.
Lemma set_tidy q (V : valid q = true) e : forall G x, tidy (setCircuit q e G x).
Proof.
  pose proof (reply_sane q V) as R.
  induction e; intros G x; cbn [setCircuit compile].
  all: try solve [exact I | destruct x; exact I | apply take_tidy | apply assert_tidy
    | destruct (nth_error G index) as [[| | |]|]; destruct x; exact I].
  - destruct x; cbn; auto.
  - cbn [tidy]. auto.
  - apply wire_tidy; auto.
  - apply feed_tidy, gather_sane.
  - destruct x; cbn [tidy]; auto.
  - destruct x; try exact I; apply feed_tidy, R.
  - apply wire_tidy; auto.
  - destruct x; unfold tupleBranch; cbn [tidy]; auto.
Qed.

Lemma deliver_full s n : n = single \/ n = optional -> full (deliver (Out s n)) = Out s n.
Proof. intros [->| ->]; parts s; reflexivity. Qed.
Lemma single_head c s : alike (takeSet c) c -> full c = Out s single -> headView c = Found s true.
Proof.
  intros A H. pose proof (alike_sees _ _ A identityView) as E.
  apply (f_equal fst) in E. change (full (takeSet c) = full c) in E. rewrite H in E.
  unfold takeSet in E. destruct (headView c) as [| |t []]; cbn [firstOut] in E; try discriminate.
  - rewrite deliver_full in E by auto. now injection E as ->.
  - rewrite deliver_full in E by auto. discriminate.
Qed.

(* For expressions: on every row where the argument's whole result
   proves exactly one answer, One a, AssertOne a and a have the same
   interface (both observations, every consumer). *)
Theorem one_answer_collectors q a G x s : valid q = true ->
    full (setCircuit q a G x) = Out s single ->
    alike (setCircuit q (One a) G x) (setCircuit q a G x) /\
    alike (setCircuit q (AssertOne a) G x) (setCircuit q a G x).
Proof.
  intros V H. pose proof (single_take _ (set_tidy q V a G x) s H) as T. split; [exact T|].
  cbn [setCircuit]. unfold assertSet. rewrite H. cbn [assertOut subcount single lo hi Nat.leb andb].
  pose proof (single_head _ s T H) as F. unfold takeSet in T. rewrite F in T. exact T.
Qed.

(* ---- 2: Judge is parametric in an unconstrained record. judge_exact
   and derivable_iff hold for this reading too, and it "derives" that an
   increment of a tuple gives one number. The rules carry no meaning
   until a reading is fixed and proved sound. *)
Definition junk : reading unit :=
  Reading tt tt (pack (fun _ => tt)) (fun _ _ => tt) (fun _ _ => tt) (fun _ _ => tt)
    (fun _ _ => tt) (fun _ _ => tt) (fun _ _ => tt) (fun _ => Stream (Group Number) single).
Definition bad := DisciplineChecks.fault.
Lemma any_reading_derives q e : Derivable junk q [] Number e oneNum.
Proof.
  intros D a _ _. eexists. split; [apply (proj2 (judge_exact junk q D a e _ _) eq_refl)|].
  exact (precise_refl (Stream (Group Number) single)).
Qed.
Example junk_is_unsound : Derivable junk oneNum [] Number bad oneNum /\ run 1 bad (Num 0) = Wrong.
Proof. split; [apply any_reading_derives|reflexivity]. Qed.
(* Internally every row of every expression has a derivation: a fault is
   a result, not a missing rule. Rejection exists only at the claim. *)
Lemma judge_total A (R : reading A) q G x e k : exists p, Judge R q G x e k p.
Proof. eexists. apply (proj2 (judge_exact R q G x e k _) eq_refl). Qed.

(* ---- 4, instances of one_answer_collectors (tests). *)
Definition n1 := Lit (Num 1). Definition z0 := Lit (Num 0). Definition t0 := Lit (Tup []).
Definition optNum : spec := (Number, optional).
Definition d := Cases s Input (Cases s Input t0).
Definition pick := Cases s z0 t0.
Definition client := Then FilterNum (Cases s Input bad).
Definition okS q e r := checkSets q [] Number e r.
Definition okO q e r := checkOrdered q [] Number e r.
Example one_answer_spellings :
  okS oneNum (Then d client) optNum = true /\ okS oneNum (Then (One d) client) optNum = true /\
  okS oneNum (Then (AssertOne d) client) optNum = true /\
  okS oneNum (Then (One (Then Self pick)) client) optNum = true /\
  okS oneNum (Then (AssertOne (Then Self pick)) client) optNum = true /\
  okS oneNum (LetIn (One d) (Then (Var 0) client)) optNum = true /\
  okS oneNum (One (Then (AssertOne d) client)) optNum = true /\
  checkSets oneNum [] Tuple (Then (One (TupleCases s z0 (Then (Var 0) pick))) client) optNum = true /\
  checkOrdered oneNum [] Tuple (Then (One (TupleCases s z0 (Then (Var 0) pick))) client) optNum = false /\
  okO oneNum (Then (One d) client) optNum = false.
Proof. vm_compute. repeat split. Qed.

(* ---- 4: without a static count of one, One still changes verdicts,
   in the precise direction only: arm answers at most once at run time,
   the checker counts zero to two, One caps it. Equal runs. *)
Definition N := Fail Number.
Definition arm := Or (Cases s N (Cases s z0 N)) (Cases s N (Cases s N t0)).
Lemma arm_runs : runsSame (One arm) arm.
Proof. intros call env [[|[|[|n]]]|xs]; reflexivity. Qed.
Example one_sharpens_count :
  okS oneNum arm (Any,optional) = false /\ okS oneNum (One arm) (Any,optional) = true /\
  okS oneNum arm (Any, B 0 (Some 2)) = true.
Proof. vm_compute. repeat split. Qed.

(* ---- 6: equal runs, equal ordered verdicts, different set verdicts.
   relabel returns its input; through All and Each a zero becomes
   "a number", so only the direct spelling keeps {zero, empty}. *)
Definition relabel :=
  Or (Then FilterNum (Then (All Input) Each)) (Then (All FilterNum) (TupleCases s t0 (Fail Tuple))).
Lemma relabel_runs : runsSame (One d) (One (Then d relabel)).
Proof. intros call env [[|[|n]]|xs]; reflexivity. Qed.
Example sets_introduce :
  okO oneNum (Then (One d) client) optNum = false /\ okO oneNum (Then (One (Then d relabel)) client) optNum = false /\
  okS oneNum (Then (One d) client) optNum = true /\ okS oneNum (Then (One (Then d relabel)) client) optNum = false.
Proof. vm_compute. repeat split. Qed.

(* ---- 7: where rounding remains (tests).
   (a) public claim: One d is Any to a separately checked client;
   (b) a call: the contract of a body that answers 0 or () can only say Any;
       unfolding the call by hand changes the verdict;
   (c) All: the element class is gone even for one known answer. *)
Definition headPos := TupleCases s N (Then (Var 0) (Cases s bad Input)).
Example rounding_remains :
  setSummary oneNum [] Number (One d) = Stream (Group Any) single /\
  checkSets oneNum [] Any client optNum = false /\
  okS (Any,single) d (Any,single) = true /\
  okS (Any,single) (Then Self client) optNum = false /\
  okS (Any,single) (Then d client) optNum = true /\
  okS oneNum (Then (All (One (Or n1 z0))) headPos) oneNum = false /\
  run 1 (Then (All (One (Or n1 z0))) headPos) (Num 0) = ret (Num 0).
Proof. vm_compute. repeat split. Qed.

(* ---- 7: the other limits are where they were (tests). *)
Definition deep := Or (Cases s N (Cases s Input N)) (Cases s Input (Cases s N Input)).
Example limits_unchanged :
  okS oneNum (One (Or deep bad)) oneNum = false /\
  okS oneNum (Then (One (Or n1 t0)) (Cases s bad Input)) oneNum = true /\
  okS oneNum (Then (One (Or (Then (Lit (Tup [1])) Each) t0)) (Cases s bad Input)) oneNum = false /\
  okS (Any,single) (One (Or (Or (Then Self FilterNum) (Then Self (Then (All FilterNum) (TupleCases s t0 (Fail Tuple))))) bad)) (Any,single) = false.
Proof. vm_compute. repeat split. Qed.

(* ---- 3: contracts with a zero maximum, raw and wide bounds (tests of
   the checker against the evaluator on single terms; the enumerated
   search is in U20*.v). *)
Example odd_contracts :
  okS (Number,zero) (One (Or Self bad)) oneNum = false /\
  okS (Number,zero) (Then Self bad) (Number,zero) = true /\
  okS (Number, B 2 (Some 3)) (Then Self (Or Input Input)) (Number, B 4 (Some 6)) = true /\
  okS (Number, B 2 (Some 3)) (Then Self (Or Input Input)) (Number, B 5 (Some 6)) = false /\
  okS (Number, B 2 (Some 3)) (One (Or Self bad)) oneNum = true /\
  okS (Number, B 3 (Some 2)) Self (Number, B 3 (Some 2)) = false /\
  okS (Any, B 2 (Some 3)) (AssertOne (Then Self FilterNum)) oneNum = false.
Proof. vm_compute. repeat split. Qed.

Print Assumptions quiet_everywhere.
Print Assumptions sane_full.
Print Assumptions single_take.
Print Assumptions set_tidy.
Print Assumptions one_answer_collectors.
Print Assumptions any_reading_derives.
Print Assumptions junk_is_unsound.
Print Assumptions judge_total.
Print Assumptions one_answer_spellings.
Print Assumptions arm_runs.
Print Assumptions one_sharpens_count.
Print Assumptions relabel_runs.
Print Assumptions sets_introduce.
Print Assumptions rounding_remains.
Print Assumptions limits_unchanged.
Print Assumptions odd_contracts.
End Findings.

(* ------------------------------------------------------------------ *)
(* The harness of REVIEW-17 and REVIEW-18, extended to the set reading. *)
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
Definition oldF : consumer := fun t => match t with Number => StreamBounds.emit Number | Tuple => StreamBounds.Silent | Any => StreamBounds.scale optional (StreamBounds.emit Number) end.
Definition oldC : consumer := fun t => match t with Number => StreamBounds.Stream Number optional | Tuple => StreamBounds.Unproved | Any => StreamBounds.Unproved end.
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
(* Soundness of the set reading, row by row, against the evaluator. A
   test: for each expression, contract, local class and input class, both
   internal views at the identity consumer are compared with the runs
   under nine calls that are legal for the contract.                    *)
Module Sound.
Import Core Safety DisciplineChecks Review12Checks CheckedCore H H20 SetCore.
Import List Arith Bool. Import ListNotations.

Definition valsOf x := match x with
  | Zero => [Num 0] | Pos => [Num 1; Num 2; Num 5]
  | Empty => [Tup []] | Cons => [Tup [0]; Tup [3;0]; Tup [0;1;2]] end.
Fixpoint gives (vs : list value) (tail : trace) := match vs with [] => tail | v :: r => Give v (gives r tail) end.
Definition answerPool (t : shape) (n : nat) : list value :=
  match t with
  | Number => [Num n; Num 0; Num (S n); Num 0; Num 3]
  | Tuple => [Tup []; Tup [n]; Tup []; Tup [0;1]; Tup [2]]
  | Any => [Tup []; Num n; Num 0; Tup [1]; Num (S n)] end.
Definition rot {A} (l : list A) := match l with [] => [] | x :: r => r ++ [x] end.
Definition callsFor (q : spec) : list (value -> trace) :=
  let t := fst q in let l := lo (snd q) in
  let h := match hi (snd q) with Some h => h | None => l + 3 end in
  let mk (k : nat) (pool : nat -> list value) (tail : trace) : value -> trace :=
    fun v => match v with Num n => gives (firstn k (pool n)) tail | Tup _ => Wrong end in
  [ (fun _ => Cut);
    mk l (answerPool t) Done; mk h (answerPool t) Done;
    mk l (fun n => rot (answerPool t n)) Done; mk h (fun n => rot (answerPool t n)) Done;
    mk h (fun n => rot (rot (answerPool t n))) Done;
    mk (Nat.min h 1) (answerPool t) Cut; mk h (fun n => rot (answerPool t n)) Cut;
    (fun v => match v with Num 0 => gives (firstn l (answerPool t 0)) Done
                         | Num n => gives (firstn h (rot (answerPool t n))) Done | _ => Done end) ].
Definition inSet s v := contains s (classify v).
Fixpoint allIn s (tr : trace) := match tr with Give v r => inSet s v && allIn s r | Wrong => false | _ => true end.
Definition totalOK (p : totalView) (tr : trace) :=
  match p with
  | Unknown => true
  | Quiet => match tr with Done | Cut => true | _ => false end
  | Out s b => meetsb (Any, b) tr && allIn s tr
  end.
Definition firstOK (h : firstView) (tr : trace) :=
  match h with
  | Risk => true
  | Absent => match tr with Done | Cut => true | _ => false end
  | Found s sure => match tr with Wrong => false | Cut => true | Done => negb sure | Give v _ => inSet s v end
  end.
Definition contracts : list spec :=
  [(Number,single); (Number,optional); (Number,zero); (Number,many); (Any,single); (Any,optional);
   (Number, B 2 (Some 3)); (Any, B 2 (Some 3)); (Tuple, single); (Any, B 1 None); (Number, B 0 (Some 2))].
Definition rowOK q e g x :=
  let m := atRow (analyzeSets q e [g] (pack identityView)) x in
  forallb (fun call => forallb (fun l => forallb (fun v =>
    let tr := evalIn call [l] e v in totalOK (fst m) tr && firstOK (snd m) tr)
    (valsOf x)) (valsOf g)) (callsFor q).
Definition exprOK e := forallb (fun q => forallb (fun g => forallb (fun x => rowOK q e g x) atoms) atoms) contracts.
Definition failures (fam : list expr) :=
  fold_left (fun acc ie => if exprOK (snd ie) then acc else fst ie :: acc) (combine (seq 0 (length fam)) fam) [].
(* how many rows carry information, to show the test is not vacuous *)
Definition informative (fam : list expr) :=
  fold_left (fun acc e => fold_left (fun acc q => fold_left (fun acc g => fold_left (fun acc x =>
    match atRow (analyzeSets q e [g] (pack identityView)) x with
    | (Unknown, Risk) => acc | _ => S acc end) atoms acc) atoms acc) contracts acc) fam 0.

(* targeted family: producers, a collector or none, then a client *)
Definition bad := DisciplineChecks.fault.
Definition n1 := Lit (Num 1). Definition z0 := Lit (Num 0). Definition t0 := Lit (Tup []). Definition t1 := Lit (Tup [0]).
Definition d := Cases s Input (Cases s Input t0).
Definition pick := Cases s z0 t0.
Definition producers : list expr :=
  [Input; Self; d; pick; Or z0 t0; Or t0 n1; Or n1 t1; Or Self t0; Or (Then Self (Fail Number)) t1; Each;
   Then Self pick; Var 0; Or (Var 0) Input; Cases s t1 (Or Input t0); TupleCases s z0 (Or (Var 0) Input);
   Then Each pick; Or (Fail Number) Self; LetIn Self (Or (Var 0) (Var 1)); Or bad z0; Or z0 bad; All Self;
   Then Self Self; Or (Then FilterNum (Cases s (Fail Number) Input)) t0].
Definition wraps : list (expr -> expr) := [(fun e => e); One; AssertOne; All; (fun e => One (Or e t0)); (fun e => One (Then e FilterNum))].
Definition clients : list expr :=
  [Input; Inc; FilterNum; Each; Cases s Input bad; Cases s bad Input; TupleCases s z0 (Var 0); TupleCases s Input Input;
   AddVar 0; ConsVar 0; Self; Then FilterNum (Cases s Input bad); Or FilterNum t0; One (Or Each z0); AssertOne FilterNum;
   All FilterNum; LetIn Input (Or (Then FilterNum Inc) (Var 0)); Cases s t0 (Cases s Input t1)].
Definition targeted : list expr :=
  flat_map (fun p => flat_map (fun w => flat_map (fun c =>
    [Then (w p) c; LetIn (w p) (Then (Var 0) c); One (Then (w p) c); Or (w p) c; AssertOne (Then (w p) c)])
    clients) wraps) producers.
Fixpoint chunks (n : nat) (k : nat) (l : list expr) : list nat :=
  match n with 0 => [] | S m => length (failures (firstn k l)) :: chunks m k (skipn k l) end.
Example family_sound : chunks 5 400 family2 = [0;0;0;0;0].
Proof. vm_compute. reflexivity. Qed.
Example targeted_sound : length targeted = 12420 /\ forallb (Nat.eqb 0) (chunks 32 400 targeted) = true.
Proof. vm_compute. split; reflexivity. Qed.
Print Assumptions family_sound.
Print Assumptions targeted_sound.
End Sound.

(* ------------------------------------------------------------------ *)
(* Same runs, same verdict: the 1,742 expressions of REVIEW-18 under the
   seven categories and under the fifteen sets. A test.                 *)
Module Search.
Import Core CheckedCore H H20.
Import List Arith Bool. Import ListNotations.
(* (expressions, pairs with equal runs, of those: separated by the seven
   categories, by the sets, by each public summary, equal for the
   categories and separated by the sets, the reverse, separated by both) *)
Example set_search :
  (let t := onePass (prints3 family2) in
   (List.length family2, same t, dOrd t, dSet t, dPubO t, dPubS t, introduced t, repaired t, both t))
  = (1742, 16946, 8, 8, 6, 6, [], [],
     [(1230, 1232); (1086, 1126); (387, 1230); (346, 1191); (281, 1126); (281, 1086);
      (241, 1126); (241, 281)]).
Proof. vm_compute. reflexivity. Qed.
Print Assumptions set_search.
End Search.

(* ------------------------------------------------------------------ *)
(* Two further pairs, proved.                                           *)
Module Further.
Import Core Safety StreamBounds ContractLaws PathLaws Review12Checks DisciplineChecks
  Review18Checks SetCore.
Import List Arith Bool.
Import ListNotations. Import Repros.
Definition okS e := checkSets oneNum [] Number e optNum.
Definition okO' e := checkOrdered oneNum [] Number e optNum.
(* d with its inner zero spelled as the only element of [0]. Same runs.
   The seven categories rejected both in front of the client; the sets
   accept one. The cause is the tuple limit, as in order_introduces. *)
Definition viaElement := Then (Lit (Tup [0])) Each.
Definition dElement := Cases s Input (Cases s viaElement t0).
Theorem sets_sharpen_one_side :
  runsSame d dElement /\
  okO' (Then (One d) client) = false /\ okO' (Then (One dElement) client) = false /\
  okS (Then (One d) client) = true /\ okS (Then (One dElement) client) = false /\
  okS (Then dElement client) = false.
Proof. split; [intros call env [[|[|n]]|xs]; reflexivity|vm_compute; repeat split]. Qed.
(* The same d behind a recursive call. A contract names a shape, so the
   call site sees Any and the client is rejected, though the body is d. *)
Definition anyOne : spec := (Any, single).
Theorem contract_rounds :
  checkSets anyOne [] Number d anyOne = true /\
  checkSets anyOne [] Number (Then d client) (Number, optional) = true /\
  checkSets anyOne [] Number (Then Self client) (Number, optional) = false /\
  checkSets anyOne [] Number (Then (One Self) client) (Number, optional) = false.
Proof. vm_compute. repeat split. Qed.
Print Assumptions sets_sharpen_one_side.
Print Assumptions contract_rounds.
End Further.

(* ------------------------------------------------------------------ *)
(* Does One or AssertOne around a producer proved to give exactly one
   answer change the verdict of a client? A test over 1,614 producers
   that mix classes and 32 clients, one for each subset of the four
   classes: 16 that fault on the subset and 16 that count differently.  *)
Module Sweep.
Import Core Sizes Safety DisciplineChecks Review12Checks Review18Checks SetCore.
Import List Bool Arith NArith.
Import ListNotations. Import Repros.
Definition L := [Input; z0; n1; t0; Lit (Tup [0]); N; Self; Inc; FilterNum].
Definition ops : list (expr -> expr -> expr) := [Cases s; TupleCases s; Or; Then; LetIn].
Definition level1 := flat_map (fun op => flat_map (fun a => map (op a) L) L) ops.
Definition level2 := flat_map (fun op => flat_map (fun m => flat_map (fun l => [op m l; op l m]) L) level1) [Cases s; Or; Then].
Definition producers := L ++ level1 ++ level2.
Definition bits := [false;true].
Definition subsets := flat_map (fun a => flat_map (fun b => flat_map (fun c => map (fun d => (a,b,c,d)) bits) bits) bits) bits.
Definition clientOf (hit miss : expr) (m : bool*bool*bool*bool) :=
  let '(a,b,c,d) := m in let f (x : bool) := if x then hit else miss in
  select4 (f a) (f b) (f c) (f d).
Definition clients := map (clientOf bad z0) subsets ++ map (clientOf (Or z0 z0) N) subsets.
Definition contracts : list spec := [(Number,single);(Any,single);(Number,optional)].
Definition claims : list spec :=
  flat_map (fun t => map (fun b => (t,b)) [zero;single;optional;many;B 1 None;B 0 (Some 2);B 2 (Some 2)]) [Number;Any].
Fixpoint gains (a b : list bool) := match a,b with x::r,y::t => (negb x && y) || gains r t | _,_ => false end.
Section Probe.
Variable summary : spec -> shape -> expr -> effect.
Definition verdicts q x e := let p := summary q x e in map (fun r => certifies p r) claims.
(* (cases proved single, plain>One, One>plain, plain>AssertOne, AssertOne>plain) *)
Definition probe (a : expr) acc :=
  fold_left (fun acc q => fold_left (fun acc x =>
    if certifies (summary q x a) (Any,single) then
      fold_left (fun acc c =>
        let v0 := verdicts q x (Then a c) in
        let v1 := verdicts q x (Then (One a) c) in
        let v2 := verdicts q x (Then (AssertOne a) c) in
        let '(n,p1,o1,p2,o2) := acc in
        (S n, p1 + (if gains v1 v0 then 1 else 0), o1 + (if gains v0 v1 then 1 else 0),
              p2 + (if gains v2 v0 then 1 else 0), o2 + (if gains v0 v2 then 1 else 0))) clients acc
    else acc) [Number;Tuple] acc) contracts acc.
Definition sweep es := fold_left (fun acc a => probe a acc) es (0,0,0,0,0).
Definition firstDiff es := find (fun a => let '(_,p1,o1,p2,o2) := probe a (0,0,0,0,0) in negb (p1+o1+p2+o2 =? 0)) es.
End Probe.
Definition setS q x e := setSummary q [] x e.
Definition ordS q x e := sharedSummary q [] x e.
Definition small := L ++ level1 ++ firstn 1200 level2.
(* (cases where the producer is proved single, then how often the plain
   spelling is accepted at a claim where the One spelling is not, the
   reverse, and the same two for AssertOne) *)
Definition binary5 (u : nat*nat*nat*nat*nat) :=
  let '(a,b,c,d,e) := u in (N.of_nat a, N.of_nat b, N.of_nat c, N.of_nat d, N.of_nat e).
Example collectors_of_one_answer :
  List.length small = 1614 /\
  binary5 (sweep ordS small) = (104224, 1941, 0, 1941, 0)%N /\
  binary5 (sweep setS small) = (104224, 0, 0, 0, 0)%N.
Proof. vm_compute. repeat split. Qed.
Print Assumptions collectors_of_one_answer.
End Sweep.

(* ------------------------------------------------------------------ *)
(* Random closed programs of depth five against the evaluator, with
   ContractPaths.meetsb (proved equal to meets) as the oracle. A test.  *)
Module Random.
Import Core Sizes Safety ContractPaths Review12Checks SetCore.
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
Fixpoint programs (n : nat) (sd : N) : list expr :=
  match n with O => [] | S m => let '(e, s') := gen 5 0 sd in e :: programs m s' end.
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
Definition contracts : list spec :=
  [(Any,optional);(Number,single);(Number,optional);(Number,many);(Number,B 1 None);(Any,many);
   (Tuple,single);(Number,zero);(Any,single);(Tuple,many);(Number,B 2 (Some 3))].
Definition legalOn q (call : value -> trace) :=
  forallb (fun n => meetsb q (call (Num n))) (seq 0 30).
Definition pools := map (fun q => (q, filter (legalOn q) calls)) contracts.
Definition claims : list spec :=
  flat_map (fun t => map (fun b => (t,b))
    [zero;single;optional;many;B 1 None;B 2 (Some 3);B 0 (Some 2);B 2 None;B 1 (Some 2)]) [Number;Tuple;Any].
Definition inputs (x : shape) : list value :=
  match x with
  | Number => [Num 0; Num 1; Num 2; Num 3; Num 6]
  | Tuple => [Tup []; Tup [0]; Tup [2;0]; Tup [1;2;3]]
  | Any => [Num 0; Num 1; Num 2; Num 3; Num 6; Tup []; Tup [0]; Tup [2;0]; Tup [1;2;3]]
  end.
(* (accepted claims, violations) for one summary function *)
Definition audit (summary : spec -> shape -> expr -> effect) e :=
  fold_left (fun acc qp => let q := fst qp in
    if negb (valid q) then acc else
    fold_left (fun acc x =>
      let p := summary q x e in
      let ok := filter (fun r => valid r && certifies p r) claims in
      match ok with [] => acc | _ =>
        let runs := flat_map (fun call => map (fun v => evalIn call [] e v) (inputs x)) (snd qp) in
        fold_left (fun acc r =>
          (S (fst acc), if forallb (meetsb r) runs then snd acc else S (snd acc))) ok acc
      end) [Number;Tuple;Any] acc) pools (0,0).
Definition total summary es :=
  fold_left (fun acc e => let d := audit summary e in (fst acc + fst d, snd acc + snd d)) es (0,0).
Definition setS q x e := setSummary q [] x e.
Definition ordS q x e := sharedSummary q [] x e.
Definition batch n := programs 1000 (20261215 + N.of_nat n * 7919).
(* (claims accepted, claims some run violates), for the sets and for the
   seven categories *)
Definition binary2 (u : nat*nat) := (N.of_nat (fst u), N.of_nat (snd u)).
Example random_sound :
  map (fun n => let es := batch n in (binary2 (total setS es), binary2 (total ordS es))) [0; 1] =
  [((76325, 0), (76325, 0)); ((82689, 0), (82689, 0))]%N.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions random_sound.
End Random.
```
