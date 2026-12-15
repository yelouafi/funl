# Twentieth review, of the model at da7990c

A check of the commit `da7990c`, "Prove SetTyped sound from the rules and
characterize public typing contexts". There is no response file this
round. The claims are in the rewritten [ANSWER-SETS.md](ANSWER-SETS.md),
the README and seven new modules. [REVIEW.md](REVIEW.md) to
[REVIEW-19.md](REVIEW-19.md) cover the earlier models.

The push does four things. It states laws for a reading and proves
soundness from them by induction on the rules. It takes the proof of
REVIEW-19 about collectors of one answer into the model and finds where
the runs still differ. It proves that equal interfaces are exactly what
source contexts cannot tell apart by typing. And its documents now call
`SetTyped` the reference typing judgment. No checker changed.

The short version:

- The claims are accurate, and nothing unsound was found.
- Finding 1 of REVIEW-19 is answered. Soundness no longer depends on the
  solver or on the circuits.
- Question 2 of the response to REVIEW-18, which REVIEW-19 answered with
  an argument, is now a theorem.
- The documents record as made a choice that REVIEW-19 left to the owner:
  which checker is the definition.
- Every pair with equal runs and different verdicts that this review
  found traces to a limit with a rule that fits in a sentence. One limit
  should be renamed: it is about an expression written twice, and a call
  is one case of it.

Every Coq claim below that is not already in the model is in the appendix
unless the text says otherwise.

> **Owner note, added after the review.** The owner has confirmed the
> choice: `SetTyped` is the reference typing judgment for the Coq model.
> The wording of the documents on this point stands, and item 1 of "For
> the owner" is settled. The other items of that list are still open. The
> text of the review is otherwise as first pushed.

## Verified

- The 121 modules compile under Coq 8.16.1. `coqchk -silent` passes on
  each. All 680 `Print Assumptions` report `Closed under the global
  context`, 40 of them new. There is no `Admitted` and no axiom.
- The 121 modules also compile under Coq 8.18.0 with no change, as the
  README now says. `OrderedRules.solved` is fixed.
- Of the modules that existed at `2080700`, three changed:
  `OrderedRules.v` in the proof of `solved`, `SetCore.v` in its exports
  and `SetDemands.v` in one import. No statement changed.
- The optional recipe of the README, which extracts the module `Sweep`
  from REVIEW-19.md by line number, compiles and proves its statement.
- `npm run test:checked-core` reports 131 exact matches and 4 expected
  differences.
- The appendix below compiles under Coq 8.16.1 and under 8.18.0, with
  17 closed `Print Assumptions`. `coqchk -bytecode-compiler yes -silent`
  passes on it.

## The claims are accurate

- `judge_sound`, `derivable_sound` and `derivable_recursion` hold for any
  reading that satisfies `SoundReading`. `set_reading_sound` and
  `ordered_reading_sound` prove the ten laws for both readings.
- `set_typing_direct` and `set_recursion_direct` have exactly the
  statements of `set_typing_sound` and `set_recursion`
  (`direct_is_same_statement`).
- `typed_single_collectors` is about rows inside the declared domain, as
  the note says. `typed_single_runs` is an equivalence.
- `witness_ok` is about admissible tables: unknown, silent, or an answer
  set whose maximum is absent, or positive and at least the minimum.
  `abstract_source` covers the tables that are not admissible.
- `typing_characterization` quantifies over every `PathLaws.context` and
  every valid claim, and `public_characterization` over every context and
  every claim. Both are at a numeric input with no locals, for a valid
  contract. The note says each of these.

## What improved

- **Finding 1 of REVIEW-19.** The second of the two steps proposed there
  is done: laws for a reading, and soundness from the laws by induction
  on `Judge`. The proofs of `set_reading_sound` and `set_typing_direct`
  use no circuit, no `solveRows` and no `judge_exact`. This was checked
  by listing their dependencies, and the lists are not in the appendix.
  The laws cannot be met vacuously: if every row means "any trace", every
  public promise is `Unproved` and nothing is derivable
  (`vacuous_public`, `vacuous_types_nothing`). The model's
  `junk_fails_laws` refutes the reading of REVIEW-19.
- **Question 2 of the response to REVIEW-18.** No two interfaces differ only at a
  consumer that no program can express. `abstract_source` proves it,
  including intervals that are inconsistent and maxima of zero.
- **A correction to REVIEW-19.** That review said "`One a = a` when `a`
  gives one answer" holds wherever the checker can count to one. That is
  true of typing. `typed_single_runs` and
  [CollectorCut.v](CollectorCut.v) show that the runs differ in exactly
  one case, a call that is cut off after its answer, where `a` ends in a
  cut, `One a` finishes and `AssertOne a` cuts before answering. All three
  meet the claim (`cut_meets_single`). The law is a typing law and is
  rightly kept out of the 26.
- **Portability.** Both versions of Coq build the model unpatched.

## Findings

### 1. What the rules still leave to functions

The rules are now a definition with a meaning that does not pass through
the algorithm. Three things remain as they were:

- `Judge` is total and generic over a record. A fault is a row, and
  rejection happens only where a row meets the public claim.
- The content is in functions: `offer`, `numericRow`, `addRow` and
  `consRow` in the rules, and `addFirst`, `joinFirst`, `scaleViews`,
  `giveSet`, `firstOut` and `assertOut` in `setReading`. The laws say what
  each must guarantee. They do not say what each returns.
- Completeness and the principal row still rest on `judge_exact` and the
  solver.

So soundness answers "is an accepted program safe" from the rules alone.
"Which programs are accepted" is still answered by computing. Whether
that is enough for a definition is the owner's choice. If it is not, the
remaining step is the first one of REVIEW-19: the judgment written for
the sets alone, with the ten operations spelled out as rules.

### 2. The characterisation needs a valid contract

For an inconsistent contract every verdict of `checkSets` is false, so
any two expressions agree in every context (`invalid_public`). Under
`(Number, B 3 (Some 2))`, `Input` and `Fail Number` are `same_public`,
their interfaces differ, and `setEqual` is not true
(`valid_needed_public`). The premise `valid q` of
`public_characterization` is therefore necessary. Whether
`typing_characterization` needs it is not known.

ANSWER-SETS.md and the README state the condition.
[docs/departures.md](../../docs/departures.md) says "Interface equality
captures all public typing distinctions in the model's source contexts"
without it. No program is accepted under such a contract, so this is a
matter of wording.

The fixed numeric input and the empty list of locals lose nothing,
because a context can install both (`contexts_reach_rows`).

### 3. Equal interfaces say nothing more about runs than the typing does

The note gives the cutoff as its example of equal typings and different
runs, and docs/departures.md says interface equality "can equate
expressions whose runs differ at a recursive cutoff". The cutoff is the
whole difference only among typed expressions of one answer. In general:

| Pair with equal interfaces                       | Runs                   | Lemma                   |
| ------------------------------------------------ | ---------------------- | ----------------------- |
| `Lit (Num 1)` and `Lit (Num 2)`                  | different values       | `same_class_values`     |
| `Or 1 2` and `Or 2 1`, on literals               | different order        | `same_class_order`      |
| A safe term the checker cannot type, and a fault | an answer, and `Wrong` | `unproved_same_typings` |

This is what a type is, and none of it is a defect. The three relations
stand as follows:

| Relation                                           | Witness                                          |
| -------------------------------------------------- | ------------------------------------------------ |
| The 26 laws preserve runs and interfaces           | `coherence26`                                    |
| Equal runs do not give equal interfaces            | `same_runs_different_typings`, `two_occurrences` |
| Equal interfaces do not give equal runs            | `same_typings_different_runs`, the table above   |
| Runs and interfaces agree on more than the 26 laws | `one_over_cases_runs`, `one_over_cases`          |

The last row is a law the list does not have: `One (Cases t a b)` and
`Cases t (One a) (One b)` have equal runs and equal interfaces for every
`a`, `b` and contract. It could join the list.

### 4. An expression written twice is analysed twice

`d` answers `0` on the inputs 0 and 1 and the empty tuple on larger
numbers. `keepNum` keeps a number and `keepEmpty` keeps an empty tuple, so
exactly one of them answers after `d`. Three spellings with equal runs
(`copied_runs`, `two_occurrences`):

| Spelling                                                             | At `(Any, single)` |
| -------------------------------------------------------------------- | ------------------ |
| `Then (One d) (Or keepNum keepEmpty)`                                | accepted           |
| `Or (Then (One d) keepNum) (Then (One d) keepEmpty)`                 | rejected           |
| `LetIn (One d) (Or (Then (Var 0) keepNum) (Then (Var 0) keepEmpty))` | accepted           |

In the second, each copy of `One d` may answer a number or a tuple
independently of the other, so the count is zero to two. No call is
involved.

A sweep of 28 schematic laws over 21 operands (`law_sweep`, a test) finds
that 24 have no instance with equal runs and different set results. They
include collectors over `Cases` and `TupleCases`, `Then` and `LetIn` over
`Cases`, and the absorption of one collector by another. Four fail:

| Law                                                            | Equal runs | Different | With no call |
| -------------------------------------------------------------- | ---------- | --------- | ------------ |
| `Then (One a) (Or b c) = Or (Then (One a) b) (Then (One a) c)` | 2,646      | 124       | 3            |
| The same with `AssertOne`                                      | 2,646      | 7         | 1            |
| `One (Or a b) = One (Or a (Then (Then a (Fail Number)) b))`    | 348        | 2         | 0            |
| `LetIn (One a) (Or b (Var 0)) = Or (LetIn (One a) b) (One a)`  | 441        | 27        | 0            |

Each of the four runs one operand twice on the same input where the
other side runs it once. The laws that copy an operand into the two
branches of a `Cases` (19 to 22) hold, because only one copy runs. Of 160 failing
instances, 156 contain a call, which is the limit REVIEW-17 called
agreement between calls. The other four are of the kind above, which
REVIEW-17 listed under depth as `sequenced_gap`. They are one limit: two
occurrences of an expression are analysed independently, whether the
unknown they share is the reply of a call or the class of a predecessor.
The rule a programmer can be told is to bind a search once if two places
must see the same answer. The list of limits should name it that way.

### 5. The documents record one of the owner's choices as made

REVIEW-19 left four choices to the owner. The documents now say:

| Choice of REVIEW-19                      | Wording at `da7990c`                                                                                                        |
| ---------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- |
| Which checker is the definition          | "SetTyped is the reference typing judgment for this Coq model" (README; ANSWER-SETS.md and docs/departures.md say the same) |
| Whether the rules are the definition     | "The reference interpretation is `setReading`", with no marker that this is open                                            |
| Whether a contract keeps to three shapes | "The reference choice applies only to this Coq model. The funl Machine and the public contract language are unchanged"      |
| The demand policy under `One`            | "remains provisional" (ANSWER-SETS.md, docs/departures.md)                                                                  |

The earlier sentence of docs/departures.md, "These choices remain
experimental. They do not settle the design of funl or Verse", is
replaced by "These proofs apply only to the research model".

The choice is the one REVIEW-19 pointed towards, and the model stays
under "Separate research model". I report the wording and do not judge
whether the owner agreed. If the owner did, the documents could say so.
If not, the first row is the agent's proposal.

The owner has since confirmed the first row (see the owner note at the
top). The other three rows are as the table says.

### 6. Proportion

- **Two proofs of one theorem.** `set_typing_sound` through circuits and
  `set_typing_direct` through the rules have the same statement. The
  circuits are still needed for the interface and the collector laws.
- **The equality procedure.** `setEqual` did not return in 235 s on the
  pair `safeUnproved` and `bad` of the appendix, two small terms, so the
  appendix proves that `sameSet` by hand. `public_characterization` is a specification of what
  equality means and not a check that can be run. The figure is not in
  the appendix.
- **Three checkers.** With `SetTyped` as the reference, the four-class
  and the seven-category checkers are comparisons.

## The limits, in one list

| Limit                       | Rule a programmer can be told                       | Witness                        |
| --------------------------- | --------------------------------------------------- | ------------------------------ |
| Depth                       | only zero and positive are told apart               | `same_runs_different_typings`  |
| Tuple length and elements   | only empty and non-empty are told apart             | `limits_unchanged` (REVIEW-19) |
| An expression written twice | bind a search once if two places must agree         | `two_occurrences`              |
| Contracts                   | a claim is a shape and an interval                  | `rounding_remains` (REVIEW-19) |
| Order                       | only the class of the first answer is known         | `first_by_head` (REVIEW-18)    |
| Cutoff                      | a typing does not say where a run that is cut stops | `same_typings_different_runs`  |

I found no pair with equal runs and different verdicts outside the first
five. That is the result of the sweep and of the searches of the earlier
reviews. It is not a theorem. The sixth runs the other way: it is the
one place where typed expressions of one answer have equal typings and
different runs.

## For the owner

1. Confirm or reverse the reference judgment, and have the documents say
   which (finding 5). Settled: confirmed by the owner.
2. Decide whether the rules with their operations as functions are the
   definition (finding 1).
3. Decide whether "an expression written twice" is an accepted limit
   (finding 4).
4. A contract of three shapes, and the demand policy under `One`, are
   where REVIEW-19 left them.

## Not checked

- `typing_characterization` under an inconsistent contract.
- Laws with two or more nested collectors beyond the 28 schemas, and a
  family of two operators.
- `setEqual` on the pair of finding 6, to completion.
- The soundness search of REVIEW-19 was rerun on the 1,742 expressions
  with no failure. No checker changed, and the rerun is not in the
  appendix.
- `law_sweep` compares runs by a fingerprint and is a test.
- The README, beyond its opening, its build list and the optional recipe.
- The appendices of the earlier reviews were not rebuilt.

## Appendix: checks

```coq
(* Appendix of REVIEW-20. Compile after the model modules of da7990c.
   Lemmas with quantifiers are proofs. Statements proved by vm_compute are
   tests of the executable checkers on the stated terms. About two
   minutes, nearly all of it in the module Laws, which is a test. *)
Require Core Safety StreamBounds Discipline Principal DisciplineChecks Review12Checks CheckedCore
  ContractLaws PathLaws.
Require SetCore SetSound SetLaws SetCollectors SetInterface ReadingSound SetRuleSound
  PublicContexts CollectorCut.
From Coq Require List Bool Arith Lia.

(* ------------------------------------------------------------------ *)
(* Findings 1 to 4.                                                     *)
Module Findings.
Import Core Safety StreamBounds DisciplineChecks Review12Checks CheckedCore ContractLaws PathLaws.
Import SetCore SetSound SetLaws SetCollectors SetInterface ReadingSound SetRuleSound PublicContexts CollectorCut.
Import List Bool Arith Lia. Import ListNotations.

Definition bad := DisciplineChecks.fault.
Definition n1 := Lit (Num 1). Definition z0 := Lit (Num 0). Definition t0 := Lit (Tup []).
Definition d := Cases s Input (Cases s Input t0).
Definition pick := Cases s z0 t0.
Definition okS q e r := checkSets q [] Number e r.

(* ---- 1: the laws cannot be met vacuously. If every row means "any
   trace", public_ok forces every public promise to be Unproved, and
   then nothing at all is derivable. *)
Lemma vacuous_public A (R : reading A) :
  SoundReading R (fun _ _ => True) -> forall p, public R p = Unproved.
Proof.
  intros L p. pose proof (public_ok L p Wrong I) as H.
  destruct (public R p) as [| |c b]; [reflexivity|destruct H; discriminate|].
  destruct H as [G _]. unfold good in G. cbn in G. tauto.
Qed.
Lemma vacuous_types_nothing A (R : reading A) q e r :
  SoundReading R (fun _ _ => True) -> ~ Derivable R q [] Number e r.
Proof.
  intros L D. destruct (D [] Zero (Forall2_nil _) eq_refl) as [p [_ H]].
  rewrite (@vacuous_public _ _ L) in H. exact H.
Qed.

(* ---- 5: the two public soundness theorems are one statement. *)
Example direct_is_same_statement : True.
Proof.
  pose proof (set_typing_direct : ltac:(let t := type of set_typing_sound in exact t)) as _.
  pose proof (set_recursion_direct : ltac:(let t := type of set_recursion in exact t)) as _.
  exact I.
Qed.

(* ---- 2: public_characterization needs valid q. For an invalid
   contract every verdict is false, so any two expressions agree in every
   context, while their interfaces differ. *)
Lemma invalid_public q a b : valid q = false -> same_public q a b.
Proof. intros V C _ r. unfold checkSets. now rewrite V. Qed.
Definition rawQ : spec := (Number, B 3 (Some 2)).
Example valid_needed_public :
  same_public rawQ Input (Fail Number) /\ ~ sameSet rawQ Input (Fail Number) /\
  ~ (setEqual rawQ Input (Fail Number) = true).
Proof.
  assert (N : ~ sameSet rawQ Input (Fail Number)).
  { intro H. pose proof (proj1 (H [] Zero) emit) as E. vm_compute in E. discriminate. }
  split; [apply invalid_public; reflexivity|]. split; [exact N|].
  intro E. apply N, setEqual_iff, E.
Qed.

(* ---- 2: same_typings fixes a numeric input and no locals, yet sees
   tuple rows and locals, because a context can install them (tests). *)
Example contexts_reach_rows :
  okS oneNum FilterNum oneNum = true /\ okS oneNum Input oneNum = true /\
  okS oneNum (Then t0 FilterNum) (Any,zero) = true /\ okS oneNum (Then t0 Input) (Any,zero) = false /\
  okS oneNum (LetIn z0 (LetIn t0 (Var 0))) (Tuple,single) = true /\
  okS oneNum (LetIn z0 (LetIn t0 (Var 1))) (Tuple,single) = false.
Proof. vm_compute. repeat split. Qed.

(* ---- 4: what equal interfaces say about runs: nothing beyond what
   each typing says. Equal interfaces with different values, different
   order, and a fault on one side only (both rows are "no guarantee"). *)
Lemma same_class_values q : sameSet q n1 (Lit (Num 2)).
Proof. intros G x. apply alike_refl. Qed.
Lemma same_class_order q : sameSet q (Or n1 (Lit (Num 2))) (Or (Lit (Num 2)) n1).
Proof. intros G x. apply alike_refl. Qed.
Definition safeUnproved := Then (Lit (Tup [1])) (Then Each (Cases s bad Input)).
Example unproved_runs :
  run 1 safeUnproved (Num 0) = ret (Num 0) /\ run 1 bad (Num 0) = Wrong.
Proof. split; vm_compute; reflexivity. Qed.
Lemma unproved_same_set : sameSet oneNum safeUnproved bad.
Proof.
  intros G x.
  assert (E : forall y, setCircuit oneNum safeUnproved G y =
    Scale (B 1 None) (Branch Reject (Branch (Read Zero) (Read Pos)))) by (intros []; reflexivity).
  assert (F : forall y, setCircuit oneNum bad G y = Reject) by (intros []; reflexivity).
  rewrite E, F. split; intro k; cbn; reflexivity.
Qed.
Lemma unproved_same_typings : same_typings oneNum safeUnproved bad.
Proof. apply (proj1 (typing_characterization oneNum _ _ eq_refl)), unproved_same_set. Qed.
(* AssertOne loop cutting where loop answers and then cuts is within the
   claim: a cut before or after the answer both meet (Number, single). *)
Example cut_meets_single :
  meets oneNum Cut /\ meets oneNum (Give (Num 0) Cut) /\ meets oneNum (ret (Num 0)).
Proof. unfold meets, good, counted. cbn. repeat split; auto; try lia; intros []. Qed.

(* ---- 6: a collector law outside the 26 that holds: One distributes
   over Cases, runs and interfaces, for all a, b and contracts. *)
Lemma one_over_cases_runs t a b : runsSame (One (Cases t a b)) (Cases t (One a) (One b)).
Proof. intros call env [[|n]|xs]; reflexivity. Qed.
Lemma one_over_cases q t a b : sameSet q (One (Cases t a b)) (Cases t (One a) (One b)).
Proof.
  intros G x. destruct x; cbn [setCircuit]; try apply alike_refl. apply take_branch.
Qed.

(* ---- 6: a law with equal runs that fails: a one-answer search used
   by two alternatives. Two occurrences of the same search are analysed
   independently, even without a call. Binding it once restores the verdict. *)
Definition keepNum := FilterNum.
Definition keepEmpty := Then (All FilterNum) (TupleCases s t0 (Fail Tuple)).
Definition shared := Then (One d) (Or keepNum keepEmpty).
Definition copied := Or (Then (One d) keepNum) (Then (One d) keepEmpty).
Definition bound := LetIn (One d) (Or (Then (Var 0) keepNum) (Then (Var 0) keepEmpty)).
Lemma copied_runs : runsSame shared copied /\ runsSame shared bound.
Proof. split; intros call env [[|[|n]]|xs]; reflexivity. Qed.
Example two_occurrences :
  okS oneNum shared (Any,single) = true /\ okS oneNum copied (Any,single) = false /\
  okS oneNum copied (Any, B 0 (Some 2)) = true /\ okS oneNum bound (Any,single) = true.
Proof. vm_compute. repeat split. Qed.

Print Assumptions vacuous_public.
Print Assumptions vacuous_types_nothing.
Print Assumptions direct_is_same_statement.
Print Assumptions invalid_public.
Print Assumptions valid_needed_public.
Print Assumptions contexts_reach_rows.
Print Assumptions same_class_values.
Print Assumptions same_class_order.
Print Assumptions unproved_runs.
Print Assumptions unproved_same_set.
Print Assumptions unproved_same_typings.
Print Assumptions cut_meets_single.
Print Assumptions one_over_cases_runs.
Print Assumptions one_over_cases.
Print Assumptions copied_runs.
Print Assumptions two_occurrences.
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
(* Finding 4: a sweep of 28 schematic laws over a pool of 21 operands.
   A test. Runs are compared by a fingerprint of 6 calls, 8 locals and 8
   inputs, and the set reading by its internal results under 5 contracts,
   4 local classes, 3 consumers and 4 rows.                             *)
Module Laws.
Import Core Safety DisciplineChecks Review12Checks CheckedCore H H20 SetCore.
Import List Arith Bool. Import ListNotations.
Definition bad := DisciplineChecks.fault.
Definition n1 := Lit (Num 1). Definition z0 := Lit (Num 0). Definition t0 := Lit (Tup []). Definition t1 := Lit (Tup [0]).
Definition d := Cases s Input (Cases s Input t0).
Definition pick := Cases s z0 t0.
Definition pool : list expr :=
  [Input; z0; n1; t0; t1; Fail Number; Self; d; pick; Or z0 t0; Or t0 n1; Var 0; Each; Inc; FilterNum;
   Or Input bad; bad; Or Self t0; Then Self pick; AddVar 0; Or (Then Self (Fail Number)) Input].
Definition law := (list expr -> expr * expr)%type.
Definition a3 (f : expr -> expr -> expr -> expr * expr) : list (expr * expr) :=
  flat_map (fun a => flat_map (fun b => map (fun c => f a b c) [Input; pick; FilterNum; Or z0 t0; Self; Var 0]) pool) pool.
Definition a2 (f : expr -> expr -> expr * expr) : list (expr * expr) :=
  flat_map (fun a => map (fun b => f a b) pool) pool.
Definition a1 (f : expr -> expr * expr) : list (expr * expr) := map f pool.
Definition laws : list (nat * list (expr * expr)) :=
  [ (1, a2 (fun a b => (One (Cases s a b), Cases s (One a) (One b))));
    (2, a2 (fun a b => (AssertOne (Cases s a b), Cases s (AssertOne a) (AssertOne b))));
    (3, a2 (fun a b => (All (Cases s a b), Cases s (All a) (All b))));
    (4, a2 (fun a b => (One (TupleCases s a b), TupleCases s (One a) (One b))));
    (5, a2 (fun a b => (AssertOne (TupleCases s a b), TupleCases s (AssertOne a) (AssertOne b))));
    (6, a2 (fun a b => (All (TupleCases s a b), TupleCases s (All a) (All b))));
    (7, a1 (fun a => (One (All a), All a)));
    (8, a1 (fun a => (AssertOne (All a), All a)));
    (9, a1 (fun a => (AssertOne (One a), One a)));
    (10, a1 (fun a => (One a, a)));
    (11, a1 (fun a => (AssertOne a, a)));
    (12, a1 (fun a => (All (One a), All a)));
    (13, a2 (fun a b => (Then (One a) (One b), One (Then (One a) b))));
    (14, a3 (fun a b c => (Then (One a) (Or b c), Or (Then (One a) b) (Then (One a) c))));
    (15, a3 (fun a b c => (Then (AssertOne a) (Or b c), Or (Then (AssertOne a) b) (Then (AssertOne a) c))));
    (16, a2 (fun a b => (One (Or a b), One (Or a (Then (Then a (Fail Number)) b)))));
    (17, a2 (fun a b => (LetIn a (Then (Var 0) FilterNum), Then a FilterNum)));
    (18, a2 (fun a b => (All (Or a (Fail Number)), All a)));
    (19, a3 (fun a b c => (Then (Cases s a b) c, Cases s (Then a c) (Then b c))));
    (20, a3 (fun a b c => (Then (TupleCases s a b) c, TupleCases s (Then a c) (Then b c))));
    (21, a3 (fun a b c => (LetIn (Cases s a b) c, Cases s (LetIn a c) (LetIn b c))));
    (22, a2 (fun a b => (Or (Cases s a (Fail Number)) (Cases s (Fail Number) b), Cases s a b)));
    (23, a2 (fun a b => (One (Or a b), Or (One a) (One (Then (One (Or (Then a (Fail Number)) b)) Input)))));
    (24, a2 (fun a b => (AssertOne (Then (One a) b), Then (One a) (AssertOne b))));
    (25, a2 (fun a b => (All (Then (One a) b), Then (One a) (All b))));
    (26, a2 (fun a b => (LetIn (One a) (Or b (Var 0)), Or (LetIn (One a) b) (One a))));
    (27, a1 (fun a => (Or (One a) (One a), Then (One a) (Or Input Input))));
    (28, a2 (fun a b => (One (Then a (Or b (Fail Number))), One (Then a b)))) ].
Definition sweep (l : list (expr * expr)) :=
  fold_left (fun acc ab => let '(n, r, dd, w) := acc in
    let a := fst ab in let b := snd ab in
    if list_beq trace_beq (runsOf a) (runsOf b) then
      if list_beq views_beq (setOf a) (setOf b) then (S n, S r, dd, w)
      else (S n, S r, S dd, if dd <? 3 then ab :: w else w)
    else (S n, r, dd, w)) l (0, 0, 0, []).
Fixpoint calls e :=
  match e with
  | Self => true
  | Or a b | Then a b | LetIn a b | Cases _ a b | TupleCases _ a b => calls a || calls b
  | One a | All a | AssertOne a => calls a
  | _ => false
  end.
Definition differs (ab : expr * expr) :=
  list_beq trace_beq (runsOf (fst ab)) (runsOf (snd ab)) &&
  negb (list_beq views_beq (setOf (fst ab)) (setOf (snd ab))).
(* per law: instances, instances with equal runs, of those with different
   set results, and of those the instances with no call anywhere *)
Definition counts (l : list (expr * expr)) :=
  let '(n, r, dd, _) := sweep l in
  (n, r, dd, List.length (filter (fun ab => differs ab && negb (calls (fst ab))) l)).
Example law_sweep :
  map (fun l => (fst l, counts (snd l))) laws =
  [(1, (441, 441, 0, 0)); (2, (441, 441, 0, 0)); (3, (441, 441, 0, 0)); (4, (441, 441, 0, 0));
   (5, (441, 441, 0, 0)); (6, (441, 441, 0, 0)); (7, (21, 21, 0, 0)); (8, (21, 21, 0, 0));
   (9, (21, 16, 0, 0)); (10, (21, 14, 0, 0)); (11, (21, 12, 0, 0)); (12, (21, 15, 0, 0));
   (13, (441, 441, 0, 0)); (14, (2646, 2646, 124, 3)); (15, (2646, 2646, 7, 1));
   (16, (441, 348, 2, 0)); (17, (441, 441, 0, 0)); (18, (441, 441, 0, 0));
   (19, (2646, 2646, 0, 0)); (20, (2646, 2394, 0, 0)); (21, (2646, 1134, 0, 0));
   (22, (441, 441, 0, 0)); (23, (441, 59, 0, 0)); (24, (441, 336, 0, 0));
   (25, (441, 336, 0, 0)); (26, (441, 441, 27, 0)); (27, (21, 21, 0, 0)); (28, (441, 441, 0, 0))].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions law_sweep.
End Laws.
```
