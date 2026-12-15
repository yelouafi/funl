# Seventeenth review, of the model at c7e06bc

A check of [REVIEW-16-RESPONSE.md](REVIEW-16-RESPONSE.md) with the
rewritten [DISCIPLINE.md](DISCIPLINE.md) and twelve new modules:
[Classes.v](Classes.v), [ClassOrder.v](ClassOrder.v),
[ClassTyping.v](ClassTyping.v), [ClassSound.v](ClassSound.v),
[ClassPrincipal.v](ClassPrincipal.v),
[ClassSubstitution.v](ClassSubstitution.v),
[ClassComposition.v](ClassComposition.v), [ClassZero.v](ClassZero.v),
[ClassLaws.v](ClassLaws.v), [ClassInclusion.v](ClassInclusion.v),
[CheckedCore.v](CheckedCore.v) and [Review16Checks.v](Review16Checks.v).
[REVIEW.md](REVIEW.md) to [REVIEW-16.md](REVIEW-16.md) cover the earlier
models.

The push replaces the typing judgment. The first prototype of REVIEW-16 is
now the definition: four classes of value that do not overlap, tables
indexed by class, the rule for a search of no answers, and shared consumer
tables in the decision procedure. The evaluator and the frozen checker are
unchanged, and the earlier judgment is kept as `Discipline.Typed`.

The short version:

- The response is accurate. No theorem claims more than its statement.
- The new judgment is a defensible definition: one inductive judgment,
  proved sound, decided exactly, with the sixteen laws as equalities that
  hold for every consumer.
- It is measurably more coherent than the one it replaces.
- What it still gets wrong reduces to a short list of limits, each of
  which can be stated in a sentence. The one a programmer will meet first
  is that the classes are one step deep.
- The push settles the decisions that REVIEW-15 and REVIEW-16 left to the
  owner, and the documents present them as the current rules.

Every Coq claim below that is not already in the model is in the appendix
unless the text says otherwise.

## Verified

- The seventy-three modules compile under Coq 8.16.1. `coqchk -silent`
  passes on each. All 499 `Print Assumptions` report `Closed under the
  global context`, 42 of them new. There is no `Admitted` and no axiom.
- Every module that existed at `8c34aa2` is byte-identical.
- The twelve new modules also compile under Coq 8.18.0.
- The appendix below compiles under Coq 8.16.1 and under 8.18.0, with
  23 closed `Print Assumptions`. `coqchk` passes on it. It takes about four
  minutes, nearly all of it in the search of "What improved".
- On 20,000 random closed programs, 11 contracts, 3 input shapes and 27
  claims, `certifies (summaryOf …)` and the prototype of REVIEW-16 with its
  zero rule give the same verdict every time. The adoption is faithful.
  This test needs the prototype and is not in the appendix.

## The response is accurate

Each row of "What is now proved" is as strong as its prose. Three notes on
scope, none of which is an overclaim:

- "A rejection rules out a derivation" is `decide_typing`, about
  `checkClaim`. `checkAnnotation` can also reject because a contract or a
  claim is inconsistent (`annotation_exact`, `raw_invalid`).
- `frozen_compatible` is about closed bodies at a numeric input with the
  claim equal to the contract.
- `canonical_infer` is about `infer`. `Derive` can still state a stream of
  no answers through `DSub`, harmlessly.

On the two places the response asks to be examined:

**`retains_typings`.** It is the right statement, and it covers open terms
and joined inputs. The premise `valid q` is necessary (`valid_needed`).
Under the contract `(Number, B 1 (Some 0))` the earlier judgment types
`Self` at that contract and the new one does not. The lost typing was
true, because every legal call under that contract cuts off
(`cut_only_legal`). Both annotation checkers reject the contract, as the
response says.

**Tables and public claims.** `Typed` is not vacuous: every list of shapes
has an assignment of classes. `Self` has no typing at an input of shape
`Any` (`self_needs_number`), which matches the evaluator. I found no case
where `summaryOf` and the tables disagree. What a programmer can see is
finding 3 below.

## What improved

- **Recovered proofs.** `recovered_counts` and `battery_counts` reproduce
  the figures of REVIEW-16: 361 to 438 of 868, and 651 to 834 of 1,925.
- **Same runs, same verdict.** Among the 897 expressions with at most one
  operator and one local, 3,538 pairs have equal runs on a fingerprint of
  calls, locals and inputs. The earlier transformer gives different
  summaries on 100 of those pairs. The new tables do on one. No pair is
  equal for the earlier transformer and different for the new one
  (`one_operator_search`, a test).
- **Laws without a side condition.** `coherence` holds for every consumer
  table, so the monotonicity premise of the earlier `principal` is gone.
  The unit laws that failed in the prototype are theorems.
- **More laws for free.** The seven laws REVIEW-15 found outside the
  sixteen are also equalities of tables, so by `tables_context` they hold
  in every context (`unlisted_tables`, `unlisted_everywhere`). They could
  join `equation` at no cost.
- **Nothing lost,** as a theorem and not a sample.

## Findings

### 1. Five decisions were taken that the reviews left to the owner

| Decision of REVIEW-16                        | Taken as                        |
| -------------------------------------------- | ------------------------------- |
| Does case analysis enter the definition?     | Yes                             |
| How deep are the classes?                    | Fixed at one step               |
| Is the type an ordered word set?             | No, left open                   |
| Is agreement between calls in the judgment?  | No, a documented limit          |
| Is code after a search of no answers exempt? | Yes (REVIEW-15, third decision) |

[DISCIPLINE.md](DISCIPLINE.md), the README and
[docs/departures.md](../../docs/departures.md) present these as the
current rules. The response says "I adopted" and does not say that the
owner agreed. The choices are reasonable and reversible, since the earlier
judgment is kept. They still need the owner's confirmation, and the
documents should say whether they have it.

### 2. One step works, two do not

The classes separate zero from positive and empty from non-empty. A
predecessor is an unknown number, a tail is an unknown tuple, and an
element is an unknown number. Each pair below has equal runs, proved
(`depth_numbers`, `depth_tuples`, `all_length`, `sequenced_gap`,
`zero_by_depth`):

| Accepted                               | Rejected                                      |
| -------------------------------------- | --------------------------------------------- |
| Literal `1` into one `Cases`           | Literal `2` into two                          |
| `Inc`, then one `Cases`                | `Inc` twice, then two                         |
| Literal `[1]` into one `TupleCases`    | Literal `[1;2]` into two                      |
| `ConsVar`, then one `TupleCases`       | `ConsVar`, then two                           |
| A local bound to `0`, then a zero test | The head of literal `[0]`, then the same test |
| `Lit (Num 1)`                          | `Then (Lit (Tup [1])) Each`                   |
| `All Input`, then one `TupleCases`     | Then two                                      |
| Predecessor, then `Or atZero5 atSucc5` | `Or` of the predecessor followed by each      |

This is `nested_gap` of REVIEW-16 seen from the programmer's side: it
works for 1 and fails for 2. The rule is short, and a programmer can be
told it. It is still the rejection most likely to surprise.

It is also new in one sense. The earlier discipline could not tell the two
sides of the first row apart in any context, because it rejected both. The
new one accepts one of them (`old_invariance_lost`). `retains_typings`
does not prevent this, and no result could: any gain in precision that
stops at a fixed depth creates a boundary where there was none.

### 3. Fixed depth is the right call, for the reason the response gives

The response keeps the depth fixed because a depth read off the syntax
might let a dead branch elsewhere change a verdict. The last row of the
table shows the fear is justified. `seqSplit` has no nested case in its
text and needs depth two. If the depth were the deepest nest in the
program, adding an unreachable doubly nested test somewhere else would
flip its verdict. The fear goes away only if the definition says "there
is a depth at which this is typed", with the syntax merely bounding the
search. That needs monotonicity in the depth and a bound on where it
stabilises. Neither is proved, and this paragraph is an argument on paper.

### 4. The public type still does not determine the verdict

REVIEW-15 finding 1 persists (`public_still_not_compositional`).
`mixedViaFirst` and `mixedAnswers` have the same runs, the same table
under `emit` at every assignment, and the same public typings. After
`FilterNum` one is typed at one number and the other is not.

The interface of an expression is `infer q e G` as a map from consumer
tables to tables. `tables_context` proves that equal maps are
interchangeable everywhere. It quantifies over every consumer table, and
an effect carries an unbounded interval, so there is no finite description
of the map and no procedure that decides `sameTables`.

A second, smaller form of the same thing: claims speak three shapes and
tables speak four classes. An intermediate contract cannot say "zero", so
`checkThen` rejects a split that the whole check accepts
(`claims_coarser_than_tables`).

### 5. What did not carry over from the earlier theory

| Earlier result                                                    | Now                                                                      |
| ----------------------------------------------------------------- | ------------------------------------------------------------------------ |
| `narrow_input`, `checkThen`, `then_cut`, `let_cut`, `postcompose` | proved again                                                             |
| `discard_effect`, `typed_recursion`, `substitution`, `weakening`  | proved again                                                             |
| `stream_context`                                                  | replaced by `tables_context`                                             |
| `right_zero_iff`                                                  | about runs, unchanged                                                    |
| The examples of DisciplineChecks, `no_positive_split`             | not restated, still hold (`old_examples_carry`, `no_positive_split_new`) |
| `unfolding_preserves`                                             | no counterpart, tested on the 868 pairs (`unfolding_tested_new`)         |
| `frozen_includes`                                                 | false, as the response says (`frozen_includes_fails`)                    |
| `monotonicity_needed`, `inferred_monotone`                        | obsolete                                                                 |

The one worth proving again is `unfolding_preserves`.

### 6. One position on code that is never run

The zero rule is uniform over what the classes can see. Seventeen spellings
of "no answers" all exempt the continuation: `Fail`, `FilterNum` at a
tuple, `Each` at the empty tuple, `Self` under a contract of no answers,
and composites of them (`zero_uniform`). `Or` keeps a cutoff apart from
exhaustion, and `AssertOne` of no answer is rejected, as the run faults
(`zero_or`). The only spelling found that does not exempt is emptiness
two cases deep, which is finding 2 again (`zero_by_depth`).

The position can now be stated, which REVIEW-15 could not do:

- a continuation is consulted only at the classes its producer can give;
- `Or` always checks both arms;
- `One`, `All` and `AssertOne` check their whole argument.

The remaining row of REVIEW-15, `One (Or Input fault)`, is rejected by the
third line. That is order, and DISCIPLINE.md says so.

### 7. Cost is 4ⁿ in nested bindings

The decision procedure enumerates the classes of each local. A chain of n
nested `LetIn` over calls takes 0.01 s at six, 0.14 s at eight and 1.8 s
at ten, where the earlier check is instant. DISCIPLINE.md says the cost
can be exponential in the number of locals. The figure is not in the
appendix.

### 8. The two tests of the word prototype

Both reproduce. Neither is in the appendix, because they need the
prototype.

- **The numeric letter against zero and positive.** A defect of comparing
  word sets literally, not of the idea. Inclusion that lets a joined
  letter stand for its classes identifies the two types in both
  directions.
- **Regrouping `Then` at the edge of the fragment.** It depends on the
  prototype answering "unsupported" for the whole table. With a supported
  producer of the same run the two groupings agree on that instance.
  Associativity for fully represented types stays open, as the response
  says.

`different_calls` and `bind_many` say what the response says. The first
refutes sharing replies by the class of the argument. REVIEW-16 proposed
the syntactic argument as the key, so it does not bear on that proposal.
The second shows that naming a tested answer once is the same program only
under a contract of at most one answer, which is how finding 7 of
REVIEW-16 was stated.

## The limits, in one list

1. **Depth.** Zero from positive, empty from non-empty, and nothing about
   a predecessor, a tail or an element.
2. **Order.** Swapping the operands of `Or` changes no table
   (`order_erased`), so the first answer of a choice is not known.
3. **Agreement between calls.** Two calls with the same argument are not
   known to agree.
4. **Tuple length.** At least one element, never a count.
5. **Interface.** The public type does not determine the verdict, and the
   real interface has no finite form.

Limits 1, 3 and 4 are places where precision stops and the rule is easy to
state. Limits 2 and 5 are about what a type is, and they are the two a
richer type would have to answer together.

## For the owner

1. Confirm or reverse the five choices of finding 1, and have the
   documents record which.
2. Decide what comes next. The model for this core is sound, decided
   exactly, and its limits are listed. Whether to extend the language now
   or to work further on limits 2 and 5 first is the owner's choice. If
   the discipline is worked on first, a finite normal form for the map of
   finding 4 would make the interface data and `sameTables` decidable, and
   it is the natural place to bring order in.

## Not checked

- The README, beyond its build list.
- A pairwise search over the two-operator family. It ran out of stack
  after about half an hour and gave no result.
- Finding 3 is an argument on paper.
- Whether a finite set of consumers decides `sameTables`.
- `one_operator_search` compares runs by a fingerprint and is a test, as
  is `unfolding_tested_new`.
- The appendices of the earlier reviews were not rebuilt. No module they
  import changed.

## Appendix: checks

```coq
(* Appendix of REVIEW-17. Compile after the model modules of c7e06bc.
   Unqualified Typed, Derive, checkClaim, infer and summaryOf are the
   four-class judgment; the earlier one is Discipline.Typed and so on.
   About four minutes, nearly all of it in the module Search, which is a
   test and not a proof. *)
Require Import Safety StreamBounds ContractCheck ContractLaws DisciplineChecks
  Review8Checks Review9Checks Review12Checks Review13Checks Review14Checks
  Review15Checks Review15Further CheckedCore Review16Checks.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Ltac byCheck := rewrite <- ?decide_typing, <- ?Principal.decide_typing; vm_compute;
  repeat split; try discriminate; try reflexivity.

(* ================= 1-2a. The inclusion theorem ================= *)

(* The validity premise of retains_typings is necessary. *)
Definition cutOnly := (Number, B 1 (Some 0)).
Theorem valid_needed :
  valid cutOnly = false /\
  Discipline.Typed cutOnly [] Number Self cutOnly /\ ~ Typed cutOnly [] Number Self cutOnly /\
  Discipline.Typed cutOnly [] Number Self (Number, B 1 None) /\ ~ Typed cutOnly [] Number Self (Number, B 1 None).
Proof. split; [reflexivity|]. byCheck. Qed.
(* The lost typing was true: every legal call under that contract cuts off. *)
Lemma cut_only_legal call : legalFor cutOnly call -> forall n, call (Num n) = Cut.
Proof.
  intros L n. pose proof (L (Num n) I) as M. unfold meets, good, counted in M.
  destruct (call (Num n)); auto; simpl in M; [lia|tauto|lia].
Qed.

(* Old examples restated for the new judgment (DisciplineChecks). *)
Theorem no_positive_split_new q u d t c :
  Typed q [] Number mixedAnswers (u,d) -> Typed q [] u FilterNum (t,c) ->
  lo (times d c) = 0.
Proof.
  intros A B. apply decide_typing in A,B.
  destruct u; try discriminate A.
  unfold checkClaim, certifies, summaryOf in B. cbn in B. unfold fits in B. cbn in B.
  apply andb_true_iff in B as [_ B]. unfold subcount in B. apply andb_true_iff in B as [B _].
  apply Nat.leb_le in B. simpl in *. assert (lo c = 0) by lia. unfold times. simpl. rewrite H. lia.
Qed.
Example old_examples_carry :
  Typed oneNum [] Number (Then mixedAnswers FilterNum) oneNum /\
  Typed oneNum [] Number (LetIn pairOfAnswers (Then (Var 0) (AddVar 0))) twoNums /\
  Typed oneNum [Any] Number (Then (Var 0) FilterNum) (Number,optional) /\
  ~ Typed oneNum [Any] Number (Then (Var 0) FilterNum) oneNum /\
  Typed oneNum [] Number Examples.countUp oneNum /\
  Typed oneNum [] Number Self oneNum /\
  Typed oneNum [] Number Input oneNum /\ ~ Typed oneNum [] Number hiddenFault oneNum /\
  ~ Typed oneNum [] Number (discardAfter hiddenFault) (Number,zero) /\
  Typed oneNum [] Number (discardAfter Self) (Number,zero) /\
  ~ Typed oneNum [] Number (discardAfter DisciplineChecks.fault) (Number,zero) /\
  Typed oneNum [] Tuple (All (Then Each Inc)) (Tuple,single).
Proof. byCheck. Qed.
(* frozen_includes (old Typed implies a frozen proof) is now false. *)
Example frozen_includes_fails :
  Typed q1 [] Number (Then incDec Self) q1 /\ checkContract q1 (Then incDec Self) = None.
Proof. byCheck. Qed.

(* unfolding_preserves has no proved counterpart for the new judgment.
   Tested: on the 868 pairs, unfolding Self once keeps every approval. *)
Example unfolding_tested_new :
  forallb (fun p => implb (approved (snd p) (fst p))
                          (approved (snd p) (unfoldSelf (fst p) (fst p)))) pairs = true.
Proof. vm_compute. reflexivity. Qed.

(* ================= 2b. Tables and public claims ================= *)

(* REVIEW-15 finding 1 persists. Same runs, the same table under emit at
   every assignment and input, the same public typings, and a different
   verdict after the same consumer. The interface is the map from
   consumer tables to tables, not the public type. *)
Theorem public_still_not_compositional :
  runsSame mixedViaFirst mixedAnswers /\
  (forall q G, infer q mixedViaFirst G emit = infer q mixedAnswers G emit) /\
  (forall q G x claim, Typed q G x mixedViaFirst claim <-> Typed q G x mixedAnswers claim) /\
  Typed oneNum [] Number (Then mixedAnswers FilterNum) oneNum /\
  ~ Typed oneNum [] Number (Then mixedViaFirst FilterNum) oneNum.
Proof.
  assert (E : forall q G, infer q mixedViaFirst G emit = infer q mixedAnswers G emit) by reflexivity.
  split; [intros call env x; reflexivity|]. split; [exact E|].
  split; [|byCheck].
  intros q G x claim. rewrite !public_principal. unfold summaryOf.
  rewrite (overLocals_ext G _ (fun D => over (Group x) (infer q mixedAnswers D emit)));
    [reflexivity|intro D; now rewrite E].
Qed.

(* Claims speak three shapes, tables four atoms: an intermediate contract
   cannot say "zero", so the cut rule rejects what the whole check accepts. *)
Example claims_coarser_than_tables :
  checkAnnotation oneNum [] Number (Then (Lit (Num 0)) (Cases s five N)) oneNum = true /\
  checkThen oneNum [] Number (Lit (Num 0)) (Cases s five N) oneNum oneNum = false /\
  checkThen oneNum [] Number (Lit (Num 0)) (Cases s five N) oneNum capOne = true.
Proof. vm_compute. repeat split. Qed.

(* ================= 3. The statement of Typed ================= *)

(* A contract covers numeric arguments only: Self is untyped at Any. *)
Theorem self_needs_number q claim : ~ Typed q [] Any Self claim.
Proof.
  intro T. specialize (T [] Empty (Forall2_nil _) eq_refl). apply principal in T. exact T.
Qed.
(* An inconsistent contract types Self at itself in the raw judgment. This
   is sound (only cutoffs are legal) and checkAnnotation rejects it. *)
Definition noRun := (Number, B 3 (Some 2)).
Example raw_invalid :
  Typed noRun [] Number Self noRun /\ checkAnnotation noRun [] Number Self noRun = false.
Proof. byCheck. Qed.

(* ================= 4. Same runs, different verdicts ================= *)

Definition ok e := checkClaim oneNum [] Number e oneNum.

(* (a) First answer of a choice: still open (order). *)
Example first_literal_still :
  runsSame (One (Or (Lit (Num 3)) t0)) (Lit (Num 3)) /\
  ok (One (Or (Lit (Num 3)) t0)) = false /\ ok (Lit (Num 3)) = true.
Proof. split; [apply first_literal_runs|split; reflexivity]. Qed.

(* (b) One level works, two do not. Numbers. *)
Definition one5 := Then (Lit (Num 1)) (Cases s N five).
Definition two5 := Then (Lit (Num 2)) (Cases s N (Cases s N five)).
Definition incTwice := Then Inc (Then Inc (Cases s N (Cases s N Input))).
Definition sum2 := LetIn (Lit (Num 1)) (Then (Lit (Num 1)) (Then (AddVar 0) (Cases s N (Cases s N five)))).
Theorem depth_numbers :
  runsSame one5 five /\ runsSame two5 five /\ runsSame sum2 five /\ runsSame incTwice incDec /\
  ok five = true /\ ok one5 = true /\ ok two5 = false /\ ok sum2 = false /\
  ok incDec = true /\ ok incTwice = false /\
  summaryOf oneNum [] Number two5 = Stream (Exact Pos) optional.
Proof.
  split; [intros call env x; reflexivity|]. split; [intros call env x; reflexivity|].
  split; [intros call env x; reflexivity|].
  split; [intros call env [n|xs]; reflexivity|]. vm_compute. repeat split.
Qed.

(* New with the atom split: the OLD discipline could not tell one5 from
   two5 in any context (it rejected both alike). The new one separates
   them. An old typing invariance that the new judgment does not have. *)
Lemma old_cannot_tell q : StreamBounds.sameStream q one5 two5.
Proof.
  intros G x k. cbn [one5 two5 five N transfer].
  destruct (k Number) as [| |t [l [h|]]]; reflexivity.
Qed.
Theorem old_invariance_lost :
  (forall q C G x claim, PathLaws.context C ->
     Discipline.Typed q G x (C one5) claim <-> Discipline.Typed q G x (C two5) claim) /\
  Typed oneNum [] Number one5 oneNum /\ ~ Typed oneNum [] Number two5 oneNum.
Proof.
  split; [|byCheck].
  intros q C G x claim H. exact (stream_invariance q _ _ C (old_cannot_tell q) H G x claim).
Qed.

(* The same gap with no syntactically nested case: two cases in sequence.
   A depth read off the nesting of Cases would be one here. *)
Definition pred := Cases s N Input.
Definition seqSplit := Or (Then pred atZero5) (Then pred atSucc5).
Definition seqPlain := Then pred (Or atZero5 atSucc5).
Theorem sequenced_gap :
  runsSame seqSplit seqPlain /\
  checkClaim capOne [] Number seqPlain capOne = true /\
  checkClaim capOne [] Number seqSplit capOne = false.
Proof. split; [intros call env [[|[|n]]|xs]; reflexivity|split; reflexivity]. Qed.

(* (c) Tuples: length two, the head of a literal, an element of a literal. *)
Definition tail1 := Then (Lit (Tup [1])) (TupleCases s N five).
Definition tail2 := Then (Lit (Tup [1;2])) (TupleCases s N (TupleCases s N five)).
Definition cons1 := LetIn (Lit (Num 1)) (Then (Lit (Tup [3])) (Then (ConsVar 0) (TupleCases s N five))).
Definition cons2 := LetIn (Lit (Num 1)) (Then (Lit (Tup [3])) (Then (ConsVar 0) (TupleCases s N (TupleCases s N five)))).
Definition headZero := Then (Lit (Tup [0])) (TupleCases s N (Then (Var 0) (Cases s five N))).
Definition localZero := LetIn (Lit (Num 0)) (Then (Var 0) (Cases s five N)).
Definition eachOne := Then (Lit (Tup [1])) Each.
Theorem depth_tuples :
  runsSame tail1 five /\ runsSame tail2 five /\ runsSame cons1 five /\ runsSame cons2 five /\
  runsSame headZero five /\ runsSame localZero five /\ runsSame eachOne (Lit (Num 1)) /\
  ok tail1 = true /\ ok tail2 = false /\ ok cons1 = true /\ ok cons2 = false /\
  ok localZero = true /\ ok headZero = false /\
  ok (Lit (Num 1)) = true /\ ok eachOne = false /\
  summaryOf oneNum [] Number eachOne = Stream (Group Number) nonempty.
Proof.
  repeat match goal with |- runsSame _ _ /\ _ => split; [intros call env x; reflexivity|] end.
  vm_compute. repeat split.
Qed.

(* (d) All knows empty from nonempty and nothing more. *)
Definition allTail := Then (All Input) (TupleCases s N (TupleCases s five N)).
Theorem all_length call env n :
  evalIn call env allTail (Num n) = ret (Num 5) /\
  ok (Then (All Input) (TupleCases s N five)) = true /\ ok allTail = false.
Proof. repeat split. Qed.

(* ================= 5. The zero rule ================= *)

Definition silentAt q e := checkClaim q [] Number e (Number,zero).
(* Every spelling of "no answers" that the four classes can see exempts
   its continuation. *)
Example zero_uniform :
  forallb (fun e => silentAt qz (Then e fault))
    [Self; One Self; Or Self Self; Then Self Input; Then (All Self) Each; Or Self (Then Self N)] = true /\
  forallb (fun e => silentAt oneNum (Then e fault))
    [N; Then Self N; Cases s N N; Then Inc (Cases s five N); One N; Then (All N) Each;
     Then t0 Each; Then t0 FilterNum; Then (Then Self Inc) (Cases s five N);
     Then (All Self) (TupleCases s five N)] = true /\
  silentAt qz (LetIn Self fault) = true.
Proof. vm_compute. repeat split. Qed.
(* Two spellings of no answers, one exempt and one not: the difference is
   the depth of the classes again, not the zero rule. *)
Definition emptyOne := Then Inc (Cases s five N).
Definition emptyTwo := Then (Lit (Num 2)) (Cases s N (Cases s five N)).
Theorem zero_by_depth :
  runsSame (Then emptyTwo fault) N /\ (forall call env n, evalIn call env (Then emptyOne fault) (Num n) = Done) /\
  silentAt oneNum (Then emptyOne fault) = true /\ silentAt oneNum (Then emptyTwo fault) = false.
Proof.
  split; [intros call env x; reflexivity|]. split; [intros; reflexivity|]. split; reflexivity.
Qed.
(* Or keeps Cut apart from Done; AssertOne of no answer is a fault. *)
Example zero_or :
  silentAt qz (Or Self fault) = false /\ silentAt qz (Or (Then Self N) fault) = false /\
  silentAt qz (One (Or Self fault)) = false /\
  checkClaim qz [] Number (Or Self n1) oneNum = true /\
  silentAt qz (Then (AssertOne Self) fault) = false /\
  evalIn (fun _ => Done) [] (AssertOne Self) (Num 0) = Wrong /\
  (* the raw judgment normalizes an inconsistent zero-maximum contract too *)
  checkClaim cutOnly [] Number (Then Self fault) (Number,zero) = true /\
  checkAnnotation cutOnly [] Number (Then Self fault) (Number,zero) = false.
Proof. vm_compute. repeat split. Qed.
(* The REVIEW-15 rows. One position: a continuation is consulted only at
   the atoms its producer's effect uses. The one row left is order. *)
Example dead_code_now :
  forallb (fun e => checkClaim oneNum [] Number e (Number,zero))
    [Then N fault; LetIn N fault; Then (One N) fault; Then t0 (Then FilterNum fault)] = true /\
  ok (Or n1 (Then N fault)) = true /\ ok (Then n1 (Or Inc (Then N (TupleCases s Each Each)))) = true /\
  map (fun e => checkClaim oneNum [] Number e (Any,many))
    [One (Or Input fault); Then (Lit (Num 0)) (Cases s Input fault); Then t0 (TupleCases s Input fault);
     Then (Then t0 Each) fault; Then (Then n1 (Cases s n1 N)) fault] = [false;true;true;true;true].
Proof. vm_compute. repeat split. Qed.

(* A pairwise search over the 897 expressions with at most one operator
   and one local. Runs are compared by a fingerprint: 6 call
   implementations, 8 locals, 8 inputs. A test, not a proof. *)
Module Search.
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
(* (expressions, pairs with equal runs, of those: separated by the earlier
   transformer, separated by the new tables with the pairs listed,
   separated by the public summaries, equal for the earlier transformer
   and separated by the new tables) *)
Example one_operator_search :
  (let ps := prints in
   (List.length family,
    fst (search sameRuns ps),
    fst (search (fun a b => sameRuns a b && negb (sameOld a b)) ps),
    search (fun a b => sameRuns a b && negb (sameNew a b)) ps,
    fst (search (fun a b => sameRuns a b && negb (samePub a b)) ps),
    fst (search (fun a b => sameRuns a b && sameOld a b && negb (sameNew a b)) ps)))
  = (897, 3538, 100, (1, [(241, 281)]), 1, 0) /\
  nth 241 family Input = Then (Lit (Num 0)) Inc /\ nth 281 family Input = Then (Lit (Tup [1])) Each.
Proof. vm_compute. repeat split. Qed.
End Search.

Module Further.
Import Core Safety StreamBounds PathLaws Review12Checks DisciplineChecks CheckedCore.
Import List Arith Bool.
Import ListNotations.
(* The seven laws REVIEW-15 found outside the sixteen are table equalities
   in the new discipline too, so they hold in every context. *)
Lemma scale_one p : scale single p = p.
Proof. destruct p as [| |c [l [h|]]]; unfold scale, times, single; simpl; rewrite ?Nat.add_0_r; reflexivity. Qed.
Lemma feed_exact a (k : table) : feed (Stream (Exact a) single) k = k a.
Proof. unfold feed. cbn [over]. apply scale_one. Qed.
Theorem unlisted_tables q t a b c v :
  sameTables q (One Input) Input /\
  sameTables q (One (Lit v)) (Lit v) /\
  sameTables q (AssertOne (Lit v)) (Lit v) /\
  sameTables q (Then (Cases t a b) c) (Cases t (Then a c) (Then b c)) /\
  sameTables q (Then Inc FilterNum) Inc /\
  sameTables q (Then FilterNum FilterNum) FilterNum /\
  sameTables q (One N) N.
Proof.
  repeat match goal with |- _ /\ _ => split end; intros G k; try reflexivity.
  all: apply table_ext; intro x; cbn [infer]; rewrite ?entry, ?all_entry.
  all: unfold emit; rewrite ?entry; cbn [once take1 ensure]; try apply feed_exact.
Qed.
Corollary unlisted_everywhere q t a b c C G x claim : context C ->
  (Typed q G x (C (Then (Cases t a b) c)) claim <-> Typed q G x (C (Cases t (Then a c) (Then b c))) claim).
Proof.
  intro X. rewrite !public_principal.
  now rewrite (summary_equal q _ _ (tables_context q _ _ C X (proj1 (proj2 (proj2 (proj2 (unlisted_tables q t a b c (Num 0)))))))).
Qed.
End Further.

Import Search Further.
Print Assumptions valid_needed.
Print Assumptions cut_only_legal.
Print Assumptions no_positive_split_new.
Print Assumptions old_examples_carry.
Print Assumptions frozen_includes_fails.
Print Assumptions unfolding_tested_new.
Print Assumptions public_still_not_compositional.
Print Assumptions claims_coarser_than_tables.
Print Assumptions self_needs_number.
Print Assumptions raw_invalid.
Print Assumptions first_literal_still.
Print Assumptions depth_numbers.
Print Assumptions depth_tuples.
Print Assumptions sequenced_gap.
Print Assumptions old_invariance_lost.
Print Assumptions all_length.
Print Assumptions zero_uniform.
Print Assumptions zero_by_depth.
Print Assumptions zero_or.
Print Assumptions dead_code_now.
Print Assumptions one_operator_search.
Print Assumptions unlisted_tables.
Print Assumptions unlisted_everywhere.
```
