(* REVIEW-17 regression checks. The large fingerprint search remains in the appendix. *)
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

(* Keep the original 868-pair test alongside the general theorem
   ClassUnfold.unfolding_preserves. *)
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
