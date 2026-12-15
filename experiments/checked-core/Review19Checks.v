(* Examples and limits from Review 19. The collector theorem is in
   SingleAnswer. The reading laws exclude the constant interpretation. *)
Require Core Sizes Safety StreamBounds Discipline Principal DisciplineChecks Review12Checks
  Review18Checks CheckedCore ContractLaws PathLaws ContractPaths.
Require OrderedInclusion SetCore SetCollectors SetRefinement SetLaws.
From Coq Require List Bool Arith NArith Lia.
Module Findings.
Import Core Safety Sizes DisciplineChecks Review12Checks CheckedCore ContractLaws PathLaws.
Import OrderedInclusion SetCore SetCollectors SetRefinement SetLaws.
Import List Bool Arith Lia. Import ListNotations.
(* Judge is parametric in an unconstrained record. judge_exact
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
(* No interpretation of the single row makes this a sound reading.
   The row must cover Wrong yet promises a number to its caller. *)
Theorem junk_fails_laws M : ~ SoundReading junk M.
Proof.
  intro L. pose proof (public_ok L tt Wrong (bad_ok L Wrong)) as H.
  exact (proj1 (proj1 H)).
Qed.
(* Internally every row of every expression has a derivation: a fault is
   a result, not a missing rule. Rejection exists only at the claim. *)
Lemma judge_total A (R : reading A) q G x e k : exists p, Judge R q G x e k p.
Proof. eexists. apply (proj2 (judge_exact R q G x e k _) eq_refl). Qed.

(* Instances of one_answer_collectors (tests). *)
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

(* Without a static count of one, One still changes verdicts,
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

(* Equal runs, equal ordered verdicts, different set verdicts.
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

(* Where rounding remains (tests).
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

(* Remaining limits on case depth, tuple elements and repeated calls. *)
Definition deep := Or (Cases s N (Cases s Input N)) (Cases s Input (Cases s N Input)).
Example limits_unchanged :
  okS oneNum (One (Or deep bad)) oneNum = false /\
  okS oneNum (Then (One (Or n1 t0)) (Cases s bad Input)) oneNum = true /\
  okS oneNum (Then (One (Or (Then (Lit (Tup [1])) Each) t0)) (Cases s bad Input)) oneNum = false /\
  okS (Any,single) (One (Or (Or (Then Self FilterNum) (Then Self (Then (All FilterNum) (TupleCases s t0 (Fail Tuple))))) bad)) (Any,single) = false.
Proof. vm_compute. repeat split. Qed.

(* Contracts with a zero maximum, raw and wide bounds.
   These are individual examples. *)
Example odd_contracts :
  okS (Number,zero) (One (Or Self bad)) oneNum = false /\
  okS (Number,zero) (Then Self bad) (Number,zero) = true /\
  okS (Number, B 2 (Some 3)) (Then Self (Or Input Input)) (Number, B 4 (Some 6)) = true /\
  okS (Number, B 2 (Some 3)) (Then Self (Or Input Input)) (Number, B 5 (Some 6)) = false /\
  okS (Number, B 2 (Some 3)) (One (Or Self bad)) oneNum = true /\
  okS (Number, B 3 (Some 2)) Self (Number, B 3 (Some 2)) = false /\
  okS (Any, B 2 (Some 3)) (AssertOne (Then Self FilterNum)) oneNum = false.
Proof. vm_compute. repeat split. Qed.

Print Assumptions any_reading_derives.
Print Assumptions junk_is_unsound.
Print Assumptions junk_fails_laws.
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
(* The converse of CollectorCut.same_typings_different_runs also
   fails. The client detects the lost element class through typing. *)
Theorem same_runs_different_typings :
  runsSame d dElement /\ ~ same_typings oneNum d dElement.
Proof.
  destruct sets_sharpen_one_side as [R [_ [_ [A [B _]]]]].
  split; [exact R|]. intro T.
  specialize (T (fun z => Then (One z) client)
    (underThen _ _ (underOne _ here) (fixed client)) optNum eq_refl).
  unfold okS in A,B. apply set_decision in A.
  assert (H : checkSets oneNum [] Number (Then (One dElement) client) optNum = true).
  { apply set_decision. split; [reflexivity|]. split; [reflexivity|].
    apply T. exact (proj2 (proj2 A)). }
  congruence.
Qed.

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
Print Assumptions same_runs_different_typings.
Print Assumptions contract_rounds.
End Further.
