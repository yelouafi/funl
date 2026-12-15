(* REVIEW-18 proofs and executable counterexamples. The bounded fingerprint search stays in the review. *)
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
