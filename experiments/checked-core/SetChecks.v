(* Positive and negative tests at the same boundaries as REVIEW-18. *)
Require Import DisciplineChecks Review12Checks Review13Checks Review15Checks
  Review16Checks Review18Checks SetCore.
From Coq Require Import List Bool.
Import ListNotations Repros.

Local Definition checked e := checkSets oneNum [] Number e oneNum.
Local Definition accepts e := checkSets oneNum [] Number (Then e client) optNum.

(* By the rules alone. The positive predecessor can be zero or
   positive. Both the full result and the first have exactly two classes. *)
Local Definition mixedRow : views :=
  (Out (Mixed Low Low) single,Found (Mixed Low Low) true).
Example derive_d : Judge setReading oneNum [] Pos d (pack identityView) mixedRow.
Proof.
  change (Judge setReading oneNum [] Pos d (pack identityView)
    (joinViews (identityView Zero) (joinViews (identityView Empty) (identityView Empty)))).
  apply JPos; [apply JZero,JInput|apply JPos; apply JLit].
Qed.
Example derive_hidden :
    Judge setReading oneNum [] Empty (One (Or z0 Inc)) (pack identityView) (identityView Zero).
Proof.
  change (Judge setReading oneNum [] Empty (One (Or z0 Inc)) (pack identityView)
    (takeRow setReading (addViews (identityView Zero) (Unknown,Risk)) (pack identityView))).
  apply JOne,JOr; [apply JLit|apply JInc].
Qed.

Example exact_at_collector :
  atRow (analyzeSets oneNum (One d) [] (pack identityView)) Pos = mixedRow /\
  atRow (analyzeSets oneNum (AssertOne d) [] (pack identityView)) Pos = mixedRow /\
  setSummary oneNum [] Number (One d) = Stream (Group Any) single /\
  checkOrdered oneNum [] Number (Then (One d) client) optNum = false /\
  accepts d = true /\ accepts (One d) = true /\ accepts (AssertOne d) = true /\
  accepts (One (Or n1 d)) = false /\
  run 1 (Then (One (Or n1 d)) client) (Num 0) = Wrong.
Proof. vm_compute. repeat split. Qed.

Example through_calls_and_locals :
  accepts (Then (One Self) (One pick)) = true /\
  accepts (One (Then (One Self) pick)) = true /\
  accepts (LetIn (One Self) (One (Then (Var 0) pick))) = true /\
  accepts (One (LetIn (One Self) (Then (Var 0) pick))) = true /\
  checked (One (Or (Then (One d) keepZeroOrEmpty) bad)) = true /\
  checked (chainCalls 200) = true.
Proof. vm_compute. repeat split. Qed.

(* Safety follows demand through the consumer. Moving the discard
   before the collector can expose the fault. *)
Example exact_demand :
  checked (One (Or Self bad)) = true /\
  checkSets optNum [] Number (One (Or Self bad)) oneNum = false /\
  checkSets oneNum [] Number (Then (One (Or Input bad)) N) zeroNum = true /\
  checkSets oneNum [] Number (One (Then (Or Input bad) N)) zeroNum = false /\
  checked (AssertOne (Or Input bad)) = false /\
  checkSets oneNum [] Number (All (Or Input bad)) (Tuple,single) = false /\
  checked (Or Input bad) = false /\
  checked (One (Or bad Input)) = false.
Proof. vm_compute. repeat split. Qed.

Example remaining_limits :
  checked (One (Or deep bad)) = false /\
  checked (Then (One (Or n1 t0)) posOnly) = true /\
  checked (Then (One (Or viaEach t0)) posOnly) = false /\
  checked Further.viaOne = true /\ checked Further.viaAll = false /\
  checked (Then (All (One (Or n1 z0))) headPos) = false.
Proof. vm_compute. repeat split. Qed.
Local Definition approved q e := checkSets q [] Number e q.
Example set_counts :
  tally (fun e q => approved q e) = 444 /\ countBattery approved = 870.
Proof. vm_compute. repeat split. Qed.
Print Assumptions derive_d.
Print Assumptions derive_hidden.
Print Assumptions exact_at_collector.
Print Assumptions through_calls_and_locals.
Print Assumptions exact_demand.
Print Assumptions remaining_limits.
Print Assumptions set_counts.
