(* Cases from reviews 15 to 17, including the boundary examples in the
   response to review 16. No supported-fragment precondition. *)
Require Import DisciplineChecks Review13Checks Review15Checks Review16Checks OrderedCheck
  OrderedInterface OrderedInclusion OrderedSound.
From Coq Require Import List Bool.
Import ListNotations.

Local Definition n := Lit (Num 1).
Local Definition t := Lit (Tup []).
Local Definition bad := DisciplineChecks.fault.
Local Definition ok q e := checkOrdered q [] Number e q.

Example reverse_order :
  sharedSummary oneNum [] Number (One (Or n t)) = Stream (Exact Pos) single /\
  sharedSummary oneNum [] Number (One (Or t n)) = Stream (Exact Empty) single /\
  ok oneNum (Then (One (Or n t)) Inc) = true /\
  ok oneNum (Then (One (Or t n)) Inc) = false /\
  run 1 (Then (One (Or t n)) Inc) (Num 2) = Wrong /\
  orderedEqual oneNum (Or n t) (Or t n) = false.
Proof. vm_compute. repeat split. Qed.

(* The former public collision. Both now send one number to the filter.
   The compiled data alone suffices, including for One. *)
Example mixed_filter :
  checkAnnotation oneNum [] Number (Then mixedViaFirst FilterNum) oneNum = false /\
  ok oneNum (Then mixedViaFirst FilterNum) = true /\
  orderedEqual oneNum mixedViaFirst mixedAnswers = true /\
  certifies (report (sequence (orderedInterface oneNum mixedViaFirst)
    (orderedInterface oneNum FilterNum)) [] Number) oneNum = true /\
  certifies (report (takeFirst (orderedInterface oneNum (Or n t))) [] Number) oneNum = true.
Proof. vm_compute. repeat split. Qed.

Example late_fault :
  checkAnnotation oneNum [] Number hiddenFault oneNum = false /\
  ok oneNum hiddenFault = true /\ ok oneNum (One (Or bad Input)) = false /\
  ok oneNum (One (Or (Fail Number) bad)) = false /\
  sharedSummary oneNum [] Number (Or Input bad) = Unproved /\
  sharedSummary oneNum [] Number (All (Or Input bad)) = Unproved /\
  sharedSummary oneNum [] Number (AssertOne (Or Input bad)) = Unproved /\
  orderedEqual oneNum hiddenFault Input = true.
Proof. vm_compute. repeat split. Qed.

(* A single extra field for the first answer under emit would miss this.
   Both producers start with a tuple. Filtering the tuple exposes the
   relative order of the next answer and the fault. *)
Local Definition early := Or t (Or n bad).
Local Definition late := Or t (Or bad n).
Local Definition demandNumber a := One (Then a FilterNum).
Example beyond_first :
  sharedSummary oneNum [] Number early = sharedSummary oneNum [] Number late /\
  sharedSummary oneNum [] Number (One early) = sharedSummary oneNum [] Number (One late) /\
  orderedEqual oneNum early late = false /\
  ok oneNum (demandNumber early) = true /\ ok oneNum (demandNumber late) = false /\
  run 1 (demandNumber early) (Num 0) = ret (Num 1) /\
  run 1 (demandNumber late) (Num 0) = Wrong.
Proof. vm_compute. repeat split. Qed.

(* Discarding the first answer inside One forces the search to go on.
   Discarding it outside One does not. An assertion also demands more
   evidence than a positive lower bound. *)
Example demand_boundaries :
  checkOrdered oneNum [] Number (One (Then (Or Input bad) (Fail Number))) (Number,zero) = false /\
  checkOrdered oneNum [] Number (Then hiddenFault (Fail Number)) (Number,zero) = true /\
  checkOrdered (Number,nonempty) [] Number (One (AssertOne Self)) oneNum = false /\
  checkOrdered (Number,nonempty) [] Number (One (Or Self bad)) oneNum = true /\
  checkOrdered oneNum [Any] Any (One (Or (Then (Var 0) FilterNum) bad)) oneNum = false /\
  checkOrdered oneNum [Number] Any (One (Or (Then (Var 0) FilterNum) bad)) oneNum = true.
Proof. vm_compute. repeat split. Qed.

Example calls_and_cutoffs :
  ok oneNum (One (Or Self bad)) = true /\
  checkOrdered capOne [] Number (One (Or Self bad)) oneNum = false /\
  checkOrdered capOne [] Number (One (Or Self n)) oneNum = true /\
  evalIn (fun _ => Cut) [] (One (Or Self bad)) (Num 0) = Cut /\
  evalIn (fun _ => Done) [] (One (Or Self bad)) (Num 0) = Wrong /\
  evalIn (fun _ => Done) [] (One (Or Self n)) (Num 0) = ret (Num 1) /\
  orderedEqual oneNum Self (Then Self Input) = true /\
  ok oneNum (chainCalls 200) = true /\ ok oneNum (One (Or (chainCalls 200) bad)) = true.
Proof. vm_compute. repeat split. Qed.

Local Definition two := Or (Lit (Num 0)) n.
Local Definition casesEach := Cases oneNum Input (Then (Lit (Tup [1])) Each).
Local Definition leftGroup := Then (Then two casesEach) bad.
Local Definition rightGroup := Then two (Then casesEach bad).
Local Definition hidden e := One (Or Input e).
Example regroup_unknown_length :
  run 1 leftGroup (Num 5) = Wrong /\ run 1 rightGroup (Num 5) = Wrong /\
  ok oneNum (hidden leftGroup) = true /\ ok oneNum (hidden rightGroup) = true /\
  orderedEqual oneNum leftGroup rightGroup = true /\
  checkOrdered oneNum [] Tuple (One (Or Each n)) oneNum = true /\
  checkOrdered oneNum [] Tuple (One (Or Each bad)) oneNum = false /\
  checkOrdered oneNum [] Tuple (One (LetIn Each (Or (Var 0) bad))) capOne = true.
Proof. vm_compute. repeat split. Qed.

(* The abstraction still cannot separate two positive numbers or
   recover the head of a known nonempty tuple after Each. *)
Example limits :
  orderedEqual oneNum (Lit (Num 1)) (Lit (Num 2)) = true /\
  sharedSummary oneNum [] Number (One (Then (Lit (Tup [1])) Each)) =
    Stream (Group Number) single /\
  ok capOne nestedSplit = false /\ ok capOne nestedPlain = true.
Proof. vm_compute. repeat split. Qed.

Example approval_counts :
  tally (fun e q => ok q e) = 444 /\ countBattery ok = 870.
Proof. vm_compute. repeat split. Qed.
Print Assumptions reverse_order.
Print Assumptions mixed_filter.
Print Assumptions late_fault.
Print Assumptions beyond_first.
Print Assumptions demand_boundaries.
Print Assumptions calls_and_cutoffs.
Print Assumptions regroup_unknown_length.
Print Assumptions limits.
Print Assumptions approval_counts.
