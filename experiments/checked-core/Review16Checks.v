(* Review 16 regression suite. Same closed terms and contracts as the
   review, now run against the public decision procedure. *)
Require Import Safety StreamBounds ContractCheck ContractLaws DisciplineChecks
  Review8Checks Review9Checks Review12Checks Review13Checks Review14Checks
  Review15Checks Review15Further CheckedCore.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Definition QX : list spec := QS ++ [(Number,zero);(Any,single);(Tuple,many);(Number,B 2 (Some 3))].

(* Terms from REVIEW-15 finding 3, the note, and the dead-code rows. *)
Definition five := Lit (Num 5).
Definition n1 := Lit (Num 1).
Definition t0 := Lit (Tup []).
Definition fault := DisciplineChecks.fault.
Definition gate := LetIn FilterNum Inc.
Definition firstOf a b := One (Or a b).
Definition mixedViaFirst := Or (firstOf n1 t0) (firstOf t0 n1).
Definition atZero5 := Cases s five N.
Definition atSucc5 := Cases s N five.
Definition extras : list expr :=
  [ Or atZero5 atSucc5; Or atZero5 atZero5; Cases s (Or five N) (Or N five);
    Or (TupleCases s five N) (TupleCases s N five); TupleCases s (Or five N) (Or N five);
    One (Or (Lit (Num 0)) t0); Then (One (Or (Lit (Num 0)) t0)) Inc; One (Or Input (Lit (Num 0)));
    One (Or n1 t0); One (Or t0 n1); mixedViaFirst; Then mixedViaFirst FilterNum; Then mixedAnswers FilterNum;
    gate; Then FilterNum Inc; Then Self gate; Then Self (Then FilterNum Inc);
    Then (One (Cases s n1 t0)) gate; Then (Cases s (One n1) (One t0)) gate;
    Then (One (Cases s t0 Self)) FilterNum; Cases s (Then (One t0) FilterNum) (Then (One Self) FilterNum);
    Then Self fault; Then (Then Self N) fault; Then Self t0;
    Then (Lit (Num 0)) (Cases s n1 N); Then (Then t0 Each) fault; Then (All (Lit (Num 0))) Each;
    Then (All Input) Each; AssertOne FilterNum;
    Then N fault; LetIn N fault; Then (One N) fault; Then t0 (Then FilterNum fault);
    Or n1 (Then N fault); Then n1 (Or Inc (Then N (TupleCases s Each Each)));
    One (Or Input fault); Then (Lit (Num 0)) (Cases s Input fault); Then t0 (TupleCases s Input fault);
    Then (Then n1 (Cases s n1 N)) fault;
    guardedUse Self; guardedUse Review8Checks.atZero;
    Then Self (Or atZero5 atSucc5); Then (All Self) Each; Then (All (Or Input Self)) Each;
    LetIn Self (Then (Var 0) (Or atZero5 atSucc5)); TupleCases s N (Then (Var 0) (Or atZero5 atSucc5));
    Then (All N) (TupleCases s n1 fault); Then (All n1) (TupleCases s fault (Var 0));
    LetIn Inc (AddVar 0); Then (LetIn Inc (AddVar 0)) (Cases s fault Input);
    LetIn (Lit (Num 0)) (Then (AddVar 0) (Cases s n1 N)) ].
Definition battery := bodies ++ extras.
Definition approved q e := checkAnnotation q [] Number e q.
Definition tally (test : expr -> spec -> bool) :=
  length (filter (fun p => test (fst p) (snd p)) pairs).
Example recovered_counts :
  length pairs = 868 /\
  tally (fun e q => streamProof q e) = 361 /\
  tally (fun e q => isTrue (checkContract q e)) = 440 /\
  tally (fun e q => approved q e && isTrue (checkContract q e)) = 414 /\
  tally (fun e q => approved q e && negb (isTrue (checkContract q e))) = 24 /\
  tally (fun e q => approved q e) = 438.
Proof. vm_compute. repeat split. Qed.
Definition countBattery (test : spec -> expr -> bool) :=
  length (filter (fun p => test (snd p) (fst p))
    (flat_map (fun e => map (fun q => (e,q)) QX) battery)).
Example battery_counts :
  length battery = 175 /\ length QX = 11 /\ countBattery streamProof = 651 /\
  countBattery approved = 834.
Proof. vm_compute. repeat split. Qed.

Example finding3 :
  approved oneNum (Or atZero5 atSucc5) = true /\
  checkClaim oneNum [] Tuple (Or (TupleCases s five N) (TupleCases s N five)) oneNum = true /\
  checkClaim anyMany [] Number (Then Self gate) anyMany = true /\
  checkClaim anyMany [Any] Number (Then (Var 0) (LetIn FilterNum Input)) capOne = true /\
  checkClaim qz [] Number (Then (One (Cases s t0 Self)) FilterNum) qz = true /\
  checkClaim oneNum [] Number leftOne capOne = true /\
  checkClaim oneNum [] Number rightOne capOne = true /\
  approved oneNum (Then (Lit (Num 0)) (Cases s n1 N)) = true /\
  checkClaim oneNum [] Number (Then (Then t0 Each) fault) qz = true /\
  summaryOf oneNum [] Number (Then (All Input) Each) = Stream (Group Number) nonempty /\
  approved oneNum (Then (All Input) Each) = false.
Proof. vm_compute. repeat split. Qed.

Example three_tests :
  summaryOf oneNum [] Number (One (Or n1 t0)) = Stream (Group Any) single /\
  summaryOf oneNum [] Number (One (Or t0 n1)) = Stream (Group Any) single /\
  summaryOf oneNum [] Number (Or atZero5 atSucc5) = Stream (Exact Pos) single /\
  summaryOf oneNum [] Number (Or atZero5 atZero5) = Stream (Exact Pos) (B 0 (Some 2)) /\
  summaryOf s [] Number (guardedUse Self) = Unproved /\
  summaryOf s [] Number (guardedUse Review8Checks.atZero) = Unproved.
Proof. vm_compute. repeat split. Qed.

Definition nestedSplit := Or (Cases s N atZero5) (Cases s N atSucc5).
Definition nestedPlain := Cases s N (Or atZero5 atSucc5).
Example nested_gap :
  runsSame nestedSplit nestedPlain /\
  approved capOne nestedSplit = false /\ approved capOne nestedPlain = true /\
  summaryOf capOne [] Number nestedSplit = Stream (Exact Pos) (B 0 (Some 2)).
Proof. split; [intros call env [[|[|n]]|xs]; reflexivity|vm_compute; repeat split]. Qed.

Example dead_code :
  forallb (fun e => checkClaim oneNum [] Number e qz)
    [Then N fault; LetIn N fault; Then (One N) fault; Then t0 (Then FilterNum fault)] = true /\
  map (fun e => checkClaim oneNum [] Number e anyMany)
    [One (Or Input fault); Then (Lit (Num 0)) (Cases s Input fault); Then t0 (TupleCases s Input fault);
     Then (Then t0 Each) fault; Then (Then n1 (Cases s n1 N)) fault]
  = [false;true;true;true;true] /\
  forallb (approved qz) [Then Self fault; Then (Then Self N) fault; Self; Then Self t0; LetIn Self fault] = true /\
  approved qz (Or Self fault) = false /\
  evalIn (fun _ => Cut) [] (Or Self fault) (Num 0) = Cut /\
  evalIn (fun _ => Done) [] (Or Self fault) (Num 0) = Wrong.
Proof. vm_compute. repeat split. Qed.

Example beyond_frozen :
  checkContract qm (afterCall splitFive) = None /\ approved qm (afterCall splitFive) = true /\
  checkContract q1 (Then incDec Self) = None /\ approved q1 (Then incDec Self) = true /\
  checkContract oneNum hiddenFault = Some true /\ approved oneNum hiddenFault = false.
Proof. vm_compute. repeat split. Qed.

(* Two hundred recursive calls in a single expression. A continuation
   evaluated afresh at each use would branch twice at each stage. *)
Fixpoint chainCalls n :=
  match n with 0 => Input | S m => Then Self (chainCalls m) end.
Example shared_chain : approved oneNum (chainCalls 200) = true.
Proof. vm_compute. reflexivity. Qed.

Example interfaces :
  checkThen oneNum [] Number pairOfAnswers Inc twoNums oneNum = true /\
  checkThen oneNum [] Number pairOfAnswers Inc oneNum oneNum = false /\
  checkAnnotation oneNum [] Number (Then mixedAnswers FilterNum) oneNum = true /\
  checkAnnotation (Number,B 2 (Some 1)) [] Number Input oneNum = false /\
  checkAnnotation oneNum [] Number Input (Number,B 2 (Some 1)) = false /\
  checkAnnotation oneNum [Any] Any (Then (Var 0) (LetIn FilterNum Inc)) capOne = true.
Proof. vm_compute. repeat split. Qed.

Print Assumptions recovered_counts.
Print Assumptions battery_counts.
Print Assumptions finding3.
Print Assumptions three_tests.
Print Assumptions nested_gap.
Print Assumptions dead_code.
Print Assumptions beyond_frozen.
Print Assumptions shared_chain.
Print Assumptions interfaces.

(* Naming the tested answer once, against calling twice. Under the
   contract of zero or one answer the two have the same runs, and the
   current discipline already types the first. *)
Definition bindOnce := Then (Then Self FilterNum) Inc.
Lemma bind_once_runs call x : legalFor s call -> has Number x ->
  evalIn call [] bindOnce x = evalIn call [] (guardedUse Self) x.
Proof.
  intros L H. pose proof (L x H) as M. unfold meets, good, counted in M.
  unfold bindOnce, guardedUse. cbn [evalIn].
  destruct (call x) as [| | |v r] eqn:E; simpl in M.
  - reflexivity.
  - reflexivity.
  - destruct M as [[] _].
  - destruct M as [[_ Sr] [_ C]].
    destruct r as [| | |w t]; simpl in Sr, C; try contradiction; try lia;
      destruct v as [n|xs]; simpl; rewrite ?E; reflexivity.
Qed.
Example bind_once_typed :
  streamProof s bindOnce = true /\ approved s bindOnce = true /\
  streamProof s (guardedUse Self) = false /\ approved s (guardedUse Self) = false.
Proof. vm_compute. repeat split. Qed.
Print Assumptions bind_once_runs.
Print Assumptions bind_once_typed.

(* Equal classes of two arguments do not imply equal replies. *)
Definition replyAtOne x := match x with Num 1 => ret (Num 7) | _ => ret (Tup []) end.
Example different_calls :
  legalFor (Any,optional) replyAtOne /\ classify (Num 1) = classify (Num 2) /\
  evalIn replyAtOne [] (guardedUse (Then Inc Self)) (Num 1) = Wrong.
Proof.
  split; [|now split]. intros [[|[|n]]|ns] H; try contradiction;
    unfold meets, good, counted, optional; simpl; auto.
Qed.

(* Reusing each answer once changes multiplicity if the call can give two. *)
Definition twoAnswers (_ : value) := Give (Num 1) (ret (Num 2)).
Example bind_many :
  legalFor (Any,many) twoAnswers /\
  size (evalIn twoAnswers [] (guardedUse Self) (Num 1)) = 4 /\
  size (evalIn twoAnswers [] (Then (Then Self FilterNum) Inc) (Num 1)) = 2.
Proof.
  split; [|now split]. intros x H. unfold meets, good, counted, many; simpl; auto.
Qed.
Print Assumptions different_calls.
Print Assumptions bind_many.
