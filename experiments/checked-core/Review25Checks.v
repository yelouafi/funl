(* Single programs adapted from REVIEW-25. The two flip spellings,
   unequal widths and loose transparent bounds now pass. *)
Require Import TuplePatternChecks TuplePatternAgreement ModeChecks ModeEvidence.
Require Import Review24Checks.
Import ListNotations.
Definition io l u := Spec [true;false] l (Some u).
Definition oi l u := Spec [false;true] l (Some u).
Definition ii l u := Spec [true;true] l (Some u).
Definition back l u := oi l u.

(* Finding 1.  d(x) := skip.   d[x]; x = 1 *)
Definition known := Spec [true] 1 (Some 1).
Definition made := Spec [false] 1 (Some 1).
Definition lateReturn modes := Def Transparent modes Skip.
Definition lateBind := Then px (bindTo x 1).
Example bound_by_the_caller :
  run (program [lateReturn [known]]) lateBind fresh = [oneSlot 1] /\
  certify [lateReturn [known]] = exact 0 /\
  infer [lateReturn [known]] lateBind fresh = Problem MissingMode /\
  certify [lateReturn [known; made]] = Problem OpenReturn.
Proof. vm_compute. repeat split. Qed.

(* Finding 2. The words after a hidden call. *)
Definition hitsOne := Then px (Then (bindTo x 1) (Read y)).
Example real_fault_unproved :
  verdict (infer [pick Transparent] hitsOne pair) = Reject /\
  verdict (infer [pick Declared] hitsOne pair) = Unproved /\
  run (program [pick Declared]) hitsOne pair = [Fault BadRead].
Proof. vm_compute. repeat split. Qed.
Definition allBad := Then px (Or (Then (bindTo x 1) (Read y)) (Invalid Comparison)).
Example every_completion_is_bad :
  verdict (infer [pick Transparent] allBad pair) = Reject /\
  verdict (infer [pick Declared] allBad pair) = Unproved /\
  hd_error (run (program [pick Declared]) allBad pair) = Some (Fault BadRead).
Proof. vm_compute. repeat split. Qed.
(* q lists only its testing mode, and q[y] needs the generating one. *)
Definition q := Def Declared [Spec [true] 0 (Some 1)] (bindTo x 1).
Definition qy := Call 0 [y].
Example the_word_for_a_missing_mode :
  verdict (infer [q; pick Declared] (Then (Call 1 [x]) qy) pair) = Unsupported /\
  verdict (infer [q; pick Declared] (Then (Call 1 [Lit 1]) qy) pair) = Unproved /\
  verdict (infer [q; pick Transparent] (Then (Call 1 [x]) qy) pair) = Unsupported /\
  verdict (infer [q; pick Transparent] (Then (Call 1 [Lit 1]) qy) pair) = Unsupported /\
  infer [q; pick Transparent] (Then (Call 1 [Lit 3]) qy) pair = exact 0.
Proof. vm_compute. repeat split. Qed.
(* The same four problems after a generator promised to give 0 to 2, 1 to 2
   and 0 to 0 answers. *)
Definition maybe l u := Def Declared [Spec [false] l (Some u)] (offer 1 2).
Definition problems := [Invalid Comparison; Call 5 [y]; Eq y y; Read y].
Definition words d := map (fun g => verdict (infer [d] (Then px g) pair)) problems.
Example the_lower_bound_picks_the_word :
  words (maybe 0 2) = [Unproved; Unproved; Unproved; Unproved] /\
  words (maybe 1 2) = [Unsupported; Unsupported; Unsupported; Reject] /\
  words (Def Declared [Spec [false] 0 (Some 0)] Fail)
    = [Accepted; Accepted; Accepted; Accepted].
Proof. vm_compute. repeat split. Qed.

(* Finding 3.  flip(0::t, 1::t).  flip(1::t, 0::t).  Two spellings. *)
Definition to a b := Then (bindTo x a) (bindTo y b).
Definition atMostOne g := Def Transparent [io 0 1; oi 0 1; ii 0 1] g.
Definition twoClauses := [Pattern 1 1 Rest 0; Pattern 1 1 Rest 1].
Definition twoRelations := [atMostOne (to 0 1); atMostOne (to 1 0)].
Definition oneClause := [Pattern 1 1 Rest 0].
Definition oneRelation := [atMostOne (Or (to 0 1) (to 1 0))].
Definition promise := [fwd 0 1; back 0 1].
Example two_spellings_one_verdict :
  certify twoRelations = exact 0 /\ certify oneRelation = exact 0 /\
  certifyTuples twoRelations (TuplesOf promise twoClauses) = exact 0 /\
  certifyTuples oneRelation (TuplesOf promise oneClause) = exact 0 /\
  certifyTuples twoRelations (TuplesOf [fwd 0 2; back 0 2] twoClauses) = exact 0.
Proof. vm_compute. repeat split. Qed.
Theorem two_spellings_one_relation w xs :
  runTuples twoRelations (TuplesOf promise twoClauses) w xs =
  runTuples oneRelation (TuplesOf promise oneClause) w xs.
Proof. destruct w, xs as [|[|[|n]] t]; reflexivity. Qed.

(* g(1::t, t).  g(2::a::t, t).  The widths differ, so the two clauses cannot
   be merged into one. *)
Definition startsWith n := Def Transparent [Spec [true] 0 (Some 1)] (bindTo x n).
Definition startsWith2 n := Def Transparent [Spec [true;true] 0 (Some 1)] (bindTo x n).
Definition strip := [Pattern 1 0 Rest 0; Pattern 2 0 Rest 1].
Definition stripLib := [startsWith 1; startsWith2 2].
Example exclusive_clauses_of_two_widths :
  certify stripLib = exact 0 /\
  certifyTuples stripLib (TuplesOf [fwd 0 1] strip) = exact 0 /\
  certifyTuples stripLib (TuplesOf [fwd 0 2] strip) = exact 0 /\
  runTuples stripLib (TuplesOf [] strip) Forward [1;5;6] = [tupleRow [5;6]] /\
  runTuples stripLib (TuplesOf [] strip) Forward [2;5;6] = [tupleRow [6]].
Proof. vm_compute. repeat split. Qed.
Theorem strip_gives_at_most_one xs :
  length (runTuples stripLib (TuplesOf [] strip) Forward xs) <= 1.
Proof. destruct xs as [|[|[|[|n]]] [|b t]]; cbn; auto. Qed.

(* Finding 4. The edges of the tuple layer. *)
(* A numeric query and a tuple pattern both see the transparent body. *)
Definition loosePick := Def Transparent [Spec [false] 0 None; Spec [true] 0 None] (offer 1 2).
Example consistent_visibility :
  infer [loosePick] px fresh = exact 2 /\
  certifyTuples [loosePick] tag = exact 0 /\
  certifyTuples [pick Transparent] tag = exact 0.
Proof. vm_compute. repeat split. Qed.
(* Dropping the head has one direction. An empty table of modes, a relation
   of the wrong width and a relation that does not exist. *)
Definition anyOne := Def Declared [Spec [true] 1 (Some 1)] Skip.
Definition dropHead := [Pattern 1 0 Rest 0].
Example report_words_for_tuples :
  certifyTuples [anyOne] (TuplesOf [fwd 0 1] dropHead) = exact 0 /\
  certifyTuples [anyOne] (TuplesOf [back 0 1] dropHead) = Problem MissingMode /\
  certifyTuples [anyOne] (TuplesOf [] dropHead) = Problem Outside /\
  certifyTuples [pick Transparent] (TuplesOf [fwd 0 2] [Pattern 2 1 Rest 0]) = Problem MissingMode /\
  runTuples [pick Transparent] (TuplesOf [] [Pattern 2 1 Rest 0]) Forward [1;8;9]
    = [Give [None; Some 9]] /\
  runTuples [pick Transparent] (TuplesOf [] [Pattern 0 1 Rest 4]) Forward [8]
    = [Fault MissingMode].
Proof. vm_compute. repeat split. Qed.


(* Two independent bodies, each with the same tight interval in all
   three advertised modes. Different bodies can make the two clauses overlap. *)
Definition interfaceOf (ds:list definition) := map (fun d => (visible d, modes d)) ds.
Definition arm a b := atMostOne (to a b).
Definition disjoint := twoRelations.
Definition overlap := [arm 0 1; arm 0 2].
Definition flip := TuplesOf promise twoClauses.
Example split_check :
  certify disjoint = exact 0 /\ certify overlap = exact 0 /\
  interfaceOf disjoint = interfaceOf overlap /\
  runTuples disjoint flip Forward [0] = [tupleRow [1]] /\
  runTuples overlap flip Forward [0] = [tupleRow [1];tupleRow [2]].
Proof. vm_compute. repeat split. Qed.

Theorem safe_flip w xs : length (runTuples disjoint flip w xs) <= 1.
Proof. destruct w, xs as [|[|[|n]] t]; cbn; auto. Qed.

Theorem no_interval_only_checker
   (accept:list (visibility * list contract) -> tupleDefinition -> bool)
   (sound:forall ds, ok (certify ds) = true -> accept (interfaceOf ds) flip = true ->
      forall xs, length (runTuples ds flip Forward xs) <= 1) :
   accept (interfaceOf disjoint) flip = false.
Proof.
  specialize (sound overlap eq_refl).
  change (accept (interfaceOf disjoint) flip = true ->
    forall xs, length (runTuples overlap flip Forward xs) <= 1) in sound.
  destruct (accept (interfaceOf disjoint) flip); auto.
  specialize (sound eq_refl [0]). cbn in sound. lia.
Qed.
Print Assumptions no_interval_only_checker.

(* One possible cause survives the loss of certainty. It is not evidence
   that the implementation reaches that path. *)
Example conditional_causes :
  map (fun g => explainQuery [maybe 0 2] (Then px g) pair) problems =
    map (fun e => (Problem UncertainPath, Some e)) [Outside;MissingMode;FreshLink;BadRead] /\
  explainQuery [q;pick Declared] (Then (Call 1 [Lit 1]) qy) pair =
    (Problem UncertainPath, Some MissingMode) /\
  explainQuery [pick Declared] hitsOne pair = (Problem UncertainPath, Some BadRead) /\
  explainQuery [pick Declared] guarded3 fresh = (Problem UncertainPath, Some BadRead) /\
  explainQuery [pick Transparent] hitsOne pair = (Problem BadRead, None) /\
  explainQuery [Def Declared [Spec [false] 0 (Some 0)] Fail] (Then px (Read y)) pair =
    (exact 0,None) /\
  explainLibrary [Def Transparent [Spec [false;false] 0 (Some 1)] hitsOne; pick Declared] =
    (Problem UncertainPath,Some BadRead).
Proof. vm_compute. repeat split. Qed.

Definition hiddenFlip := map (fun d => Def Declared (modes d) (body d)) disjoint.
Definition clash := [arm 1 0; arm 1 2].
Example clash_result :
  certifyTuples hiddenFlip flip = Problem Inconclusive /\
  certifyTuples overlap flip = Problem CountViolation /\
  certifyTuples clash flip = Problem CountViolation /\
  In [1] (tupleConflicts clash Forward (rules flip) (fwd 0 1)) /\
  runTuples clash flip Forward [1] = [tupleRow [0];tupleRow [2]].
Proof. vm_compute; intuition. Qed.
Example no_zero_witness n :
  length (runTuples clash flip Forward (repeat 0 n)) <= 1.
Proof. destruct n; simpl; auto. Qed.

Definition withoutTest := Def Transparent [fwd 1 1;back 1 1] (Eq x y).
Definition copyOne := TuplesOf [fwd 0 1;back 0 1] [Pattern 1 1 Rest 0].
Theorem no_third_mode xs ys :
  hits ys (runTuples [withoutTest] copyOne Forward xs) =
  hits xs (runTuples [withoutTest] copyOne Backward ys).
Proof. apply accepted_directions_agree; reflexivity. Qed.
Example still_needs_permission :
  infer [withoutTest] (Call 0 [Lit 1;Lit 1]) [] = Problem MissingMode.
Proof. reflexivity. Qed.

(* Count the actual visits for the six-slot case from the cost finding.
   Equal values consume no additional class. *)
Definition sixRows n :=
  length (visit (fun xs f => flat_map f xs)
    (inputs (repeat true 6)) [n] (fun _ _ => [tt])).
Example sparse_literals :
  map sixRows [2;6;10;100] = repeat 877 4 /\
  certify [Def Transparent [Spec (repeat true 6) 0 (Some 1)] (bindTo x 100)] = exact 0 /\
  infer [pick Declared] (Then px (bindTo x 100)) fresh = Bounds 0 (Some 2).
Proof. vm_compute. repeat split. Qed.
Print Assumptions two_spellings_one_relation.
Print Assumptions no_third_mode.
Print Assumptions sparse_literals.
