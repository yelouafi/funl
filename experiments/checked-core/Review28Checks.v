(* Single-program regressions from REVIEW-28.md, followed by the strengthened proofs. *)
Require Import TupleStartQueries.
Require Import TupleCertificates TupleRecursiveChecks TupleRecursiveAgreement TuplePatternChecks.
Require Import ModeChecks ModeEvidence Review25Checks Review26Checks Review27Checks.
Require Import TupleRotate TupleCompositionSound TupleCompositionChecks.
Import ListNotations.

(* ---------------------------------------------------------------- Finding 1
   Split off the last element.

     R([], [e], [e])
     R(a :: x, y, a :: z)  if  R(x, y, z)

   A nonempty tuple has exactly one such split, and the empty tuple has none. *)
Definition lastOne promise :=
  Recur (TuplesOf usual oneElement) (copyAt 0) None (Some promise).
Theorem one_last_element a zs :
  runRecursive sameLib (lastOne safetyOnly) (Split (zs ++ [a]))
  = [Parts (ground zs) [Some a]].
Proof.
  cbn [runRecursive]. induction zs as [|b zs IH]; [reflexivity|].
  cbn [app traverse]. rewrite IH. destruct zs; reflexivity.
Qed.
Example no_last_element_of_nothing :
  runRecursive sameLib (lastOne safetyOnly) (Split []) = [].
Proof. reflexivity. Qed.

Definition atMostOneSplit := Between (Line 0 0) oneAnswer.
Definition atMostLength := Between (Line 0 0) (Line 0 1).
(* Every hint made of two lines with coefficients up to 3, or one with no largest count. *)
Definition smallLines := flat_map (fun a => map (Line a) [0;1;2;3]) [0;1;2;3].
Definition smallHints := map AtLeast smallLines ++
  flat_map (fun l => map (Between l) smallLines) smallLines.
Definition provesWith hint :=
  ok (certifyWith (Using None (Some hint)) sameLib (lastOne atMostOneSplit)).
Example a_true_promise_no_hint_proves :
  certifyRecursive sameLib (lastOne atMostOneSplit) = Problem Inconclusive /\
  length smallHints = 272 /\
  length (filter provesWith smallHints) = 0 /\
  (* the search finds no witness, as there is none *)
  diagnoseRecursive sameLib (lastOne atMostOneSplit) = (Problem Inconclusive, None) /\
  (* what is proved: at most as many splits as elements *)
  certifyRecursive sameLib (lastOne atMostLength) = exact 0.
Proof. vm_compute. repeat split. Qed.

(* The last two elements, swapped, behave the same: one split from length 2 on. *)
Definition lastTwo promise := Recur onlyTwo (copyAt 0) None (Some promise).
Definition provesTwoWith hint :=
  ok (certifyWith (Using None (Some hint)) swapLib (lastTwo atMostOneSplit)).
Example the_last_two_as_well :
  runRecursive swapLib (lastTwo safetyOnly) (Split [1;2;3;4])
    = [Parts (ground [1;2]) (ground [4;3])] /\
  certifyRecursive swapLib (lastTwo atMostOneSplit) = Problem Inconclusive /\
  length (filter provesTwoWith smallHints) = 0 /\
  certifyRecursive swapLib (lastTwo atMostLength) = exact 0.
Proof. vm_compute. repeat split. Qed.

(* Composed: move the last element to the front. *)
Definition lastEntry := Implement sameLib (lastOne atMostLength) noHints.
Definition lastFirst := [Invoke 1 Backward; Exchange; Invoke 0 Forward].
Example the_loose_count_travels :
  inferQuery [appendEntry; lastEntry] lastFirst 3
    = Flow Forward (Some 3) (Bounds 0 (Some 3)) /\
  runQuery [appendEntry; lastEntry] lastFirst [1;2;3] = [Built (ground [3;1;2])].
Proof. vm_compute. repeat split. Qed.

(* What a hint does and does not do, on append. Each line is unproved. *)
Example what_a_hint_cannot_do :
  (* a hint with no largest count, for a promise that has one *)
  certifyWith (Using None (Some (AtLeast splits))) appendLib appendRel = Problem Inconclusive /\
  (* a hint for a direction that is not listed *)
  certifyWith (Using (Some (exactlyLine oneAnswer)) (Some (exactlyLine splits))) appendLib
    (Recur (copyAt 0) (copyAt 0) (forwardMode appendRel) None) = Problem Inconclusive /\
  (* a hint whose smallest count is below the promise's *)
  certifyWith (Using None (Some (Between oneAnswer splits))) appendLib appendRel
    = Problem Inconclusive /\
  (* a true hint for a false promise *)
  certifyWith allCuts appendLib falseSplit = Problem Inconclusive /\
  (* safety alone as a hint for a count *)
  certifyWith (Using (Some safetyOnly) None) appendLib appendRel = Problem Inconclusive.
Proof. vm_compute. repeat split. Qed.

(* ---------------------------------------------------------------- Finding 2
   One false promise, its constant renamed.

     R([], c :: y, c :: y)
     R(c :: x, y, c :: z)  if  R(x, y, z)

   promised "at most one split". Splitting [c; c] gives two. *)
Definition stopAndStepOn c := diagnoseRecursive [guard c] (stop 0).
Example the_constant_decides_the_word :
  stopAndStepOn 0 = (Problem CountViolation, Some (Split [0;0])) /\
  stopAndStepOn 1 = (Problem CountViolation, Some (Split [1;1])) /\
  stopAndStepOn 2 = (Problem CountViolation, Some (Split [2;2])) /\
  stopAndStepOn 3 = (Problem Inconclusive, None) /\
  stopAndStepOn 4 = (Problem Inconclusive, None) /\
  stopAndStepOn 7 = (Problem Inconclusive, None) /\
  (* the check alone says the same for all six *)
  map (fun c => certifyRecursive [guard c] (stop 0)) [0;1;2;3;4;7]
    = repeat (Problem Inconclusive) 6 /\
  length (runRecursive [guard 7] (stop 0) (Split [7;7])) = 2 /\
  rejectAt [guard 7] (stop 0) (Split [7;7]) = true.
Proof. vm_compute. repeat split. Qed.
(* The values the default requests are made of. *)
Definition valuesOf q :=
  match q with Join xs ys => xs ++ ys | Split zs => zs end.
Example the_default_requests :
  length defaultRequests = 192 /\
  nodup Nat.eq_dec (flat_map valuesOf defaultRequests) = [3; 2; 1; 0] /\
  (* no request holds the value 3 twice *)
  forallb (fun q => count_occ Nat.eq_dec (valuesOf q) 3 <=? 1) defaultRequests = true.
Proof. vm_compute. repeat split. Qed.

(* ---------------------------------------------------------------- Finding 3
   "Split, then split again" hands a pair to a split, whatever the input. *)
Definition splitTwice := [Invoke 0 Backward; Invoke 0 Backward].
Example an_ill_formed_query_has_three_words :
  (* the first split always answers *)
  multiplicity (inferQuery [appendEntry] splitTwice 2) = Problem WrongShape /\
  (* the first split may give no answer *)
  multiplicity (inferQuery [optionalCuts] splitTwice 2) = Problem UncertainPath /\
  (* the first split is proved to give none. Entry 7 does not exist. *)
  multiplicity (inferQuery [noCuts] (splitTwice ++ [Invoke 7 Forward]) 2) = exact 0 /\
  runQuery [noCuts] (splitTwice ++ [Invoke 7 Forward]) [1;2] = [].
Proof. vm_compute. repeat split. Qed.

Print Assumptions one_last_element.
(* If it can grow from 0 to 1 but stays <= 1 everywhere, no affine upper
   invariant works. The actual count need not be an invariant. *)
Lemma no_last_invariant r :
  refines r atMostOneSplit = true ->
  invariant sameLib (lastOne atMostOneSplit) Backward r -> False.
Proof.
  destruct r as [lo [[a b]|]]; [|intro D; apply andb_true_iff in D as [_ D]; discriminate].
  intros R [_ H].
  specialize (H 0 []). destruct H as [_ H].
  specialize (H (Line a b) eq_refl).
  change (1 + 1 * (a + b * 0) <= a + b * 1) in H.
  apply andb_true_iff in R as [_ C].
  change (lineCheck true 0 (Line a b) (Line 1 0) = true) in C.
  apply (proj1 (line_spec _ _ _ _)) with (m:=2) in C.
  - unfold atSize in C; simpl in C; lia.
  - right. split; auto; lia.
Qed.

Theorem no_possible_hint h :
  ok (certifyWith h sameLib (lastOne atMostOneSplit)) = false.
Proof.
  destruct (ok _) eqn:C; [|reflexivity].
  exfalso.
  destruct (recursive_entry h _ _ Backward atMostOneSplit C eq_refl) as [_ [_ H]].
  destruct (hintFor h Backward) as [r|].
  - destruct H as [R H]. exact (no_last_invariant r R H).
  - exact (no_last_invariant atMostOneSplit eq_refl H).
Qed.
Print Assumptions no_possible_hint.
Theorem lastOne_later xs :
  guarantees Backward (boundsFor atMostOneSplit (length xs))
    (runRecursive sameLib (lastOne atMostOneSplit) (Split xs)).
Proof.
  apply (start_later 1).
  - split; reflexivity.
  - intros [|a [|b t]] y H; simpl in H; try lia; split; cbn; lia.
  - intros a [|b t] H; [simpl in H; lia|].
    split; [apply Nat.le_0_l|].
    intros u E; inversion E; subst; destruct t; reflexivity.
Qed.

Theorem lastTwo_later xs :
  guarantees Backward (boundsFor atMostOneSplit (length xs))
    (runRecursive swapLib (lastTwo atMostOneSplit) (Split xs)).
Proof.
  apply (start_later 2).
  - split; reflexivity.
  - intros [|a [|b [|c t]]] y H; simpl in H; try lia; split; cbn; lia.
  - intros a [|b [|c t]] H; simpl in H; try lia.
    split; [apply Nat.le_0_l|].
    intros u E; inversion E; subst; destruct t; reflexivity.
Qed.
Print Assumptions lastOne_later.
Print Assumptions lastTwo_later.

(* The private start is exact for lengths below its length. It cannot
   weaken the promise, cover up a false count, or add a missing mode. *)
Example checked_starts :
  certifyStarts sameLib (lastOne atMostOneSplit) [] [0] = true /\
  certifyStarts swapLib (lastTwo atMostOneSplit) [] [0;0] = true /\
  certifyStarts sameLib (lastOne atMostOneSplit) [] [] = false /\
  certifyStarts sameLib (lastOne atMostOneSplit) [] [1] = false /\
  certifyStarts sameLib (lastOne atMostOneSplit) [0] [0] = false /\
  certifyStarts sameLib (lastOne (constantCount 0)) [] [0;1] = false /\
  certifyStarts [guard 7] (stop 0) [] [0] = false /\
  certifyStarts appendLib appendRel [1] [1;2] = true.
Proof. vm_compute. repeat split. Qed.

Example structural_checks :
  checkQuery [appendEntry] splitTwice 2 = faultSummary WrongShape /\
  checkQuery [optionalCuts] splitTwice 2 = faultSummary WrongShape /\
  checkQuery [noCuts] splitTwice 2 = faultSummary WrongShape /\
  checkQuery [noCuts] [Invoke 0 Backward; Invoke 7 Forward] 2 = faultSummary Outside /\
  multiplicity (checkQuery [noCuts] rotate 2) = exact 0 /\
  multiplicity (checkQuery [optionalCuts] rotate 2) = Problem UncertainPath.
Proof. vm_compute. repeat split. Qed.
Print Assumptions checked_starts.
Print Assumptions structural_checks.

Definition movePlans :=
  [Ordinary appendEntry; Started sameLib (lastOne atMostOneSplit) [] [0]].
Theorem move_inferred size :
  checkPlans movePlans lastFirst size = Flow Forward (Some size) (Bounds 0 (Some 1)).
Proof. reflexivity. Qed.
Theorem move_order xs a :
  runQuery (map entry movePlans) lastFirst (xs++[a]) = [Built (ground (a::xs))].
Proof.
  change lastFirst with ([Invoke 1 Backward] ++ [Exchange;Invoke 0 Forward]).
  unfold runQuery. rewrite run_sequence.
  assert (A:runRecursive sameLib (lastOne atMostOneSplit) (Split (xs++[a])) =
            [Parts (ground xs) [Some a]]).
  { rewrite <- one_last_element. apply recursive_erasure;reflexivity. }
  change (runRows (map runEntry (map entry movePlans)) [Exchange;Invoke 0 Forward]
    (runQuery (map entry movePlans) [Invoke 1 Backward] (xs++[a])) = [Built (ground (a::xs))]).
  assert (B:runQuery (map entry movePlans) [Invoke 1 Backward] (xs++[a]) =
            [Parts (ground xs) [Some a]]).
  { cbn [runQuery runRows fold_left flat_map send]. rewrite read_ground,app_nil_r. exact A. }
  rewrite B. cbn [runRows fold_left flat_map send readTuple app]. rewrite read_ground,app_nil_r.
  exact (append_forward [a] xs).
Qed.
Example move_empty :
  runQuery (map entry movePlans) lastFirst [] = [].
Proof. reflexivity. Qed.
Print Assumptions move_inferred.
Print Assumptions move_order.
