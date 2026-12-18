(* Adapted from REVIEW-27 and the independent checks. The search list
   and the optional induction hypotheses are inputs to the checker. *)
Require Import TupleCertificates TupleRecursiveChecks TupleRecursiveAgreement TuplePatternChecks.
Require Import ModeChecks ModeEvidence Review25Checks Review26Checks.
Import ListNotations.

(* Finding 1. The same budget applies to both spellings. A false promise
   can still survive a short search.

   The step has two answers for each element (twoHeads). Joining a tuple of
   length n gives 2^n answers and splitting gives 2^(n+1) - 1. *)
Definition never := Def Transparent
  [Spec [true;true;true;false;false;false] 0 (Some 0);
   Spec [false;false;false;true;true;true] 0 (Some 0)] Fail.
Definition deadLib := [unchanged; never].
(* The same base with one more clause, three elements wide, that never succeeds. *)
Definition paddedBase := TuplesOf [fwd 1 1; back 1 1]
  [Pattern 0 0 Rest 0; Pattern 3 3 End 1].
Definition atMostSplits base u :=
  Recur base twoHeads None (Some (Between oneAnswer (Line u 0))).
Definition atMostJoins u :=
  Recur (copyAt 0) twoHeads (Some (Between oneAnswer (Line u 0))) None.
Definition splitsOf d zs := length (runRecursive deadLib d (Split zs)).
Definition joinsOf d xs := length (runRecursive deadLib d (Join xs [])).

Example witness_depth_limits :
  (* "at most 14 splits" fails at length 3, inside the search *)
  diagnoseRecursive deadLib (atMostSplits (copyAt 0) 14)
    = (Problem CountViolation, Some (Split [2;3;0])) /\
  splitsOf (atMostSplits (copyAt 0) 14) [2;3;0] = 15 /\
  (* "at most 15 splits" first fails at length 4, outside it *)
  diagnoseRecursive deadLib (atMostSplits (copyAt 0) 15) = (Problem Inconclusive, None) /\
  splitsOf (atMostSplits (copyAt 0) 15) [1;2;3;0] = 31 /\
  rejectAt deadLib (atMostSplits (copyAt 0) 15) (Split [1;2;3;0]) = true /\
  (* the same when joining: "at most 3" fails at length 2, "at most 4" at length 3 *)
  diagnoseRecursive deadLib (atMostJoins 3) = (Problem CountViolation, Some (Join [2;2] [])) /\
  joinsOf (atMostJoins 3) [2;2] = 4 /\
  diagnoseRecursive deadLib (atMostJoins 4) = (Problem Inconclusive, None) /\
  joinsOf (atMostJoins 4) [1;1;1] = 8.
Proof. vm_compute. repeat split. Qed.

Lemma the_dead_clause_never_answers w xs u :
  offerBase deadLib (atMostSplits paddedBase u) w xs
  = offerBase deadLib (atMostSplits (copyAt 0) u) w xs.
Proof. destruct w; destruct xs as [|a [|b [|c [|e t]]]]; reflexivity. Qed.
Theorem the_two_bases_run_alike u q :
  runRecursive deadLib (atMostSplits paddedBase u) q
  = runRecursive deadLib (atMostSplits (copyAt 0) u) q.
Proof.
  destruct q as [xs ys|xs]; cbn [runRecursive].
  - induction xs as [|a xs IH]; cbn [traverse];
      [apply the_dead_clause_never_answers|]. rewrite IH. reflexivity.
  - induction xs as [|a xs IH]; cbn [traverse];
      [apply the_dead_clause_never_answers|].
    rewrite IH, the_dead_clause_never_answers. reflexivity.
Qed.

Definition longer := Split [1;2;3;0].
Example same_default_and_supplied_tests :
  length defaultRequests = 192 /\
  certifyRecursive deadLib (atMostSplits paddedBase 15) = Problem Inconclusive /\
  diagnoseRecursive deadLib (atMostSplits paddedBase 15) = (Problem Inconclusive,None) /\
  diagnoseOn [longer] deadLib (atMostSplits (copyAt 0) 15) =
    (Problem CountViolation,Some longer) /\
  diagnoseOn [longer] deadLib (atMostSplits paddedBase 15) =
    (Problem CountViolation,Some longer) /\
  splitsOf (atMostSplits paddedBase 15) [1;2;3;0] = 31.
Proof. vm_compute. repeat split. Qed.
Theorem dead_stable tests h u :
  diagnoseWith tests h deadLib (atMostSplits paddedBase u) =
  diagnoseWith tests h deadLib (atMostSplits (copyAt 0) u).
Proof.
  apply shared_reports.
  - repeat constructor.
  - reflexivity.
  - repeat constructor.
  - reflexivity.
  - intros []; reflexivity.
  - intros w r _. split; [|reflexivity].
    intros xs. destruct w; destruct xs as [|a [|b [|c [|e t]]]]; reflexivity.
Qed.
Example first_supplied_violation :
  diagnoseOn [] appendLib falseSplit = (Problem Inconclusive,None) /\
  diagnoseOn [Split [];Join [7] [];longer;Split [1]] appendLib falseSplit =
    (Problem CountViolation,Some longer) /\
  diagnoseOn [Split [1];longer] appendLib falseSplit =
    (Problem CountViolation,Some (Split [1])).
Proof. vm_compute. repeat split. Qed.
Print Assumptions the_two_bases_run_alike.
Print Assumptions dead_stable.

(* Finding 2. The empty base makes both versions silent. With a
   duplicating head, the public promise alone fails induction. *)
Definition atMostOneAnswer := Between (Line 0 0) oneAnswer.
Definition noneEver := exactlyLine (Line 0 0).
Definition silentCopy := Recur (TuplesOf [fwd 0 0] []) (copyAt 0) (Some atMostOneAnswer) None.
Definition silentTwice := neverForward atMostOneAnswer.
Definition zeroJoin := Using (Some noneEver) None.
Theorem silent_same xs ys :
  runRecursive appendLib silentCopy (Join xs ys) =
  runRecursive appendLib silentTwice (Join xs ys).
Proof.
  unfold silentTwice. rewrite no_answers. cbn [runRecursive].
  induction xs; [reflexivity|]. cbn [traverse]. rewrite IHxs. reflexivity.
Qed.
Example private_proof_public_bound :
  certifyRecursive appendLib silentCopy = exact 0 /\
  certifyRecursive appendLib silentTwice = Problem Inconclusive /\
  certifyWith zeroJoin appendLib silentTwice = exact 0 /\
  inferWith zeroJoin appendLib silentTwice (Join [1;2] []) = Bounds 0 (Some 1) /\
  inferWith zeroJoin appendLib silentTwice (Split []) = Problem MissingMode /\
  certifyWith (Using None (Some noneEver)) appendLib silentTwice = Problem Inconclusive.
Proof. vm_compute. repeat split. Qed.
Theorem silent_published xs ys :
  guarantees Forward (Bounds 0 (Some 1))
    (runRecursive appendLib silentTwice (Join xs ys)).
Proof.
  pose proof (published_safe zeroJoin appendLib silentTwice (Join xs ys)) as S.
  exact S.
Qed.

(* An inconsistent hypothesis cannot manufacture a witness for the public
   promise. A correct hypothesis cannot justify a narrower public bound. *)
Definition oneSplit := Using None (Some (exactlyLine oneAnswer)).
Definition allCuts := Using None (Some (exactlyLine splits)).
Example failed_private_proof :
  diagnoseWith [Split [7]] oneSplit appendLib appendRel = (Problem Inconclusive,None) /\
  diagnoseWith [Split [7]] allCuts appendLib falseSplit =
    (Problem CountViolation,Some (Split [7])) /\
  certifyWith allCuts appendLib falseSplit = Problem Inconclusive /\
  refines safetyOnly atMostOneAnswer = false /\
  refines (AtLeast splits) (AtLeast oneAnswer) = true /\
  refines (AtLeast oneAnswer) (AtLeast splits) = false.
Proof. vm_compute. repeat split. Qed.

(* Both directions can use different private proofs. Weakening a lower
   bound and omitting an upper bound affect only the public information. *)
Definition looseAppend := Recur (copyAt 0) (copyAt 0)
  (Some atMostOneAnswer) (Some (AtLeast oneAnswer)).
Definition precise := Using (Some (exactlyLine oneAnswer)) (Some (exactlyLine splits)).
Theorem both_published xs ys zs :
  inferWith precise appendLib looseAppend (Join xs ys) = Bounds 0 (Some 1) /\
  inferWith precise appendLib looseAppend (Split zs) = Bounds 1 None /\
  occurrences Forward zs [] (runRecursive appendLib looseAppend (Join xs ys)) =
  occurrences Backward xs ys (runRecursive appendLib looseAppend (Split zs)).
Proof. repeat split; apply (agreement_with precise); reflexivity. Qed.
Print Assumptions silent_same.
Print Assumptions silent_published.
Print Assumptions both_published.

(* Finding 3. Numeric declarations remain private. *)
(* The stopping rule of the note, with the two guards declared. *)
Definition hiddenGuard n := Def Declared [io 0 1; oi 0 1] (to n n).
Definition hiddenAlphabet := [hiddenGuard 0; hiddenGuard 1].
Example a_hidden_guard_hides_the_stopping_rule :
  (* stop on 1, step on 0: at most one split, proved while the guards are visible *)
  diagnoseRecursive alphabet (stop 1) = (exact 0, None) /\
  diagnoseRecursive hiddenAlphabet (stop 1) = (Problem Inconclusive, None) /\
  (* stop on 0, step on 0: two splits of [0;0], rejected only while visible *)
  diagnoseRecursive alphabet (stop 0) = (Problem CountViolation, Some (Split [0;0])) /\
  diagnoseRecursive hiddenAlphabet (stop 0) = (Problem Inconclusive, None) /\
  (* what the interfaces alone support *)
  certifyRecursive hiddenAlphabet
    (Recur (starts 1) (starts 0) None (Some (Between (Line 0 0) splits))) = exact 0.
Proof. vm_compute. repeat split. Qed.
(* Append with "a = b" as its step, the equality declared with two interfaces. *)
Definition declaredEqual l := Def Declared [io l 1; oi l 1; ii 0 1] (Eq x y).
Definition appendOver modes := Recur (copyAt 0) (TuplesOf usual oneElement)
  (Some (fst modes)) (Some (snd modes)).
Definition exactCounts := (exactlyLine oneAnswer, exactlyLine splits).
Definition looseCounts := (Between (Line 0 0) oneAnswer, Between oneAnswer splits).
Example a_declared_interval_decides :
  certifyRecursive [unchanged; declaredEqual 1] (appendOver exactCounts) = exact 0 /\
  diagnoseRecursive [unchanged; declaredEqual 0] (appendOver exactCounts)
    = (Problem Inconclusive, None) /\
  certifyRecursive [unchanged; declaredEqual 0] (appendOver looseCounts) = exact 0.
Proof. vm_compute. repeat split. Qed.

(* Even an exact output count can hide a value tested by the caller.
   The wrapper keeps the generator's answer only when it equals one. *)
Definition generator v n := Def v [Spec [false] 1 (Some 1)] (bindTo x n).
Definition checkOne := Def Transparent [Spec [] 0 (Some 1)]
  (Local (Then (Call 0 [x]) (bindTo x 1))).
Definition libOf v n := [unchanged;checkOne;generator v n].
Definition usingGuard := Recur (copyAt 0) (TuplesOf [fwd 0 1] [Pattern 0 0 Rest 1])
  (Some (exactlyLine oneAnswer)) None.
Definition hiddenCountsExact ds :=
  Forall (fun d => visible d = Declared ->
    Forall (fun c => upper c = Some (lower c)) (modes d)) ds.
Lemma exact_declarations n : hiddenCountsExact (libOf Declared n).
Proof. repeat constructor; try discriminate. Qed.
Example accessible_counts :
  ok (prerequisites (libOf Declared 1) usingGuard) = true /\
  ok (prerequisites (libOf Declared 2) usingGuard) = true /\
  diagnoseRecursive (libOf Declared 1) usingGuard = (Problem Inconclusive,None) /\
  diagnoseRecursive (libOf Declared 2) usingGuard = (Problem Inconclusive,None) /\
  certifyRecursive (libOf Transparent 1) usingGuard = exact 0 /\
  diagnoseRecursive (libOf Transparent 2) usingGuard =
    (Problem CountViolation,Some (Join [2] [])) /\
  inspectTuple (libOf Declared 1) (headCase usingGuard) Forward [1] [7] = Bounds 0 (Some 1) /\
  runRecursive (libOf Declared 1) usingGuard (Join [7] []) = [Built [Some 7]] /\
  runRecursive (libOf Declared 2) usingGuard (Join [7] []) = [] /\
  rejectAt (libOf Declared 2) usingGuard (Join [7] []) = false.
Proof. vm_compute. repeat split. Qed.
Theorem real_invariant : claimsHold (libOf Declared 1) usingGuard.
Proof.
  intros [|] r M; [|discriminate]. injection M as <-. split.
  - intros y. split; exact (le_n _).
  - intros a xs. split; [exact (le_n _)|]. intros u E. injection E as <-. exact (le_n _).
Qed.
Theorem exact_hidden_counts_insufficient :
  ~ (forall ds d, hiddenCountsExact ds -> ok (prerequisites ds d) = true ->
    (ok (certifyRecursive ds d) = true <-> claimsHold ds d)).
Proof.
  intro H. pose proof (proj2 (H _ usingGuard (exact_declarations 1) eq_refl) real_invariant).
  discriminate.
Qed.
Print Assumptions exact_hidden_counts_insufficient.

(* Finding 4. Use the libraries from the running examples themselves. *)
Example visible_libraries :
  clearLib appendLib /\ clearLib sameLib /\ clearLib bitLib /\
  clearLib swapLib /\ clearLib alphabet.
Proof. repeat constructor. Qed.
Example example_invariants :
  claimsHold appendLib appendRel /\
  claimsHold sameLib (appendBy usual (forwardMode appendRel) (backwardMode appendRel)) /\
  claimsHold bitLib mapBits /\ claimsHold swapLib swappedSuffix /\
  claimsHold alphabet (stop 1).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  all: match goal with
  | |- claimsHold ?ds ?d =>
      apply (proj1 (transparent_certificate ds d ltac:(repeat constructor) eq_refl));
      vm_compute; reflexivity
  end.
Qed.
Definition copyStep f b := Recur (copyAt 0) (copyAt 0) f b.
Theorem append_spellings_agree tests h f b :
  ok (prerequisites appendLib (copyStep f b)) = true ->
  diagnoseWith tests h appendLib (copyStep f b) =
  diagnoseWith tests h sameLib (appendBy usual f b).
Proof.
  intro P. apply shared_reports.
  - repeat constructor.
  - exact P.
  - repeat constructor.
  - destruct f, b; try discriminate; vm_compute; reflexivity.
  - intros []; reflexivity.
  - intros w r _. split; [reflexivity|]. intro a. destruct w; reflexivity.
Qed.

(* A failed component reports its own violation even though the recursive
   step never gives it the empty input on which it fails. *)
Example a_component_is_judged_on_every_tuple :
  diagnoseRecursive sameLib
    (appendBy [fwd 1 1; back 1 1] (Some (exactlyLine oneAnswer)) None)
  = (Problem CountViolation,None).
Proof. vm_compute. reflexivity. Qed.
Print Assumptions example_invariants.
Print Assumptions append_spellings_agree.
