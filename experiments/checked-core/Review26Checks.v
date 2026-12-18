(* Single examples adapted from REVIEW-26, plus proofs about unbounded
   counts, correlated alternatives and rejection evidence. *)
Require Import TupleCertificates.
Require Import TupleRecursiveChecks TupleRecursiveAgreement TuplePatternChecks ModeChecks.
Require Import ModeEvidence Review24Checks Review25Checks.
Import ListNotations.

(* Finding 1. Two spellings of the head of append. appendRel copies a whole
   tuple. Here the head says: one element on the left equals one on the right. *)
Definition same := Def Transparent [io 1 1; oi 1 1; ii 0 1] (Eq x y).
Definition sameLib := [unchanged; same].
Definition oneElement := [Pattern 1 1 End 1].
Definition appendBy modes := Recur (copyAt 0) (TuplesOf modes oneElement).
Definition usual := [fwd 0 1; back 0 1].
Example the_head_is_checked_on_singletons :
  certifyTuples sameLib (TuplesOf [fwd 1 1; back 1 1] oneElement) = Problem CountViolation /\
  certifyTuples sameLib (TuplesOf usual oneElement) = exact 0 /\
  certifyRecursive sameLib (appendBy usual (Some (exactlyLine oneAnswer)) None)
    = exact 0 /\
  certifyRecursive sameLib (appendBy usual None (Some (exactlyLine splits)))
    = exact 0 /\
  certifyRecursive sameLib
    (appendBy usual (Some (Between (Line 0 0) oneAnswer)) (Some (Between oneAnswer splits)))
    = exact 0 /\
  certifyRecursive appendLib appendRel = exact 0.
Proof. vm_compute. repeat split. Qed.
Theorem two_heads_one_append q :
  runRecursive sameLib (appendBy [] None None) q = runRecursive appendLib appendRel q.
Proof.
  destruct q as [xs ys|xs]; cbn [runRecursive]; induction xs as [|a xs IH];
    try reflexivity; cbn [traverse]; rewrite IH; reflexivity.
Qed.
(* The same append with its base promised to give 0 to 1 answers. *)
Definition looseCopy := TuplesOf usual [Pattern 0 0 Rest 0].
Example a_loose_component_can_be_sharpened :
  certifyTuples appendLib looseCopy = exact 0 /\
  certifyRecursive appendLib
    (Recur looseCopy (copyAt 0) (forwardMode appendRel) (backwardMode appendRel))
    = exact 0.
Proof. vm_compute. repeat split. Qed.

(* Finding 2. Two answers for each element. *)
Definition twoHeads := TuplesOf [fwd 2 2; back 2 2] [Pattern 0 0 Rest 0; Pattern 0 0 Rest 0].
Definition someLines := flat_map (fun i => map (Line i) [0;1;2;3;4]) [0;1;2;3;4].
Definition someRanges := flat_map (fun l => map (Between l) someLines) someLines.
Definition acceptedRanges (claim:range -> recursive) :=
  length (filter (fun r => ok (certifyRecursive appendLib (claim r))) someRanges).
Definition doubling := Recur (copyAt 0) twoHeads None None.
Example doubling_fails_the_sampled_finite_contracts :
  certifyTuples appendLib twoHeads = exact 0 /\ length someRanges = 625 /\
  acceptedRanges (fun r => Recur (copyAt 0) twoHeads (Some r) None) = 0 /\
  acceptedRanges (fun r => Recur (copyAt 0) twoHeads None (Some r)) = 0 /\
  map (fun xs => length (runRecursive appendLib doubling (Join xs [])))
    [[]; [1]; [1;1]; [1;1;1]] = [1; 2; 4; 8].
Proof. vm_compute. repeat split. Qed.

(* Finding 3.  R([], [], []).  R(a :: x, y, a :: z) if R(x, y, z). *)
Definition bothEmpty := TuplesOf usual [Pattern 0 0 End 0].
Definition whole b := Recur bothEmpty (copyAt 0) None b.
Example one_split_is_proved :
  certifyTuples appendLib bothEmpty = exact 0 /\
  certifyRecursive appendLib (whole (Some (exactlyLine oneAnswer))) = exact 0 /\
  certifyRecursive appendLib (whole (Some (Between (Line 0 0) oneAnswer)))
    = exact 0 /\
  certifyRecursive appendLib (whole (Some (Between (Line 0 0) splits))) = exact 0.
Proof. vm_compute. repeat split. Qed.
Theorem whole_has_one_split zs :
  runRecursive appendLib (whole None) (Split zs) = [Parts (ground zs) []].
Proof.
  cbn [runRecursive]. induction zs as [|a zs IH]; [reflexivity|].
  cbn [traverse]. rewrite IH. reflexivity.
Qed.

(* Finding 4. A false promise. The tuple layer rejects one, with a witness. *)
Definition falseSplit := Recur (copyAt 0) (copyAt 0) None (Some (exactlyLine oneAnswer)).
Example a_false_promise_is_refuted :
  diagnoseRecursive appendLib falseSplit = (Problem CountViolation,Some (Split [1])) /\
  rejectAt appendLib falseSplit (Split [1]) = true /\
  rejectAt appendLib falseSplit (Split []) = false /\
  rejectAt appendLib falseSplit (Join [1] []) = false /\
  runRecursive appendLib falseSplit (Split [1]) = [Parts [] [Some 1]; Parts [Some 1] []] /\
  certifyTuples swapLib (TuplesOf [fwd 1 1] [Pattern 2 2 Rest 2]) = Problem CountViolation.
Proof. vm_compute. repeat split. Qed.

(* Finding 5. The hint beside an uncertain path. *)
Example a_hint_is_not_evidence :
  explainQuery [pick Declared] guarded3 fresh = (Problem UncertainPath, Some BadRead) /\
  run (program [pick Declared]) guarded3 fresh = [] /\
  explainQuery [q; pick Declared] (Then (Call 1 [Lit 1]) qy) pair
    = (Problem UncertainPath, Some MissingMode) /\
  explainQuery [q; pick Declared] (Then (Call 1 [x]) qy) pair = (Problem MissingMode, None) /\
  explainQuery [pick Declared] allBad pair = (Problem UncertainPath, Some BadRead).
Proof. vm_compute. repeat split. Qed.

Theorem doubling_traces xs ys :
  length (runRecursive appendLib doubling (Join xs ys)) = 2 ^ length xs /\
  S (length (runRecursive appendLib doubling (Split xs))) = 2 ^ S (length xs).
Proof.
  cbn [runRecursive]. induction xs as [|a xs [F B]]; [split; reflexivity|].
  cbn [traverse length Nat.pow].
  change (length (map (prepend [Some a]) (traverse appendLib doubling Forward xs ys) ++
                  map (prepend [Some a]) (traverse appendLib doubling Forward xs ys) ++ []) = 2 ^ S (length xs) /\
          S (length (Parts [] (ground (a::xs)) ::
                  (map (prepend [Some a]) (traverse appendLib doubling Backward xs []) ++
                   map (prepend [Some a]) (traverse appendLib doubling Backward xs []) ++ []))) = 2 ^ S (S (length xs))).
  cbn [length]. rewrite !app_length,!map_length. simpl length. cbn [Nat.pow] in *. lia.
Qed.

Lemma exponential_growth (n:nat) : 2 + n + n*n <= 2*2^n.
Proof. induction n; [simpl;auto|]. rewrite Nat.pow_succ_r by lia. nia. Qed.
Theorem beats_every_line a b :
  exists xs, a + b * length xs < length (runRecursive appendLib doubling (Join xs [])) /\
             a + b * length xs < length (runRecursive appendLib doubling (Split xs)).
Proof.
  set (n:=2*(a+b+1)). exists (repeat 0 n).
  pose proof (exponential_growth n) as G.
  destruct (doubling_traces (repeat 0 n) []) as [X Y].
  rewrite !repeat_length in *. rewrite Nat.pow_succ_r in Y by lia.
  assert (A:2*(a+b*n) < 2 + n + n*n) by (unfold n; nia). lia.
Qed.

(* The same length profiles and the same head. In one program only the
   first 1 can stop recursion. In the other each 0 offers a stop AND a step. *)
Definition guard n := Def Transparent [io 0 1;oi 0 1] (to n n).
Definition alphabet := [guard 0; guard 1].
Definition starts i := TuplesOf [fwd 0 1;back 0 1] [Pattern 1 1 Rest i].
Definition stop i := Recur (starts i) (starts 0) None
   (Some (Between (Line 0 0) (Line 1 0))).
Example identical_bounds :
  inferTuples alphabet (starts 0) Backward = Bounds 0 (Some 1) /\
  inferTuples alphabet (starts 1) Backward = Bounds 0 (Some 1) /\
  diagnoseRecursive alphabet (stop 0) = (Problem CountViolation,Some (Split [0;0])) /\
  certifyRecursive alphabet (stop 1) = exact 0 /\
  length (runRecursive alphabet (stop 0) (Split [0;0])) = 2.
Proof. vm_compute. repeat split. Qed.
Theorem exclusive_stop xs :
  length (runRecursive alphabet (stop 1) (Split xs)) <= 1.
Proof.
  cbn [runRecursive]. induction xs as [|[|[|a]] xs IH]; try (simpl;lia).
  change (length (map (prepend [Some 0]) (traverse alphabet (stop 1) Backward xs []) ++ []) <= 1).
  rewrite app_nil_r,map_length. exact IH.
Qed.
Print Assumptions beats_every_line.
Print Assumptions exclusive_stop.

(* Even a separate exact count set at each length for each component loses
   the essential fact. Renaming the first input preserves its size and
   interchanges the two base tests. *)
Definition swapFirst (zs:list nat) :=
  match zs with [] => [] | 0::t => 1::t | 1::t => 0::t | _ => zs end.
Theorem same_profiles n k :
  (exists zs, length zs = n /\ length (runTuples alphabet (starts 0) Backward zs) = k) <->
  (exists zs, length zs = n /\ length (runTuples alphabet (starts 1) Backward zs) = k).
Proof.
  split; intros [zs [L C]]; exists (swapFirst zs);
    destruct zs as [|[|[|a]] t]; split; first [exact L|exact C].
Qed.
Print Assumptions same_profiles.

(* The safety contract and a positive lower bound both work. *)
Definition duplicateEach := Recur (copyAt 0) twoHeads
  (Some safetyOnly) (Some (AtLeast splits)).
Example unbounded_modes :
  certifyRecursive appendLib duplicateEach = exact 0 /\
  inferRecursive appendLib duplicateEach (Join [1;2] [3]) = Bounds 0 None /\
  inferRecursive appendLib duplicateEach (Split [1;2;3]) = Bounds 4 None /\
  length (runRecursive appendLib duplicateEach (Split [1;2;3])) = 15.
Proof. vm_compute. repeat split. Qed.
Theorem duplicate_agrees xs ys zs :
  occurrences Forward zs [] (runRecursive appendLib duplicateEach (Join xs ys)) =
  occurrences Backward xs ys (runRecursive appendLib duplicateEach (Split zs)).
Proof. apply recursive_agreement; reflexivity. Qed.

Theorem no_finite_upper w l u :
  let d := match w with
           | Forward => Recur (copyAt 0) twoHeads (Some (Between l u)) None
           | Backward => Recur (copyAt 0) twoHeads None (Some (Between l u))
           end in
  ok (certifyRecursive appendLib d) = false.
Proof.
  intro d. destruct (certifyRecursive appendLib d) eqn:E; [|reflexivity].
  destruct (beats_every_line (intercept u) (slope u)) as [xs [F B]].
  pose proof (recursive_sound appendLib d
    (match w with Forward => Join xs [] | Backward => Split xs end)) as S.
  unfold inferRecursive,recursiveBounds in S. rewrite E in S.
  destruct w; destruct S as [_ [_ H]];
    rewrite (recursive_erasure appendLib appendLib d doubling _ eq_refl eq_refl eq_refl) in H;
    cbn [within upperAt option_map Between maximum atSize sizeOfCall] in H; unfold atSize in H; lia.
Qed.

(* An unknown upper bound in a private component stays unknown.
   Even a real violation can be hidden by a loose interface. *)
Definition private := Def Declared [Spec [] 0 None] Skip.
Definition openCopy := TuplesOf [Spec [true;false] 0 None;Spec [false;true] 0 None]
  [Pattern 0 0 Rest 0].
Definition privateRel r := Recur openCopy openCopy None (Some r).
Example no_private_fallback :
  inferRecursive [private] (privateRel safetyOnly) (Split [1]) = Bounds 0 None /\
  diagnoseRecursive [private] (privateRel (exactlyLine oneAnswer)) =
    (Problem Inconclusive,None) /\
  rejectAt [private] (privateRel (exactlyLine oneAnswer)) (Split [1]) = false /\
  length (runRecursive [private] (privateRel (exactlyLine oneAnswer)) (Split [1])) = 2 /\
  inferRecursive [private] (privateRel safetyOnly) (Join [] []) = Problem MissingMode.
Proof. vm_compute. repeat split. Qed.

(* A failed induction can reflect either a true or a false claim. *)
Definition neverForward r :=
  Recur (TuplesOf [fwd 0 0] []) twoHeads (Some r) None.
Definition delayed := Recur (copyAt 0) twoHeads (Some (Between oneAnswer (Line 8 0))) None.
Example unproved_or_refuted :
  diagnoseRecursive appendLib (neverForward (Between (Line 0 0) oneAnswer)) =
    (Problem Inconclusive,None) /\
  certifyRecursive appendLib (neverForward (exactlyLine (Line 0 0))) = exact 0 /\
  diagnoseRecursive appendLib delayed = (Problem Inconclusive,None) /\
  rejectAt appendLib delayed (Join [1;2;3;4] []) = true /\
  length (runRecursive appendLib delayed (Join [1;2;3;4] [])) = 16.
Proof. vm_compute. repeat split. Qed.
Theorem no_answers r xs y :
  runRecursive appendLib (neverForward r) (Join xs y) = [].
Proof.
  cbn [runRecursive]. induction xs; [reflexivity|]. cbn [traverse]. rewrite IHxs. reflexivity.
Qed.

(* A failed declaration in an earlier component retains its own report. *)
Example dependency_failure :
  diagnoseRecursive appendLib
    (Recur (TuplesOf [fwd 2 2] [Pattern 0 0 Rest 0]) (copyAt 0) (Some safetyOnly) None)
    = (Problem CountViolation,None) /\
  certifyRecursive appendLib (Recur (copyAt 0) (TuplesOf [] []) (Some safetyOnly) None)
    = Problem Outside.
Proof. vm_compute. split; reflexivity. Qed.
Print Assumptions two_heads_one_append.
Print Assumptions whole_has_one_split.
Print Assumptions doubling_traces.
Print Assumptions no_finite_upper.
Print Assumptions duplicate_agrees.
Print Assumptions no_answers.

(* The base can see beyond the first element. Reuse the older swap
   pattern, so the remaining suffix is swapped at every possible cut. *)
Definition swappedSuffix := Recur swapTwo (copyAt 0)
  (Some (exactlyLine oneAnswer)) (Some (exactlyLine splits)).
Example wide_base :
  certifyRecursive swapLib swappedSuffix = exact 0 /\
  runRecursive swapLib swappedSuffix (Split [1;2;3]) =
    [Parts [] (ground [2;1;3]); Parts (ground [1]) (ground [3;2]);
     Parts (ground [1;2]) (ground [3]); Parts (ground [1;2;3]) []].
Proof. vm_compute. repeat split. Qed.
(* An End clause at width two is active at one size only. Verify its
   case separately from all larger inputs. The head always fails. *)
Definition onlyTwo := TuplesOf [back 0 1] [Pattern 2 2 End 2].
Definition noStep := TuplesOf [back 0 0] [].
Definition atTwo r := Recur onlyTwo noStep None (Some r).
Example exact_width :
  certifyRecursive swapLib (atTwo (Between (Line 0 0) (Line 0 1))) = exact 0 /\
  runRecursive swapLib (atTwo safetyOnly) (Split [1;2]) =
     [Parts [] (ground [2;1])] /\
  runRecursive swapLib (atTwo safetyOnly) (Split [1;2;3]) = [].
Proof. vm_compute. repeat split. Qed.
