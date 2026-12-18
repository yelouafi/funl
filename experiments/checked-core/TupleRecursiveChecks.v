(* One recursive definition and two modes. In the base, the suffix is
   copied. In the step the same identity is applied to the singleton. *)
Require Import TupleRecursiveAgreement TuplePatternChecks ModeChecks Review25Checks.
Import ListNotations.

Definition oneAnswer := Line 1 0.
Definition splits := Line 1 1.
Definition exactlyLine l := Between l l.
Definition copyAt i := TuplesOf [fwd 1 1;back 1 1] [Pattern 0 0 Rest i].
Definition appendRel := Recur (copyAt 0) (copyAt 0)
  (Some (exactlyLine oneAnswer)) (Some (exactlyLine splits)).
Definition appendLib := [unchanged].

Example append_certified : certifyRecursive appendLib appendRel = exact 0.
Proof. reflexivity. Qed.
Theorem append_counts xs ys zs :
  inferRecursive appendLib appendRel (Join xs ys) = exact 1 /\
  inferRecursive appendLib appendRel (Split zs) = exact (S (length zs)).
Proof.
  split; [reflexivity|]. change (exact (1+1*length zs) = exact (S (length zs))).
  now rewrite Nat.mul_1_l.
Qed.

Theorem append_forward xs ys :
  runRecursive appendLib appendRel (Join xs ys) = [Built (ground (xs++ys))].
Proof.
  cbn [runRecursive]. induction xs as [|a xs IH]; [reflexivity|].
  cbn [traverse]. rewrite IH. reflexivity.
Qed.

Definition cutAt zs i := Parts (ground (firstn i zs)) (ground (skipn i zs)).
Theorem append_backward zs :
  runRecursive appendLib appendRel (Split zs) =
  map (cutAt zs) (seq 0 (S (length zs))).
Proof.
  cbn [runRecursive]. induction zs as [|a zs IH]; [reflexivity|].
  cbn [traverse]. rewrite IH.
  change (cutAt (a::zs) 0 ::
    (map (prepend [Some a]) (map (cutAt zs) (seq 0 (S (length zs)))) ++ []) =
    cutAt (a::zs) 0 :: map (cutAt (a::zs)) (seq 1 (S (length zs)))).
  rewrite app_nil_r,map_map, <- (seq_shift _ 0), map_map. reflexivity.
Qed.

Theorem reappend zs x y :
  In (Parts x y) (runRecursive appendLib appendRel (Split zs)) ->
  exists xs ys, x = ground xs /\ y = ground ys /\
     runRecursive appendLib appendRel (Join xs ys) = [Built (ground zs)].
Proof.
  rewrite append_backward. intros H. apply in_map_iff in H as [i [E _]].
  exists (firstn i zs),(skipn i zs). unfold cutAt in E. inversion E.
  rewrite append_forward, firstn_skipn. auto.
Qed.
Definition prefixLength a := match a with Parts p _ => length p | _ => 0 end.
Theorem every_cut_once zs :
  map prefixLength (runRecursive appendLib appendRel (Split zs)) =
    seq 0 (S (length zs)).
Proof.
  rewrite append_backward,map_map. rewrite <- (map_id (seq 0 (S (length zs)))) at 2.
  apply map_ext_in. intros i H. apply in_seq in H.
  change (length (ground (firstn i zs)) = i). unfold ground.
  rewrite map_length,firstn_length. lia.
Qed.
Theorem append_agrees xs ys zs :
  occurrences Forward zs [] (runRecursive appendLib appendRel (Join xs ys)) =
  occurrences Backward xs ys (runRecursive appendLib appendRel (Split zs)).
Proof.
  apply recursive_agreement; [rewrite (proj1 (append_counts xs ys zs))|
    rewrite (proj2 (append_counts xs ys zs))]; reflexivity.
Qed.

Example repeated_elements :
  runRecursive appendLib appendRel (Split [2;2]) =
    [Parts [] [Some 2;Some 2];Parts [Some 2] [Some 2];Parts [Some 2;Some 2] []].
Proof. reflexivity. Qed.

(* The recursive rule is independent of append. Transform each head
   with the two exclusive clauses of flip, stopping at any suffix in
   reverse. A non-bit prevents that step. *)
Definition bitLib := disjoint ++ [unchanged].
Definition mapBits := Recur (copyAt 2) flip
  (Some (Between (Line 0 0) oneAnswer))
  (Some (Between oneAnswer splits)).
Example bit_examples :
  certifyRecursive bitLib mapBits = exact 0 /\
  inferRecursive bitLib mapBits (Split [0;1;7]) = Bounds 1 (Some 4) /\
  runRecursive bitLib mapBits (Join [0;1] [7]) = [Built (ground [1;0;7])] /\
  runRecursive bitLib mapBits (Join [0;7] []) = [] /\
  runRecursive bitLib mapBits (Split [0;1;7]) =
    [Parts [] (ground [0;1;7]);Parts (ground [1]) (ground [1;7]);
     Parts (ground [1;0]) (ground [7])].
Proof. vm_compute. repeat split. Qed.

(* Duplicate successes of the base must survive every recursive step. *)
Definition doubled := TuplesOf [fwd 2 2;back 2 2] [Pattern 0 0 Rest 0;Pattern 0 0 Rest 0].
Definition twiceAppend := Recur doubled (copyAt 0)
  (Some (exactlyLine (Line 2 0))) (Some (exactlyLine (Line 2 2))).
Example twice_splits :
  inferRecursive appendLib twiceAppend (Join [1;2] [3]) = exact 2 /\
  inferRecursive appendLib twiceAppend (Split [1;2]) = exact 6 /\
  runRecursive appendLib twiceAppend (Split [1]) =
     [Parts [] [Some 1];Parts [] [Some 1];Parts [Some 1] [];Parts [Some 1] []].
Proof. vm_compute. repeat split. Qed.

Example missing_or_bad_contracts :
  inferRecursive appendLib (Recur (copyAt 0) (copyAt 0) (forwardMode appendRel) None)
    (Split []) = Problem MissingMode /\
  certifyRecursive appendLib (Recur (copyAt 0) (copyAt 0) None None) = Problem MissingMode /\
  certifyRecursive appendLib (Recur (copyAt 0) (copyAt 0) None
    (Some (exactlyLine oneAnswer))) = Problem CountViolation /\
  certifyRecursive appendLib (Recur (copyAt 0) (copyAt 0) None
    (Some (exactlyLine (Line 0 1)))) = Problem CountViolation /\
  certifyRecursive appendLib (Recur (copyAt 0) doubled (forwardMode appendRel) None)
    = Problem CountViolation /\
  certifyRecursive bitLib (Recur (copyAt 2) flip (forwardMode appendRel) None)
    = Problem CountViolation /\
  certifyRecursive [pick Declared] (Recur tag tag (forwardMode appendRel) None)
    = Problem Outside.
Proof. vm_compute. repeat split. Qed.
Print Assumptions append_counts.
Print Assumptions append_forward.
Print Assumptions append_backward.
Print Assumptions every_cut_once.
Print Assumptions reappend.
Print Assumptions append_agrees.
