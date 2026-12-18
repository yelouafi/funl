(* rotate(z, r) if append(x, y, z), append(y, x, r).
   The same table slot is called twice, in opposite directions. *)
Require Export TupleCompositionSound.
Require Import TupleRecursiveChecks.
Import ListNotations.

Definition appendEntry := Implement appendLib appendRel noHints.
Definition rotationLibrary := [appendEntry].
Definition rotate : query := [Invoke 0 Backward; Exchange; Invoke 0 Forward].

(* The verifier needs just this public interface. No cut enumeration or
   knowledge of which answers append produces enters these proofs. *)
Definition appendInterface :=
  Modes (Available (exactlyLine oneAnswer) true) (Available (exactlyLine splits) true).
Example append_published : publish appendEntry = appendInterface.
Proof. reflexivity. Qed.
Lemma rotation_step n k :
  analyzeRows [appendInterface] rotate (Flow Forward (Some n) (exact k)) =
  Flow Forward (Some n) (exact (k * S n)).
Proof.
  assert (B:singleStep [appendInterface] (Invoke 0 Backward) Forward (Some n) =
            Flow Backward (Some n) (exact (S n))).
  { change (Flow Backward (Some n) (exact (S (n+0))) = Flow Backward (Some n) (exact (S n))). now rewrite Nat.add_0_r. }
  cbn [rotate analyzeRows fold_left].
  rewrite (advance_exact _ _ _ _ _ _ k _ B).
  rewrite (advance_exact [appendInterface] Exchange Backward (Some n) Backward (Some n) _ 1 eq_refl).
  rewrite (advance_exact [appendInterface] (Invoke 0 Forward) Backward (Some n) Forward (Some n) _ 1 eq_refl).
  now rewrite !Nat.mul_1_r.
Qed.
Theorem rotate_inferred n :
  inferQuery rotationLibrary rotate n = Flow Forward (Some n) (exact (S n)).
Proof.
  unfold inferQuery,rotationLibrary,analyzeQuery. cbn [map].
  rewrite append_published,rotation_step,Nat.mul_1_l. reflexivity.
Qed.
Theorem rotate_twice_inferred n :
  inferQuery rotationLibrary (rotate ++ rotate) n =
  Flow Forward (Some n) (exact (S n * S n)).
Proof.
  unfold inferQuery,rotationLibrary,analyzeQuery. cbn [map].
  rewrite append_published,analyze_sequence,!rotation_step,Nat.mul_1_l. reflexivity.
Qed.
Theorem rotate_verified xs :
  length (runQuery rotationLibrary rotate xs) = S (length xs) /\
  Forall (fun a => exists ys, a = Built (ground ys) /\ length ys = length xs)
         (runQuery rotationLibrary rotate xs).
Proof.
  pose proof (query_sound rotationLibrary rotate xs) as H.
  rewrite rotate_inferred in H. destruct H as [T [L U]].
  split; [apply Nat.le_antisymm;assumption|].
  eapply Forall_impl; [|exact T]. intros [r|x y|e] [F S]; try contradiction.
  destruct (full_ground _ F) as [ys ->]. exists ys. split; auto.
  change (length (ground ys) = length xs) in S. unfold ground in S. now rewrite map_length in S.
Qed.

(* The stronger statement about the actual answers needs the two
   implementation theorems for append, as well as branch isolation. *)
Definition rotationAt (xs:list nat) i := skipn i xs ++ firstn i xs.
Lemma first_call xs :
  runQuery rotationLibrary [Invoke 0 Backward] xs =
  map (cutAt xs) (seq 0 (S (length xs))).
Proof.
  cbn [runQuery rotationLibrary runRows fold_left flat_map send]. rewrite read_ground,app_nil_r.
  apply append_backward.
Qed.
Lemma rejoin_swapped x y :
  runRows (map runEntry rotationLibrary) [Exchange;Invoke 0 Forward]
    [Parts (ground x) (ground y)] = [Built (ground (y++x))].
Proof.
  cbn [runRows fold_left flat_map send app]. rewrite !read_ground,app_nil_r.
  apply append_forward.
Qed.
Theorem rotate_order xs :
  runQuery rotationLibrary rotate xs =
  map (fun i => Built (ground (rotationAt xs i))) (seq 0 (S (length xs))).
Proof.
  unfold runQuery. change rotate with ([Invoke 0 Backward] ++ [Exchange;Invoke 0 Forward]).
  rewrite run_sequence.
  fold (runQuery rotationLibrary [Invoke 0 Backward] xs).
  rewrite first_call,continue_each.
  generalize (seq 0 (S (length xs))). intro indices.
  induction indices as [|i rest IH]; [reflexivity|].
  cbn [map flat_map]. rewrite IH. unfold cutAt. rewrite rejoin_swapped. reflexivity.
Qed.

Example rotations :
  runQuery rotationLibrary rotate [1;2;3] =
    map (fun t => Built (ground t)) [[1;2;3];[2;3;1];[3;1;2];[1;2;3]] /\
  runQuery rotationLibrary rotate [] = [Built []] /\
  runQuery rotationLibrary rotate [7;7] = repeat (Built (ground [7;7])) 3.
Proof. vm_compute. repeat split. Qed.
Print Assumptions rotate_inferred.
Print Assumptions rotate_twice_inferred.
Print Assumptions rotate_verified.
Print Assumptions rotate_order.
