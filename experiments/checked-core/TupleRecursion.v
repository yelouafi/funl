(* Public verifier for structural recursion. A mode first needs certified
   components. Only then can we prove a promise or exhibit a bad input.
   In particular a rejected dependency is not a counterexample to the
   enclosing relation. *)
Require Export TupleWitness.
Import ListNotations.

Definition sameWidth p := leftWidth p =? rightWidth p.
Definition permissions ds d w :=
  match claimFor d w with
  | None => exact 0
  | Some _ => require (inferTuples ds (baseCase d) w) (inferTuples ds (headCase d) w)
  end.
Definition prerequisites ds d :=
  match forwardMode d,backwardMode d with
  | None,None => Problem MissingMode
  | _,_ => if forallb sameWidth (rules (headCase d))
    then require (permissions ds d Forward) (permissions ds d Backward)
    else Problem Outside
  end.
Lemma permitted ds d w r : ok (prerequisites ds d) = true -> claimFor d w = Some r ->
  forallb sameWidth (rules (headCase d)) = true /\ components ds d w.
Proof.
  unfold prerequisites. destruct (forwardMode d),(backwardMode d); try discriminate;
    destruct (forallb _ _) eqn:E; try discriminate; intros C M;
    apply ok_require in C; split; auto;
    assert (P:ok (permissions ds d w) = true) by (destruct w;tauto);
    unfold permissions in P; rewrite M in P; apply ok_require in P; exact P.
Qed.

(* Safety alone is already established by the two component checks. *)
Definition proves ds d w r :=
  match r with
  | Range (Line 0 0) None => true
  | _ => inductionCheck ds d w r
  end.
Lemma proof_rule ds d w r :
  proves ds d w r = true -> components ds d w -> invariant ds d w r.
Proof.
  destruct r as [[i j] u]. destruct i,j,u; try (intros H C; apply induction_sound; auto; exact H).
  intros _ _. split.
  - intro y. split; [apply Nat.le_0_l|exact I].
  - intros a xs. split; [apply Nat.le_0_l|discriminate].
Qed.

Inductive decision := Verified | Refuted (q:request) | Unresolved.
Definition decideMode ds d w :=
  match claimFor d w with
  | None => Verified
  | Some r =>
    if proves ds d w r then Verified
    else match find (disproves ds d r) (probes ds d w) with
         | None => Unresolved | Some q => Refuted q end
  end.
Definition mergeDecisions a b :=
  match a,b with
  | Refuted q,_ | _,Refuted q => Refuted q
  | Verified,Verified => Verified
  | _,_ => Unresolved
  end.
Definition decisions ds d :=
  mergeDecisions (decideMode ds d Forward) (decideMode ds d Backward).
Definition diagnoseRecursive ds d : result * option request :=
  match prerequisites ds d with
  | Problem e => (Problem e,None)
  | _ => match decisions ds d with
         | Verified => (exact 0,None)
         | Refuted q => (Problem CountViolation,Some q)
         | Unresolved => (Problem Inconclusive,None)
         end
  end.
Definition certifyRecursive ds d := fst (diagnoseRecursive ds d).
Definition recursiveConflict ds d := snd (diagnoseRecursive ds d).
Definition recursiveBounds ds d w n :=
  match certifyRecursive ds d with
  | Problem e => Problem e
  | _ => match claimFor d w with
         | None => Problem MissingMode
         | Some r => boundsFor r n end
  end.
Definition inferRecursive ds d q := recursiveBounds ds d (wayOf q) (sizeOfCall q).

Lemma verified_modes ds d : ok (certifyRecursive ds d) = true <->
  ok (prerequisites ds d) = true /\
  decideMode ds d Forward = Verified /\ decideMode ds d Backward = Verified.
Proof.
  unfold certifyRecursive,diagnoseRecursive,decisions.
  destruct (prerequisites ds d), (decideMode ds d Forward),(decideMode ds d Backward);
    simpl; intuition discriminate.
Qed.
Lemma verified_mode ds d w : ok (certifyRecursive ds d) = true ->
  decideMode ds d w = Verified.
Proof. rewrite verified_modes. destruct w; tauto. Qed.
Lemma recursive_entry ds d w r : ok (certifyRecursive ds d) = true ->
  claimFor d w = Some r ->
  forallb sameWidth (rules (headCase d)) = true /\ components ds d w /\ invariant ds d w r.
Proof.
  intros C M. destruct (permitted _ _ _ _ (proj1 (proj1 (verified_modes _ _) C)) M) as [W P].
  split; auto. split; auto. apply proof_rule; auto.
  pose proof (verified_mode ds d w C) as A. unfold decideMode in A. rewrite M in A.
  destruct (proves _ _ _ _); auto. destruct (find _ _); discriminate.
Qed.
Theorem traverse_sound ds d w r xs ys :
  ok (certifyRecursive ds d) = true -> claimFor d w = Some r ->
  guarantees w (boundsFor r (length xs)) (traverse ds d w xs ys).
Proof.
  intros C M. destruct (recursive_entry _ _ _ _ C M) as [_ [P H]].
  apply invariant_sound; auto.
Qed.
Theorem recursive_sound ds d q :
  guarantees (wayOf q) (inferRecursive ds d q) (runRecursive ds d q).
Proof.
  unfold inferRecursive,recursiveBounds. destruct (certifyRecursive ds d) eqn:C; [|exact I].
  destruct (claimFor d (wayOf q)) as [r|] eqn:M; [|exact I].
  destruct q; eapply traverse_sound; [rewrite C;reflexivity|exact M|rewrite C;reflexivity|exact M].
Qed.

(* Trace a rejection to a particular mode and a counterexample. *)
Lemma mode_witness ds d w q : decideMode ds d w = Refuted q ->
  exists r, claimFor d (wayOf q) = Some r /\ disproves ds d r q = true.
Proof.
  unfold decideMode. destruct (claimFor d w) as [r|] eqn:M; [|discriminate].
  destruct (proves _ _ _ _); [discriminate|].
  destruct (find _ _) as [p|] eqn:F; [|discriminate]. intros [= <-].
  apply find_some in F as [J E]. exists r. rewrite (probe_direction _ _ _ _ J). auto.
Qed.
Theorem recursive_witness ds d q :
  recursiveConflict ds d = Some q ->
  certifyRecursive ds d = Problem CountViolation /\
  exists r, claimFor d (wayOf q) = Some r /\
    Forall (validSolution (wayOf q)) (runRecursive ds d q) /\ violation ds d r q.
Proof.
  unfold recursiveConflict,certifyRecursive,diagnoseRecursive.
  destruct (prerequisites ds d) eqn:P; [|discriminate].
  destruct (decisions ds d) as [|p|] eqn:A; try discriminate. intros [= <-].
  split; [reflexivity|].
  assert (H: exists w, decideMode ds d w = Refuted p).
  { unfold decisions in A.
    destruct (decideMode ds d Forward) eqn:F, (decideMode ds d Backward) eqn:B;
      inversion A; subst; [exists Backward|exists Forward|exists Forward|exists Forward|exists Backward]; auto. }
  destruct H as [w E]. destruct (mode_witness _ _ _ _ E) as [r [M D]].
  destruct (permitted _ _ _ _ ltac:(rewrite P;reflexivity) M) as [_ C].
  exists r. split; auto. split.
  - destruct p; apply safe_from_components; apply C.
  - apply disproves_sound; auto.
Qed.
Theorem recursive_counterexample ds d :
  ok (prerequisites ds d) = true -> certifyRecursive ds d = Problem CountViolation ->
  exists q, recursiveConflict ds d = Some q /\
    exists r, claimFor d (wayOf q) = Some r /\ violation ds d r q.
Proof.
  intros P E. assert (H:exists q, recursiveConflict ds d = Some q).
  { unfold recursiveConflict,certifyRecursive,diagnoseRecursive in *.
    destruct (prerequisites ds d); [|discriminate]. destruct (decisions ds d); try discriminate; eexists; reflexivity. }
  destruct H as [q H]. exists q. split; auto.
  destruct (recursive_witness ds d q H) as [_ [r [C [_ A]]]]. eauto.
Qed.
Print Assumptions recursive_sound.
Print Assumptions recursive_witness.
Print Assumptions recursive_counterexample.
