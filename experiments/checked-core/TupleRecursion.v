(* Certification is a proof check. Neither the set of diagnostic requests
   nor the result of a search enters an inferred contract. *)
Require Export TupleInduction.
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

(* One optional induction hypothesis per direction. The declaration on
   the relation remains the interface for both calls and diagnostics. *)
Record hints := Using { joinHint:option range; splitHint:option range }.
Definition noHints := Using None None.
Definition hintFor h w := match w with Forward => joinHint h | Backward => splitHint h end.
Definition modeProved h ds d w :=
  match claimFor d w, hintFor h w with
  | None, None => true
  | None, Some _ => false
  | Some r, None => proves ds d w r
  | Some r, Some i => refines i r && proves ds d w i
  end.
Definition bothProved h ds d :=
  modeProved h ds d Forward && modeProved h ds d Backward.
Definition certifyWith h ds d :=
  match prerequisites ds d with
  | Problem e => Problem e
  | _ => if bothProved h ds d then exact 0 else Problem Inconclusive
  end.
Definition certifyRecursive := certifyWith noHints.
Definition boundsWith h ds d w n :=
  match certifyWith h ds d with
  | Problem e => Problem e
  | _ => match claimFor d w with
         | None => Problem MissingMode
         | Some r => boundsFor r n end
  end.
Definition recursiveBounds := boundsWith noHints.
Definition inferWith h ds d q := boundsWith h ds d (wayOf q) (sizeOfCall q).
Definition inferRecursive := inferWith noHints.

Lemma verified_modes h ds d : ok (certifyWith h ds d) = true <->
  ok (prerequisites ds d) = true /\ bothProved h ds d = true.
Proof.
  unfold certifyWith. destruct (prerequisites ds d), (bothProved h ds d);
    simpl; intuition discriminate.
Qed.
Lemma verified_mode h ds d w : ok (certifyWith h ds d) = true ->
  modeProved h ds d w = true.
Proof. rewrite verified_modes. unfold bothProved. rewrite andb_true_iff. destruct w; tauto. Qed.

Lemma recursive_entry h ds d w r : ok (certifyWith h ds d) = true ->
  claimFor d w = Some r ->
  forallb sameWidth (rules (headCase d)) = true /\ components ds d w /\
  match hintFor h w with
  | None => invariant ds d w r
  | Some i => refines i r = true /\ invariant ds d w i
  end.
Proof.
  intros C M. destruct (permitted _ _ _ _ (proj1 (proj1 (verified_modes _ _ _) C)) M) as [W P].
  split; auto. split; auto.
  pose proof (verified_mode h ds d w C) as A. unfold modeProved in A. rewrite M in A.
  destruct (hintFor h w); [apply andb_true_iff in A as [L A];split;auto|];
    apply proof_rule; auto.
Qed.
Theorem traverse_sound h ds d w r xs ys :
  ok (certifyWith h ds d) = true -> claimFor d w = Some r ->
  guarantees w (boundsFor r (length xs)) (traverse ds d w xs ys).
Proof.
  intros C M. destruct (recursive_entry _ _ _ _ _ C M) as [_ [P H]].
  destruct (hintFor h w) as [i|]; [|apply invariant_sound; auto].
  destruct H as [R H]. destruct (invariant_sound ds d w i xs ys P H) as [T K].
  split; [exact T|exact (inclusion _ _ _ _ R K)].
Qed.
Theorem published_safe h ds d q :
  guarantees (wayOf q) (inferWith h ds d q) (runRecursive ds d q).
Proof.
  unfold inferWith,boundsWith. destruct (certifyWith h ds d) eqn:C; [|exact I].
  destruct (claimFor d (wayOf q)) as [r|] eqn:M; [|exact I].
  destruct q; eapply (traverse_sound h); [rewrite C;reflexivity|exact M|rewrite C;reflexivity|exact M].
Qed.
Corollary recursive_sound ds d q :
  guarantees (wayOf q) (inferRecursive ds d q) (runRecursive ds d q).
Proof. apply published_safe. Qed.

(* A successful private proof changes neither a published bound nor the
   availability of a direction. The run takes no hints. *)
Theorem published_interface h ds d w n :
  ok (certifyWith h ds d) = true ->
  boundsWith h ds d w n =
  match claimFor d w with Some r => boundsFor r n | None => Problem MissingMode end.
Proof. unfold boundsWith. destruct (certifyWith h ds d); [auto|discriminate]. Qed.
Print Assumptions published_safe.
Print Assumptions recursive_sound.
Print Assumptions published_interface.
