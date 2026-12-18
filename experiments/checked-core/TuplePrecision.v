(* When clients can see all numeric implementations, the count question
   for a supported direction is decidable exactly. This covers changes of
   clause boundaries, including overlapping patterns and unequal widths. *)
Require Export TuplePatterns.
Import ListNotations.

Lemma visible_arm ds w p n xs :
  clearLib ds -> ok (certify ds) = true -> supportsClause ds w p = true ->
  armCount ds w p n xs = exact (length (runClause ds w p xs)).
Proof.
  intros V C P. unfold armCount,runClause.
  destruct (fits w p (length xs)) eqn:A; [|reflexivity].
  unfold supportsClause,supports in P.
  destruct (nth_error ds (relation p)) as [d|] eqn:D; [|discriminate].
  destruct (findDirection (modes d) (prefixMode w p)) as [c|] eqn:M; [|discriminate].
  assert (L:lookup (modes d) (inputFrame w p xs) = Some c).
  { unfold lookup. rewrite entry_mode by exact A. exact M. }
  pose proof (proj1 (indexed_monitor ds _ d C D _ c L)) as T.
  pose proof (visible_faithful ds V (relation p) n (inputFrame w p xs) count unit count_faithful) as H.
  rewrite bind_return in H. rewrite map_length, <- (bare_library _ _ _ (clean_normal _ _ T)).
  destruct (interfaces _ _ _ _ _) as [l u|e].
  - destruct H as [-> [-> _]]. reflexivity.
  - rewrite Forall_forall in T. exact (False_rect _ (T _ H)).
Qed.

Lemma visible_count ds w ps n xs :
  clearLib ds -> ok (certify ds) = true -> forallb (supportsClause ds w) ps = true ->
  countAt ds w ps n xs = exact (length (flat_map (fun p => runClause ds w p xs) ps)).
Proof.
  intros V C. induction ps as [|p ps IH]; [reflexivity|].
  cbn [forallb]. rewrite andb_true_iff. intros [A B].
  change (plus (armCount ds w p n xs) (countAt ds w ps n xs) =
    exact (length (runClause ds w p xs ++ flat_map (fun q => runClause ds w q xs) ps))).
  rewrite (visible_arm ds w p n xs V C A), IH,app_length by auto. reflexivity.
Qed.

Definition admitsCount c n := lower c <= n /\ within (upper c) n.
Lemma exact_assessment c n : admitsCount c n -> assess c (exact n) = exact 0.
Proof.
  intros [L H]. unfold assess,exact. rewrite (proj2 (Nat.leb_le _ _) L).
  destruct (upper c) as [u|]; [|reflexivity].
  cbn [within] in H. simpl. rewrite (proj2 (Nat.leb_le _ _) H). reflexivity.
Qed.
Theorem transparent_counts ds w ps c :
  clearLib ds -> ok (certify ds) = true -> forallb (supportsClause ds w) ps = true ->
  (ok (checkPrefixes ds w ps c) = true <->
   forall xs, admitsCount c (length (flat_map (fun p => runClause ds w p xs) ps))).
Proof.
  intros V C P. split.
  - intros H xs. exact (proj2 (prefixes_sound _ _ _ _ xs C H)).
  - intro H. unfold checkPrefixes. rewrite P.
    destruct (choose _ _) as [l u|e] eqn:D; [reflexivity|].
    apply chosen_problem in D as [[n xs] [_ E]];
      [|unfold casesFor;destruct (widest _ _);discriminate].
    unfold checkRow in E. cbn [fst snd] in E.
    rewrite (visible_count _ _ _ _ _ V C P), (exact_assessment _ _ (H xs)) in E.
    discriminate.
Qed.

Corollary clause_coherence ds ds' ps ps' w c :
  clearLib ds -> ok (certify ds) = true -> forallb (supportsClause ds w) ps = true ->
  clearLib ds' -> ok (certify ds') = true -> forallb (supportsClause ds' w) ps' = true ->
  (forall xs, length (runTuples ds (TuplesOf [] ps) w xs) =
              length (runTuples ds' (TuplesOf [] ps') w xs)) ->
  ok (checkPrefixes ds w ps c) = ok (checkPrefixes ds' w ps' c).
Proof.
  intros V C P V' C' P' E. apply eq_true_iff_eq.
  rewrite (transparent_counts _ _ _ _ V C P), (transparent_counts _ _ _ _ V' C' P').
  unfold runTuples in E. cbn [rules] in E.
  split; intros H xs; [rewrite <- E|rewrite E]; auto.
Qed.
Print Assumptions transparent_counts.
Print Assumptions clause_coherence.
