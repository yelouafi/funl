(* Nonrecursive relations on two flat tuples of numbers.
   A clause relates two fixed prefixes by an existing numeric relation.
   End requires an empty remainder. Rest copies the untouched suffix.
   Only the numeric relation sees prefix slots, always left then right.
   No annotation is consulted at runtime. *)
Require Export ModeEvidence.
Import ListNotations.

Inductive way := Forward | Backward.
Inductive ending := End | Rest.
Record clause := Pattern {
  leftWidth : nat; rightWidth : nat; endingAt : ending; relation : nat
}.
Record tupleDefinition := TuplesOf { tupleModes : list contract; rules : list clause }.
Definition direction w := match w with Forward => [true;false] | Backward => [false;true] end.
Definition sourceWidth w p := match w with Forward => leftWidth p | Backward => rightWidth p end.
Definition targetWidth w p := match w with Forward => rightWidth p | Backward => leftWidth p end.
Definition fits w p n :=
  match endingAt p with
  | End => sourceWidth w p =? n
  | Rest => sourceWidth w p <=? n
  end.
Definition inputFrame w p (xs:list nat) :=
  let given := map (@Some nat) (firstn (sourceWidth w p) xs) in
  let fresh := repeat (@None nat) (targetWidth w p) in
  match w with Forward => given ++ fresh | Backward => fresh ++ given end.
Definition outputPrefix w p (r:frame) :=
  match w with
  | Forward => skipn (leftWidth p) r
  | Backward => firstn (leftWidth p) r end.
Definition produce w p (xs:list nat) a :=
  match a with
  | Fault e => Fault e
  | Give r => Give (outputPrefix w p r ++ map (@Some nat) (skipn (sourceWidth w p) xs))
  end.
Definition runClause ds w p xs : trace :=
  if fits w p (length xs) then
    map (produce w p xs) (program ds (relation p) (inputFrame w p xs))
  else [].
Definition runTuples ds d w xs := flat_map (fun p => runClause ds w p xs) (rules d).

Theorem tuple_erasure ds ds' d d' w xs :
  map body ds = map body ds' -> rules d = rules d' ->
  runTuples ds d w xs = runTuples ds' d' w xs.
Proof.
  intros E R. unfold runTuples,runClause. rewrite R,(same_bodies _ _ E). reflexivity.
Qed.

(* Only the mode and count contract of a prefix relation are needed.
   An unmatched pattern contributes zero, with no call. *)
Definition prefixMode w p :=
  let a := match w with Forward => true | Backward => false end in
  repeat a (leftWidth p) ++ repeat (negb a) (rightWidth p).
Definition findDirection ms dirs := find (fun c => sameMode (directions c) dirs) ms.
Definition clauseBounds ds w p n :=
  if fits w p n then
    match nth_error ds (relation p) with
    | Some d =>
        match findDirection (modes d) (prefixMode w p) with
        | Some c => Bounds (lower c) (upper c)
        | None => Problem MissingMode end
    | None => Problem MissingMode end
  else exact 0.
Definition boundsAt ds w ps n :=
  fold_right (fun p r => plus (clauseBounds ds w p n) r) (exact 0) ps.

(* All larger lengths have exactly the same matched clauses. One
   successor beyond the largest pattern includes the strict-overflow case. *)
Fixpoint cutoff w ps :=
  match ps with
  | [] => 0
  | p::tail => Nat.max (S (sourceWidth w p)) (cutoff w tail)
  end.
Definition checkLengths ds w ps c :=
  choose (seq 0 (S (cutoff w ps))) (fun n => assess c (boundsAt ds w ps n)).
Definition checkDirection ds ps c :=
  match directions c with
  | [true;false] => checkLengths ds Forward ps c
  | [false;true] => checkLengths ds Backward ps c
  | _ => Problem MissingMode
  end.
Definition certifyTuples ds d :=
  require (certify ds)
    (if wellFormed 2 (tupleModes d)
     then choose (tupleModes d) (checkDirection ds (rules d))
     else Problem Outside).
Definition inferTuples ds d w :=
  match certifyTuples ds d with
  | Problem e => Problem e
  | _ => match findDirection (tupleModes d) (direction w) with
         | None => Problem MissingMode
         | Some c => Bounds (lower c) (upper c)
         end
  end.

Lemma indexed_modes ds i d : ok (certify ds) = true ->
  nth_error ds i = Some d -> meets d (program ds i).
Proof.
  revert i. induction ds as [|a ds IH]; intros [|i] C N; try discriminate.
  - inversion N; subst. apply certified_modes,C.
  - apply IH; [apply ok_require in C; apply C|exact N].
Qed.
Lemma fits_min w p n : fits w p n = true -> sourceWidth w p <= n.
Proof.
  unfold fits. destruct (endingAt p); [rewrite Nat.eqb_eq|rewrite Nat.leb_le]; lia.
Qed.
Lemma mode_known xs : mode (map (@Some nat) xs) = repeat true (length xs).
Proof. induction xs; simpl; congruence. Qed.
Lemma mode_fresh n : mode (repeat None n) = repeat false n.
Proof. induction n; simpl; congruence. Qed.
Lemma entry_mode w p xs : fits w p (length xs) = true ->
  mode (inputFrame w p xs) = prefixMode w p.
Proof.
  intro F. apply fits_min in F. destruct w; unfold inputFrame, prefixMode;
    unfold mode; rewrite map_app; fold mode;
    rewrite mode_known, mode_fresh, firstn_length, Nat.min_l by exact F; reflexivity.
Qed.
Lemma complete_length s r : complete s r -> length r = length s.
Proof. intros [E _]. induction E; simpl; congruence. Qed.
Lemma complete_prefix w p xs r : fits w p (length xs) = true ->
  complete (inputFrame w p xs) r ->
  length (outputPrefix w p r) = targetWidth w p.
Proof.
  intros F R. apply fits_min in F. apply complete_length in R.
  destruct w; unfold inputFrame in R; rewrite app_length, map_length,
    firstn_length, repeat_length, Nat.min_l in R by exact F;
    cbn [outputPrefix targetWidth sourceWidth] in *;
    rewrite ?skipn_length, ?firstn_length; lia.
Qed.
Lemma full_prefix w p r : full r = true -> full (outputPrefix w p r) = true.
Proof.
  unfold full. intro H. pose proof (firstn_skipn (leftWidth p) r) as E.
  rewrite <- E, forallb_app in H. apply andb_true_iff in H. destruct w; apply H.
Qed.
Lemma full_known xs : full (map (@Some nat) xs) = true.
Proof. induction xs; simpl; auto. Qed.

(* A successful clause returns a fully known tuple with a precise length. *)
Definition outputShape w p n r :=
  full r = true /\ length r = targetWidth w p + (n - sourceWidth w p).
Theorem clause_sound ds w p xs : ok (certify ds) = true ->
  covers (outputShape w p (length xs)) (clauseBounds ds w p (length xs))
    (runClause ds w p xs).
Proof.
  intros C. unfold clauseBounds,runClause.
  destruct (fits w p (length xs)) eqn:F; [|apply empty_exact].
  destruct (nth_error ds (relation p)) as [d|] eqn:N; [|exact I].
  destruct (findDirection (modes d) (prefixMode w p)) as [c|] eqn:L; [|exact I].
  assert (M : lookup (modes d) (inputFrame w p xs) = Some c).
  { unfold lookup. rewrite entry_mode by exact F. exact L. }
  destruct (indexed_modes ds _ d C N _ c M) as [H B].
  cbn [covers]. rewrite map_length, Forall_map. split; [|exact B].
  eapply Forall_impl; [|exact H]. intros [r|e] R; [|contradiction].
  cbn [produce clean]. unfold outputShape. split.
  - unfold full. rewrite forallb_app. apply andb_true_iff. split.
    + apply full_prefix. exact (proj2 R).
    + apply full_known.
  - rewrite app_length, map_length, skipn_length, (complete_prefix w p xs r F R).
    reflexivity.
Qed.

Lemma fits_cutoff w p n m :
  sourceWidth w p < n -> sourceWidth w p < m -> fits w p n = fits w p m.
Proof.
  intros N M. unfold fits. destruct (endingAt p).
  - rewrite (proj2 (Nat.eqb_neq (sourceWidth w p) n) ltac:(lia)),
      (proj2 (Nat.eqb_neq (sourceWidth w p) m) ltac:(lia)). reflexivity.
  - rewrite (proj2 (Nat.leb_le _ _) (Nat.lt_le_incl _ _ N)),
      (proj2 (Nat.leb_le _ _) (Nat.lt_le_incl _ _ M)). reflexivity.
Qed.
Theorem bounds_stable ds w ps n m :
  cutoff w ps <= n -> cutoff w ps <= m -> boundsAt ds w ps n = boundsAt ds w ps m.
Proof.
  induction ps as [|p ps IH]; [reflexivity|]. cbn [cutoff]. intros N M.
  change (plus (clauseBounds ds w p n) (boundsAt ds w ps n) =
          plus (clauseBounds ds w p m) (boundsAt ds w ps m)).
  unfold clauseBounds. rewrite (fits_cutoff w p n m) by lia. rewrite IH by lia. reflexivity.
Qed.
Definition closedTuple (r:frame) := full r = true.
Lemma bounds_sound ds w ps xs : ok (certify ds) = true ->
  covers closedTuple (boundsAt ds w ps (length xs))
    (flat_map (fun p => runClause ds w p xs) ps).
Proof.
  intro C. induction ps as [|p ps IH]; [apply empty_exact|].
  apply plus_sound; [|exact IH].
  pose proof (clause_sound ds w p xs C) as H.
  destruct (clauseBounds ds w p (length xs)); [|exact I].
  destruct H as [A B]. split; auto. eapply Forall_impl; [|exact A].
  intros [r|e] E; [apply E|contradiction].
Qed.
Lemma length_checked ds w ps c n :
  ok (checkLengths ds w ps c) = true ->
  ok (assess c (boundsAt ds w ps n)) = true.
Proof.
  intros C. set (j:= Nat.min n (cutoff w ps)).
  assert (B : boundsAt ds w ps n = boundsAt ds w ps j).
  { unfold j. destruct (le_dec n (cutoff w ps)).
    - rewrite Nat.min_l by lia; auto.
    - apply bounds_stable; lia. }
  rewrite B.
  eapply (choose_cases _ _ (fun k=> assess c (boundsAt ds w ps k)) j
    (fun b=>ok b = true -> ok (assess c (boundsAt ds w ps j)) = true));
    [apply implication_join| |auto|exact C].
  apply in_seq. unfold j; lia.
Qed.
Theorem tuple_modes ds d w c xs : ok (certifyTuples ds d) = true ->
  findDirection (tupleModes d) (direction w) = Some c ->
  covers closedTuple (Bounds (lower c) (upper c)) (runTuples ds d w xs).
Proof.
  intros C E. apply ok_require in C as [A B].
  destruct (wellFormed _ _) eqn:F; [|discriminate].
  apply find_some in E as [I D]. apply same_true in D.
  assert (H: ok (checkDirection ds (rules d) c) = true).
  { eapply (choose_cases _ _ (checkDirection ds (rules d)) c
      (fun b => ok b = true -> ok (checkDirection ds (rules d) c) = true));
      [apply implication_join|exact I|auto|exact B]. }
  unfold checkDirection in H. rewrite D in H.
  eapply pass; [|apply bounds_sound,A].
  apply length_checked. destruct w; exact H.
Qed.
Theorem tuple_sound ds d w xs :
  covers closedTuple (inferTuples ds d w) (runTuples ds d w xs).
Proof.
  unfold inferTuples. destruct (certifyTuples ds d) eqn:C; [|exact I].
  destruct (findDirection _ _) eqn:L; [|exact I]. apply (tuple_modes ds d w _ xs); auto.
  rewrite C; reflexivity.
Qed.
Print Assumptions tuple_erasure.
Print Assumptions tuple_sound.
Print Assumptions clause_sound.
Print Assumptions bounds_stable.

(* The length analysis never invents a count error. A missing numeric
   interface blocks that case. A disjoint interval provides a concrete
   counterexample using zeros, without revealing a hidden body. *)
Lemma bounds_form ds w ps n :
  boundsAt ds w ps n = Problem MissingMode \/
  exists l u, boundsAt ds w ps n = Bounds l u.
Proof.
  induction ps as [|p ps IH]; [right; exists 0,(Some 0); reflexivity|].
  change (plus (clauseBounds ds w p n) (boundsAt ds w ps n) = Problem MissingMode \/
    exists l u, plus (clauseBounds ds w p n) (boundsAt ds w ps n) = Bounds l u).
  assert (A : clauseBounds ds w p n = Problem MissingMode \/
              exists l u, clauseBounds ds w p n = Bounds l u).
  { unfold clauseBounds. destruct (fits _ _ _); [|right; exists 0,(Some 0); reflexivity].
    destruct (nth_error _ _) as [d|]; [|auto].
    destruct (findDirection _ _); [right; eexists; eexists; reflexivity|auto]. }
  destruct IH as [->|[l [u ->]]], A as [->|[m [v ->]]]; simpl; eauto.
Qed.
Theorem tuple_counterexample ds d :
  ok (certify ds) = true -> certifyTuples ds d = Problem CountViolation ->
  exists w c n,
    In c (tupleModes d) /\ directions c = direction w /\ n <= cutoff w (rules d) /\
    let size := length (runTuples ds d w (repeat 0 n)) in
    size < lower c \/ ~ within (upper c) size.
Proof.
  intros C T. unfold certifyTuples in T. destruct (certify ds) eqn:L; [|discriminate].
  cbn [require] in T. destruct (wellFormed _ _); [|discriminate].
  destruct (tupleModes d) as [|a ms]; [discriminate|].
  apply chosen_problem in T as [c [I E]]; [|discriminate].
  assert (A:exists w, directions c = direction w /\
                   checkLengths ds w (rules d) c = Problem CountViolation).
  { unfold checkDirection in E.
    destruct (directions c) as [|[|] [|[|] [|b rest]]]; try discriminate;
      [exists Forward|exists Backward]; auto. }
  destruct A as [w [W D]]. unfold checkLengths in D.
  apply chosen_problem in D as [n [N H]]; [|discriminate].
  apply in_seq in N. exists w,c,n. split;auto. split;auto. split;[lia|].
  pose proof (bounds_sound ds w (rules d) (repeat 0 n) ltac:(rewrite L; reflexivity)) as B.
  rewrite repeat_length in B. destruct (bounds_form ds w (rules d) n) as [J|[l [u J]]];
    rewrite J in H; [discriminate|]. rewrite J in B.
  destruct B as [F X].
  assert (R : accounts (Bounds l u) (runTuples ds d w (repeat 0 n))).
  { split; [eapply clean_normal; exact F|exact X]. }
  destruct (assessed_problem _ _ _ _ R H ltac:(discriminate) ltac:(discriminate))
    as [P|[_ P]]; auto.
  rewrite Forall_forall in F. exact (False_rect _ (F _ P)).
Qed.
Print Assumptions tuple_counterexample.
