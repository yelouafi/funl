(* A pair of fully specified tuples can be tested from either side.
   If each prefix relation offers both directions and the all-input
   test, the two traversals count the same occurrences of that pair. *)
Require Export TuplePatterns.
Import ListNotations.

Definition ground := map (@Some nat).
Definition heads w p xs := ground (firstn (sourceWidth w p) xs).
Definition tails w p xs := skipn (sourceWidth w p) (xs:list nat).
Definition other w := match w with Forward => Backward | Backward => Forward end.
Definition arrange w (a b:frame) :=
  match w with Forward => a++b | Backward => b++a end.
Definition joined w p xs ys := arrange w (heads w p xs) (heads (other w) p ys).
Definition aligns w p xs ys :=
  fits w p (length xs) && fits (other w) p (length ys) &&
  if list_eq_dec Nat.eq_dec (tails w p xs) (tails (other w) p ys) then true else false.
Definition hits ys t := length (filter (matches (ground ys)) t).

Lemma matches_full s r : full s = true -> full r = true ->
  (matches s (Give r) = true <-> r = s).
Proof.
  revert s. induction r as [|[a|] r IH]; intros [|[b|] s] S R;
    try discriminate; try (simpl; intuition discriminate).
  change (match overlay (Some a::r) (Some b::s) with
          | Some _ => true | None => false end = true <-> Some a::r = Some b::s).
  cbn [overlay compatible]. destruct (a =? b) eqn:E.
  - apply Nat.eqb_eq in E. subst b. specialize (IH s S R).
    unfold matches in IH. destruct (overlay r s); simpl in *; intuition try congruence.
    apply H0. congruence.
  - apply Nat.eqb_neq in E. intuition congruence.
Qed.
Lemma ground_inj xs ys : ground xs = ground ys -> xs = ys.
Proof.
  revert ys. induction xs; intros [|b ys] E; try discriminate; auto.
  inversion E. f_equal; auto.
Qed.
Lemma known_extension s r : full s = true -> extends s r -> s = r.
Proof.
  intros F E. induction E as [|[x|] y s r K E IH]; [auto| |discriminate].
  destruct K as [K|K]; [discriminate|]. f_equal; auto.
Qed.
Lemma split_known A (u v:list A) n : length u = n ->
  firstn n (u++v) = u /\ skipn n (u++v) = v.
Proof.
  intros <-. induction u; simpl; auto. destruct IHu as [I J]. now rewrite I,J.
Qed.
Lemma extends_length s r : extends s r -> length r = length s.
Proof. intro E. induction E; simpl; congruence. Qed.
Lemma parts w p xs r :
  fits w p (length xs) = true -> complete (inputFrame w p xs) r ->
  r = arrange w (heads w p xs) (outputPrefix w p r).
Proof.
  intros F [E R]. apply fits_min in F.
  destruct w; unfold inputFrame in E; cbn [outputPrefix arrange];
    apply Forall2_app_inv_l in E as [a [b [A [B ->]]]].
  - apply known_extension in A; [|apply full_known]. subst a.
    unfold heads,ground. rewrite (proj2 (split_known _ _ _ (leftWidth p)
      ltac:(rewrite map_length,firstn_length,Nat.min_l by exact F;reflexivity))). reflexivity.
  - apply known_extension in B; [|apply full_known]. subst b.
    assert (H:length a = leftWidth p).
    { rewrite <- (repeat_length (@None nat) (leftWidth p)).
      apply extends_length,A. }
    rewrite (proj1 (split_known _ _ _ _ H)). reflexivity.
Qed.
Lemma aligned_output w p xs ys r :
  fits w p (length xs) = true -> complete (inputFrame w p xs) r ->
  (produce w p xs (Give r) = Give (ground ys) <->
    aligns w p xs ys = true /\ r = joined w p xs ys).
Proof.
  intros F C. pose proof (complete_prefix w p xs r F C) as L.
  pose proof (parts w p xs r F C) as P.
  change (produce w p xs (Give r)) with (Give (outputPrefix w p r ++ ground (tails w p xs))).
  unfold aligns,joined. rewrite F. cbn [andb].
  assert (W : sourceWidth (other w) p = targetWidth w p) by (destruct w; auto).
  split.
  - intros E. injection E as E.
    destruct (split_known _ _ (ground (tails w p xs)) _ L) as [A B].
    unfold ground in A,B,E. unfold cell in A,B,E. rewrite E in A,B. rewrite firstn_map in A. rewrite skipn_map in B.
    apply ground_inj in B.
    assert (T: tails w p xs = tails (other w) p ys).
    { unfold tails. rewrite W. symmetry. exact B. }
    split.
    + destruct (list_eq_dec Nat.eq_dec _ _); [|contradiction].
      rewrite andb_true_r. pose proof (fits_min _ _ _ F) as M.
      assert (U : targetWidth w p <= length ys).
      { apply (f_equal (@length cell)) in E.
        unfold cell in L. rewrite app_length,!map_length in E. unfold cell in E. lia. }
      unfold fits. rewrite W. destruct (endingAt p) eqn:D; [|apply Nat.leb_le;lia].
      apply Nat.eqb_eq. unfold tails in T. rewrite W in T.
      apply (f_equal (@length nat)) in T. rewrite !skipn_length in T.
      assert (G: fits w p (length xs) = true) by assumption.
      unfold fits in G. rewrite D in G. apply Nat.eqb_eq in G. lia.
    + unfold heads,ground. rewrite W,A. exact P.
  - intros [A E]. apply andb_true_iff in A as [_ A].
    destruct (list_eq_dec Nat.eq_dec _ _) as [T|T]; [|discriminate].
    assert (B:outputPrefix w p r = heads (other w) p ys).
    { rewrite P in E at 1. destruct w; cbn [arrange] in E;
        [apply app_inv_head in E|apply app_inv_tail in E]; exact E. }
    rewrite B,T. unfold heads,tails,ground. rewrite <- map_app, firstn_skipn. reflexivity.
Qed.

Lemma joined_full w p xs ys : full (joined w p xs ys) = true.
Proof.
  unfold joined,heads,ground,full. destruct w; cbn [arrange]; rewrite forallb_app;
    apply andb_true_iff; split; apply full_known.
Qed.
Lemma produced_matches w p xs ys r :
  fits w p (length xs) = true -> complete (inputFrame w p xs) r ->
  matches (ground ys) (produce w p xs (Give r)) =
    (aligns w p xs ys && matches (joined w p xs ys) (Give r)).
Proof.
  intros F C. apply eq_true_iff_eq. rewrite andb_true_iff.
  rewrite (matches_full _ _ (joined_full w p xs ys) (proj2 C)).
  assert (H: full (outputPrefix w p r ++ ground (tails w p xs)) = true).
  { unfold full. rewrite forallb_app. apply andb_true_iff. split;
    [apply full_prefix; apply C|apply full_known]. }
  rewrite <- (aligned_output _ _ _ _ _ F C).
  change (produce _ _ _ _) with (Give (outputPrefix w p r ++ ground (tails w p xs))).
  rewrite (matches_full _ _ (full_known ys) H). split; intros A; [now rewrite A|now inversion A].
Qed.
Lemma projected_hits w p xs ys t :
  fits w p (length xs) = true ->
  Forall (clean (complete (inputFrame w p xs))) t ->
  hits ys (map (produce w p xs) t) =
    if aligns w p xs ys then length (filter (matches (joined w p xs ys)) t) else 0.
Proof.
  intros F T. induction T as [|[r|e] t H T IH]; [destruct (aligns _ _ _ _);auto| |contradiction].
  unfold hits in *. cbn [map filter].
  rewrite (produced_matches w p xs ys r F H).
  destruct (aligns w p xs ys), (matches (joined w p xs ys) (Give r)); simpl; congruence.
Qed.

Lemma indexed_agreement ds i d s b c k :
  ok (certify ds) = true -> nth_error ds i = Some d ->
  lookup (modes d) s = Some c -> lookup (modes d) b = Some k -> extends s b ->
  program ds i b = filter (matches b) (program ds i s).
Proof.
  revert i. induction ds as [|a ds IH]; intros [|i] C N L R E; try discriminate.
  - inversion N; subst. eapply mode_agreement; eauto.
  - apply IH; auto. apply ok_require in C. apply C.
Qed.
Definition testMode p := repeat true (leftWidth p) ++ repeat true (rightWidth p).
Definition supports ms dirs :=
  match findDirection ms dirs with Some _ => true | _ => false end.
Definition linked ds p :=
  match nth_error ds (relation p) with
  | Some d => let ms := modes d in
      supports ms (prefixMode Forward p) && supports ms (prefixMode Backward p)
        && supports ms (testMode p)
  | None => false end.
Lemma joined_entry w p xs ys :
  fits w p (length xs) = true -> fits (other w) p (length ys) = true ->
  mode (joined w p xs ys) = testMode p /\ extends (inputFrame w p xs) (joined w p xs ys).
Proof.
  intros F B. apply fits_min in F,B.
  assert (A:forall n zs, n <= length zs ->
    extends (repeat None n) (ground (firstn n zs))).
  { intros n. induction n; intros [|a zs] N; simpl in *; try lia; constructor;
      [left;auto|apply IHn;lia]. }
  unfold joined,heads,inputFrame,testMode,ground.
  destruct w; cbn [arrange]; split.
  all: try (unfold mode; rewrite map_app; fold mode; rewrite !mode_known, !firstn_length,
      (Nat.min_l _ _ F), (Nat.min_l _ _ B); reflexivity).
  all: apply Forall2_app; first [apply ex_id|apply A,B].
Qed.


(* A mismatch in either length or in the shared tail removes the row.
   Otherwise membership reduces to one all-input numeric call. *)
Lemma clause_hits ds w p xs ys : ok (certify ds) = true -> linked ds p = true ->
  hits ys (runClause ds w p xs) =
    if aligns w p xs ys then length (program ds (relation p) (joined w p xs ys)) else 0.
Proof.
  intros C L. unfold runClause. destruct (fits w p (length xs)) eqn:F.
  2: { unfold aligns. rewrite F. reflexivity. }
  unfold linked in L. destruct (nth_error ds (relation p)) as [d|] eqn:N; [|discriminate].
  apply andb_true_iff in L as [A T]. apply andb_true_iff in A as [P Q].
  assert (D:supports (modes d) (prefixMode w p) = true) by (destruct w;auto).
  unfold supports in D,T.
  destruct (findDirection _ (prefixMode w p)) as [c|] eqn:M; [|discriminate].
  assert (E: lookup (modes d) (inputFrame w p xs) = Some c).
  { unfold lookup. rewrite entry_mode by exact F. exact M. }
  rewrite (projected_hits _ _ _ _ _ F (proj1 (indexed_modes ds _ _ C N _ _ E))).
  destruct (aligns _ _ _ _) eqn:G; [|reflexivity].
  unfold aligns in G. apply andb_true_iff in G as [B _].
  apply andb_true_iff in B as [_ B]. destruct (joined_entry _ _ _ _ F B) as [J X].
  destruct (findDirection _ (testMode p)) as [k|] eqn:K; [|discriminate].
  f_equal. symmetry. apply (indexed_agreement _ _ _ _ _ _ k C N E); auto.
  unfold lookup. rewrite J. exact K.
Qed.
Theorem tuple_agreement ds d xs ys :
  ok (certify ds) = true -> forallb (linked ds) (rules d) = true ->
  hits ys (runTuples ds d Forward xs) = hits xs (runTuples ds d Backward ys).
Proof.
  intros C. unfold runTuples. induction (rules d) as [|p ps IH]; [reflexivity|].
  intros A. apply andb_true_iff in A as [L R].
  cbn [flat_map]. unfold hits. rewrite !filter_app, !app_length. f_equal; [|apply IH,R].
  change (hits ys (runClause ds Forward p xs) = hits xs (runClause ds Backward p ys)).
  rewrite (clause_hits _ _ _ _ _ C L), (clause_hits _ _ _ _ _ C L).
  unfold aligns. cbn [other]. rewrite (andb_comm (fits Forward p (length xs))).
  destruct (list_eq_dec Nat.eq_dec (tails Forward p xs) (tails Backward p ys)),
    (list_eq_dec Nat.eq_dec (tails Backward p ys) (tails Forward p xs));
    try congruence; reflexivity.
Qed.
Print Assumptions tuple_agreement.
