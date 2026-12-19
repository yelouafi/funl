Require Export FirstOrderCore.
Import ListNotations.

(* Independently of typing, every answer extends its incoming bindings.
   A callee cannot overwrite a known slot or a caller's unrelated local. *)
Definition extends (s u:frame value) := forall i x, s i = Some x -> u i = Some x.
Definition preserves (s:frame value) (t:trace (frame value)) :=
  forall u, In (Answer u) t -> extends s u.
Lemma extensions s u v : extends s u -> extends u v -> extends s v.
Proof. unfold extends. eauto. Qed.
Lemma unchanged s : preserves s (ret s).
Proof. intros u [Q|[]]. inversion Q; subst. unfold extends; auto. Qed.
Lemma bind_preserves s t f : preserves s t ->
  (forall u, preserves u (f u)) -> preserves s (bind t f).
Proof.
  intros A B v V. apply in_flat_map in V as [[u| |] [I J]].
  - eapply extensions; [apply A,I|apply B,J].
  - destruct J as [H|[]]; discriminate.
  - destruct J as [H|[]]; discriminate.
Qed.
Lemma new_slot s i v : s i = None -> extends s (write s i v).
Proof.
  intros H j x J. unfold write. destruct (i =? j) eqn:E; auto.
  apply Nat.eqb_eq in E; congruence.
Qed.
Lemma set_preserves s i v : preserves s (setVar s i v).
Proof.
  unfold setVar. destruct (s i) eqn:E.
  - destruct (valueEq _ _); [apply unchanged|intros u []].
  - intros u [Q|[]]. inversion Q; subst. apply new_slot,E.
Qed.
Lemma save_extends s ids vs : extends s (save s ids vs).
Proof.
  revert s vs. induction ids as [|i ids IH]; intros s [|[v|] vs]; simpl;
    try (unfold extends;auto;fail); try apply IH.
  unfold fresh. destruct (s i) eqn:E; [apply IH|].
  eapply extensions; [apply new_slot,E|apply IH].
Qed.
Lemma saved_local (s:frame value) ids vs i : ~In i ids -> save s ids vs i = s i.
Proof.
  revert s vs. induction ids as [|j ids IH]; intros s [|[v|] vs] H;
    simpl; try reflexivity; rewrite IH by (intro I;apply H;now right); auto.
  destruct (fresh s j); [|reflexivity]. unfold write. destruct (j =? i) eqn:E; auto.
  apply Nat.eqb_eq in E. exfalso. apply H. now left.
Qed.
Ltac no_solution := intros ? [Hbad|[]]; discriminate.
Lemma perform_preserves a s : preserves s (perform a s).
Proof.
  destruct a; simpl; try apply set_preserves.
  - unfold equate. destruct (s x),(s y); try apply set_preserves; no_solution.
  - destruct (s x) as [[|]|],(s y) as [[|]|]; try apply set_preserves; no_solution.
  - destruct (s x) as [[k|]|]; try no_solution.
    destruct (Bool.eqb _ _); [apply unchanged|intros u []].
Qed.
Theorem run_preserves f lib g s : preserves s (run f lib g s).
Proof.
  revert s. induction g; intro s; cbn [run].
  - apply unchanged.
  - intros u [].
  - apply perform_preserves.
  - intros u U. apply in_app_or in U as [A|A]; [apply IHg1|apply IHg2]; exact A.
  - apply bind_preserves; auto.
  - apply bind_preserves.
    + unfold expose. destruct (s whole) as [[|[|a xs]]|].
      * no_solution.
      * intros u [].
      * apply bind_preserves; auto using set_preserves.
      * apply unchanged.
    + intro u. apply bind_preserves; auto. intro v.
      unfold build. destruct (v head) as [[|]|],(v tail) as [[|]|];
        try apply set_preserves;no_solution.
  - unfold invoke. destruct (select _ _ _) as [p|]; [|no_solution].
    destruct (separated s args); [|no_solution].
    intros u U. apply in_flat_map in U as [[r| |] [I J]];
      destruct J as [H|[]]; try discriminate.
    inversion H. apply save_extends.
Qed.
Theorem inputs_preserved lib g xs ys :
  In (Answer ys) (execute lib g xs) ->
  forall i v, nth_error xs i = Some (Some v) -> nth_error ys i = Some (Some v).
Proof.
  unfold execute. cbn [unfoldAt]. intro Y.
  apply in_flat_map in Y as [[s| |] [I J]]; [|destruct J as [J|[]]; discriminate..].
  unfold complete in J. destruct (existsb _ _) eqn:E; destruct J as [J|[]]; try discriminate.
  inversion J; subst. intros i v V. unfold load,params. rewrite nth_error_map.
  assert (i < length xs) by (apply nth_error_Some; congruence).
  rewrite (nth_error_nth' _ 0) by (rewrite seq_length;lia). rewrite seq_nth by lia. simpl. f_equal.
  apply (run_preserves _ _ _ _ _ I). unfold enter. eapply nth_error_nth; eauto.
Qed.
Print Assumptions run_preserves.
Print Assumptions inputs_preserved.
Print Assumptions saved_local.
