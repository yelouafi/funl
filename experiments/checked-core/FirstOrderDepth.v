Require Export FirstOrderSound.
Import ListNotations.

(* A completed finite trace cannot change when given more unfoldings.
   No determinism or single-answer assumption on earlier calls. *)
Definition stable {X} (xs ys:trace X) := ~ In Limit xs -> xs = ys.
Lemma choice_stable {X} (a b c d:trace X) :
  stable a b -> stable c d -> stable (a++c) (b++d).
Proof.
  unfold stable. intros A B H. rewrite in_app_iff in H.
  rewrite A,B; tauto.
Qed.
Lemma bind_stable {X Y} (xs ys:trace X) (f g:X -> trace Y) :
  stable xs ys -> (forall x, stable (f x) (g x)) ->
  stable (bind xs f) (bind ys g).
Proof.
  intros H K L. assert (E:xs = ys).
  { apply H. intro I. apply L. apply in_flat_map. exists Limit.
    split; [exact I|now left]. }
  subst ys. clear H. revert L. induction xs as [|[a| |] xs IH];
    [reflexivity| | |]; apply choice_stable; try exact IH; try (intro; reflexivity). apply K.
Qed.
Lemma run_stable (f g:proc) lib e :
  (forall q, stable (f q) (g q)) ->
  forall s, stable (run f lib e s) (run g lib e s).
Proof.
  intros K. induction e; intros s; cbn [run]; try (intro; reflexivity).
  - apply choice_stable; auto.
  - apply bind_stable; auto.
  - apply bind_stable; [intro; reflexivity|].
    intro. apply bind_stable; [apply IHe|intros ? ?; reflexivity].
  - destruct who; [|intro;reflexivity]. unfold invoke; cbn [select].
    destruct (separated s args); [|intro; reflexivity].
    apply bind_stable; [apply K|intros ? ?; reflexivity].
Qed.
Lemma more_depth lib g k j : k <= j ->
  forall q, stable (unfoldAt lib g k q) (unfoldAt lib g j q).
Proof.
  revert j. induction k as [|k IH]; intros [|j] B q; try lia.
  - intro; reflexivity.
  - intros H. exfalso. apply H. now left.
  - cbn [unfoldAt]. apply bind_stable; [apply run_stable,IH;lia|intros ? ?; reflexivity].
Qed.
Theorem depth_independent ms fs lib g m xs k :
  Forall2 implements fs lib ->
  forallb (checkMode ms fs g) ms = true ->
  In m ms -> accepts m xs -> rankOf m xs < k ->
  unfoldAt lib g k xs = execute lib g xs.
Proof.
  intros L C I A B. unfold execute.
  assert (N : forall j, rankOf m xs < j -> ~In Limit (unfoldAt lib g j xs)).
  { intros j J H. destruct (unfolding_sound _ _ _ _ _ L C m xs I A J _ H) as [r [E _]].
    discriminate. }
  destruct (le_dec k (S (largest xs))) as [D|D].
  - apply more_depth; auto.
  - symmetry. apply more_depth; [lia|apply N]. pose proof (rank_bound m xs). lia.
Qed.
Print Assumptions depth_independent.
