(* Two facts about runs: an answer carries the arguments it was given, and
   a larger unfolding budget changes nothing for an approved relation. *)
Require Export FirstOrderDepth RuleSound.
Import ListNotations.

(* Holds for every rule, approved or not. *)
Definition grows (u:frame value) (t:trace (state value)) :=
  forall st, In (Answer st) t -> extends u (fst st).
Lemma bind_answers {X Y} (t:trace X) (f:X -> trace Y) y :
  In (Answer y) (bind t f) -> exists x, In (Answer x) t /\ In (Answer y) (f x).
Proof.
  intro H. apply in_flat_map in H as [[x| |] [A B]]; [eauto|destruct B as [B|[]]; discriminate..].
Qed.
Lemma enact_preserves e u : preserves u (enact e u).
Proof.
  destruct e; simpl; try apply set_preserves.
  - unfold equate. destruct (u x),(u y); try apply set_preserves; no_solution.
  - destruct (u whole) as [[|[|a xs]]|]; try (intros ? []).
    + apply bind_preserves; intros; apply set_preserves.
    + destruct (u head) as [[|]|],(u tail) as [[|]|]; try apply set_preserves; no_solution.
  - destruct (u x) as [[|]|],(u y) as [[|]|]; try apply set_preserves; no_solution.
  - destruct (u x) as [[k|]|]; try no_solution.
    destruct (Bool.eqb _ _); [apply unchanged|intros ? []].
Qed.
Lemma settle_grows fuel : forall u es, grows u (settle fuel u es).
Proof.
  induction fuel as [|k IH]; intros u es st; cbn [settle];
    [intros [E|[]]; inversion E; unfold extends; auto|].
  destruct (pick u es) as [[e rest]|]; [|intros [E|[]]; inversion E; unfold extends; auto].
  intro H. apply bind_answers in H as [v [A B]].
  eapply extensions; [apply (enact_preserves _ _ _ A)|apply (IH _ _ _ B)].
Qed.
Lemma solve_grows f lib g : forall u es, grows u (solve f lib g (u,es)).
Proof.
  induction g; intros u es st; cbn [solve].
  - intros [E|[]]; inversion E; unfold extends; auto.
  - intros [].
  - apply settle_grows.
  - intro H. apply in_app_or in H as [H|H]; [eapply IHg1|eapply IHg2]; eauto.
  - intro H. apply bind_answers in H as [[v fs] [A B]].
    eapply extensions; [apply (IHg1 _ _ _ A)|apply (IHg2 _ _ _ B)].
  - unfold ask. destruct (select _ _ _) as [p|]; [|intros [E|[]]; discriminate].
    destruct (separated u args); [|intros [E|[]]; discriminate].
    intro H. apply bind_answers in H as [r [_ B]].
    eapply extensions; [apply save_extends|apply (settle_grows _ _ _ _ B)].
Qed.
Theorem arguments_kept lib g xs ys : In (Answer ys) (answer lib g xs) ->
  forall i v, nth_error xs i = Some (Some v) -> nth_error ys i = Some (Some v).
Proof.
  unfold answer. cbn [attempt]. intro Y. apply bind_answers in Y as [[u es] [I J]].
  unfold leave,complete in J. simpl in J.
  destruct es; [|destruct J as [J|[]]; discriminate].
  destruct (existsb _ _); destruct J as [J|[]]; try discriminate. inversion J; subst.
  intros i v V. assert (i < length xs) by (apply nth_error_Some; congruence).
  unfold load,params. rewrite nth_error_map,(nth_error_nth' _ 0) by (rewrite seq_length; lia).
  rewrite seq_nth by lia. simpl. f_equal. apply (solve_grows _ _ _ _ _ _ I).
  unfold enter. eapply nth_error_nth; eauto.
Qed.

Lemma stable_refl {X} (t:trace X) : stable t t.
Proof. intro; reflexivity. Qed.
Lemma solve_stable (f g:proc) lib e : (forall q, stable (f q) (g q)) ->
  forall st, stable (solve f lib e st) (solve g lib e st).
Proof.
  intros K. induction e; intros [u es]; cbn [solve]; try apply stable_refl.
  - apply choice_stable; auto.
  - apply bind_stable; auto.
  - unfold ask. destruct who; [|apply stable_refl]. cbn [select].
    destruct (separated u args); [|apply stable_refl].
    apply bind_stable; [apply K|intro; apply stable_refl].
Qed.
Lemma deeper lib g k j : k <= j -> forall q, stable (attempt lib g k q) (attempt lib g j q).
Proof.
  revert j. induction k as [|k IH]; intros [|j] B q; try lia; try apply stable_refl.
  - intros H. exfalso. apply H. now left.
  - cbn [attempt]. apply bind_stable; [apply solve_stable,IH; lia|intro; apply stable_refl].
Qed.
Theorem budget_irrelevant ms fs lib g m xs k :
  Forall2 implements fs lib -> forallb (keeps ms fs g) ms = true ->
  In m ms -> accepts m xs -> rankOf m xs < k -> attempt lib g k xs = answer lib g xs.
Proof.
  intros L C I A B. unfold answer.
  assert (N : forall j, rankOf m xs < j -> ~In Limit (attempt lib g j xs)).
  { intros j J H. destruct (attempt_sound _ _ _ _ _ L C m xs I A J) as [T _].
    destruct (T _ H) as [r [E _]]. discriminate. }
  destruct (le_dec k (S (biggest xs))) as [D|D].
  - apply deeper; auto.
  - symmetry. apply deeper; [lia|apply N]. pose proof (enough m xs). lia.
Qed.
Print Assumptions arguments_kept.
Print Assumptions budget_irrelevant.
