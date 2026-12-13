(* Feasibility is about the questions actually asked. Values of other
   questions in a total symbolic world need never be realized. *)
Require Import Core Relational CallPaths SharedWorlds.
From Coq Require Import List Bool.
Import ListNotations.

Definition worldOf t := concrete (input t) (implementation t).
Definition okAt e t := meets signature
  (evalIn (implementation t) [] e (Num (input t))).
Definition result e w := observePath (view w (program e)).

Fixpoint follows a (w v : world) : Prop :=
  match a with
  | Leaf _ => True
  | Ask q f => w q = v q /\ follows (f (w q)) w v
  end.
Lemma follows_refl a w : follows a w w.
Proof. induction a; simpl; auto. Qed.
Lemma follows_view a w v : follows a w v -> view w a = view v a.
Proof.
  induction a as [|q f IH]; simpl; auto.
  intros [E H]. rewrite <- E. now apply IH.
Qed.
Definition feasible a w := exists t, follows a w (worldOf t).
Definition possible a w := exists v, follows a w (restrict v).

(* Every real route is permitted by arithmetic. Other, impossible
   routes may remain. No assumption about unseen questions is needed. *)
Theorem feasible_possible a w : feasible a w -> possible a w.
Proof.
  intros [t H]. exists (worldOf t). induction a as [|q f IH]; simpl; auto.
  destruct H as [E H]. split; [unfold worldOf; now rewrite concrete_fixed|auto].
Qed.
Theorem refinement_spec a :
  proves (refinePlan a) = true <->
  forall w, possible a w -> observePath (view w a) = Some true.
Proof.
  rewrite proves_spec. split.
  - intros P w [v F]. rewrite (follows_view _ _ _ F), <- view_refine. auto.
  - intros P v. rewrite view_refine. apply P. exists v. apply follows_refl.
Qed.

Lemma covered_total e : covered e = true -> forall w, exists b, result e w = Some b.
Proof.
  intros C w. pose proof (proj1 (allPaths_spec resolved (program e) blank) C
    w (fun q b E => ltac:(discriminate))) as R.
  unfold result, resolved in *. destruct (observePath _) eqn:E; eauto; discriminate.
Qed.

(* Feasibility is the exact target for the raw plan. Coverage is needed
   only on the refined plan. A residual hole on an impossible raw route
   does not invalidate this specification. *)
Definition feasibleSafe e :=
  forall w, feasible (rawProgram e) w ->
    observePath (view w (rawProgram e)) = Some true.
Theorem feasible_exact e : covered e = true -> (feasibleSafe e <-> universal e).
Proof.
  intro C. split.
  - intros F call L [n|xs] X; [|contradiction].
    assert (H : feasible (rawProgram e) (concrete n call)).
    { exists (Trial n call L). apply follows_refl. }
    exact (proj1 (raw_concrete_result e n call true L (F _ H)) eq_refl).
  - intros U w [t H]. rewrite (follows_view _ _ _ H).
    destruct (covered_total _ C (worldOf t)) as [b B].
    pose proof (proj2 (concrete_result e _ _ _ (conforms t) B)
      (U _ (conforms t) (Num (input t)) I)) as E.
    unfold result, program, worldOf in *. now rewrite concrete_refine, E in B.
Qed.

(* The review's equal-run result needs only coverage, even for bodies
   outside the syntactic laws of PathLaws. *)
Definition sameOpenRuns e f := forall call n, legal call ->
  evalIn call [] e (Num n) = evalIn call [] f (Num n).
Theorem covered_same_witness trials e f :
  covered e = true -> covered f = true -> sameOpenRuns e f ->
  witness trials (program e) = witness trials (program f).
Proof.
  intros A B R. assert (F : forall t, fails (program e) t = fails (program f) t).
  { intro t.
    destruct (fails (program e) t) eqn:X, (fails (program f) t) eqn:Y; auto.
    - apply (covered_fails f t B) in Y. rewrite <- (R _ _ (conforms t)) in Y.
      apply (covered_fails e t A) in Y. congruence.
    - apply (covered_fails e t A) in X. rewrite (R _ _ (conforms t)) in X.
      apply (covered_fails f t B) in X. congruence. }
  unfold witness. induction trials; simpl; auto. now rewrite F, IHtrials.
Qed.
Theorem covered_refutation_coherent trials e f :
  covered e = true -> covered f = true -> sameOpenRuns e f ->
  decideWith trials e = Some false -> decideWith trials f = Some false.
Proof.
  intros A B R D.
  assert (N : ~ universal f).
  { intro U. assert (Ue : universal e).
    { intros call L [n|xs] X; [|contradiction]. rewrite (R call n L). exact (U call L (Num n) I). }
    pose proof (proj2 (decision_exact _ _ _ D) Ue). discriminate. }
  unfold decideWith, decidePlan in *.
  destruct (proves (program f)) eqn:P.
  - exfalso. apply N. apply (decision_open trials). unfold decideWith, decidePlan. now rewrite P.
  - rewrite <- (covered_same_witness trials e f A B R).
    destruct (proves (program e)); [discriminate|].
    destruct (witness trials (program e)); [reflexivity|discriminate].
Qed.

(* ---- 1. Suites: definite answers never flip. ---- *)
Theorem suites_agree s t e a b :
  decideWith s e = Some a -> decideWith t e = Some b -> a = b.
Proof.
  intros A B. apply Bool.eq_true_iff_eq.
  rewrite (decision_exact _ _ _ A), (decision_exact _ _ _ B). reflexivity.
Qed.


Theorem feasible_coherent e f : covered e = true -> covered f = true ->
  sameOpenRuns e f -> (feasibleSafe e <-> feasibleSafe f).
Proof.
  intros E F R. rewrite (feasible_exact e E), (feasible_exact f F).
  split; intros U call L [n|xs] X; try contradiction.
  - rewrite <- R by exact L. exact (U _ L (Num n) I).
  - rewrite R by exact L. exact (U _ L (Num n) I).
Qed.

(* Extract a counter-world constructively. No excluded middle on calls. *)
Lemma rejecting_world test a : forall m, allPaths test m a = false ->
  exists w, agrees m w /\ test (view w a) = false.
Proof.
  unfold allPaths. induction a as [p|q f IH]; intros m F; cbn [explore] in F.
  - exists (fun j => match m j with Some b => b | None => false end).
    split; [intros j b E; now rewrite E|exact F].
  - destruct (m q) as [b|] eqn:E.
    + destruct (IH b m F) as [w [A W]]. exists w. split; auto.
      cbn [view]. now rewrite (A q b E).
    + assert (H : exists b, explore test andb (remember m q b) (f b) = false).
      { apply andb_false_iff in F. destruct F; [exists true|exists false]; auto. }
      destruct H as [b B]. destruct (IH b _ B) as [w [A W]].
      apply remember_spec in A as [A V]; auto.
      exists w. split; auto. cbn [view]. now rewrite V.
Qed.


(* The general boundary includes holes. With coverage, the symbolic
   obstruction must be a bad path and all tested runs must be safe. *)
Theorem unknown_spec e trials :
  decideWith trials e = None <->
  (exists w, result e w <> Some true) /\
  (forall t, In t trials -> fails (program e) t = false).
Proof.
  unfold decideWith, decidePlan, witness. split.
  - destruct (proves _) eqn:P; [discriminate|].
    destruct (find _ _) eqn:F; [discriminate|]. intros _. split.
    + destruct (rejecting_world _ _ _ P) as [w [_ W]].
      exists w. unfold result, approved in *. intro E. rewrite E in W. discriminate.
    + exact (find_none _ _ F).
  - intros [[w W] A]. destruct (proves _) eqn:P.
    + apply proves_spec with (w:=w) in P. contradiction.
    + destruct (find _ _) as [t|] eqn:F; auto.
      apply find_some in F as [I H]. now rewrite (A _ I) in H.
Qed.
Theorem covered_unknown e trials : covered e = true ->
  (decideWith trials e = None <->
    (exists w, result e w = Some false) /\ (forall t, In t trials -> okAt e t)).
Proof.
  intro C. rewrite unknown_spec. split.
  - intros [[w W] A]. split.
    + exists w. destruct (covered_total _ C w) as [[|] B]; congruence.
    + intros t I. apply (covered_fails _ _ C). exact (A t I).
  - intros [[w W] A]. split.
    + exists w. congruence.
    + intros t I. apply (covered_fails _ _ C). exact (A t I).
Qed.

(* Stronger than a world unrealizable as a total function: no legal
   input and call even produce the same bad leaf. *)
Corollary safe_unknown e trials : covered e = true -> universal e ->
  decideWith trials e = None ->
  exists w, result e w = Some false /\
    forall t, view w (program e) <> view (worldOf t) (program e).
Proof.
  intros C U D. apply (covered_unknown _ _ C) in D as [[w W] A].
  exists w. split; auto. intros t E. unfold result in W. rewrite E in W.
  pose proof (proj2 (concrete_result e _ _ _ (conforms t) W)
    (U _ (conforms t) (Num (input t)) I)). discriminate.
Qed.


Corollary missed_trial e trials t : covered e = true -> decideWith trials e = None ->
  ~ okAt e t -> ~ In t trials.
Proof.
  intros C D F I. apply (covered_unknown _ _ C) in D as [_ A]. exact (F (A t I)).
Qed.

Print Assumptions feasible_possible.
Print Assumptions refinement_spec.
Print Assumptions feasible_exact.
Print Assumptions feasible_coherent.
Print Assumptions covered_same_witness.
Print Assumptions covered_refutation_coherent.
Print Assumptions suites_agree.
Print Assumptions unknown_spec.
Print Assumptions covered_unknown.
Print Assumptions safe_unknown.
Print Assumptions missed_trial.

(* The checker's original guarantees are monotone under the
   refinement. Even the first counterexample in a suite is preserved. *)
Lemma allPaths_refine test a :
  allPaths test blank a = true -> allPaths test blank (refinePlan a) = true.
Proof.
  rewrite !allPaths_spec. intros H w _. rewrite view_refine.
  apply H. intros q b E. discriminate.
Qed.
Theorem witness_refine trials a :
  witness trials (refinePlan a) = witness trials a.
Proof.
  unfold witness. induction trials as [|t ts IH]; simpl; auto.
  assert (E : fails (refinePlan a) t = fails a t).
  { unfold fails. now rewrite concrete_refine. }
  now rewrite E, IH.
Qed.
Theorem preserves_decisions trials e b :
  decidePlan trials (rawProgram e) = Some b -> decideWith trials e = Some b.
Proof.
  unfold decidePlan at 1. destruct (proves (rawProgram e)) eqn:P.
  - intros <-. unfold decideWith, decidePlan, program, proves.
    now rewrite (allPaths_refine _ _ P).
  - destruct (witness trials (rawProgram e)) eqn:F; [|discriminate].
    intros <-. assert (W : witness trials (program e) = Some t).
    { unfold program. now rewrite witness_refine. }
    unfold decideWith, decidePlan. rewrite W.
    destruct (proves (program e)) eqn:T; [|reflexivity].
    exfalso. destruct (replay _ _ _ W) as [_ [L H]]. apply H.
    assert (D : decideWith trials e = Some true).
    { unfold decideWith, decidePlan. now rewrite T. }
    exact (decision_open _ _ D _ L (Num (input t)) I).
Qed.

(* An unresolved observation is exactly a hole before a second answer.
   After two answers the optional contract has already failed. *)
Theorem uncovered_spec e :
  covered e = false <->
  exists w, let p := view w (program e) in p = Hole \/ exists v, p = Emit v Hole.
Proof.
  split.
  - intro C. destruct (rejecting_world _ _ _ C) as [w [_ H]].
    exists w. unfold resolved, observePath in H.
    destruct (view w (program e)) as [| | | |v [| | | |u r]];
      simpl in *; try discriminate; eauto.
  - intros [w H]. destruct (covered e) eqn:C; [|reflexivity].
    destruct (covered_total _ C w) as [b B]. unfold result in B.
    cbn zeta in H. destruct H as [E | [v E]]; rewrite E in B; discriminate.
Qed.

Print Assumptions allPaths_refine.
Print Assumptions witness_refine.
Print Assumptions preserves_decisions.
Print Assumptions uncovered_spec.

(* When a covered program is safe but undecided, exhibit the precise
   gap between the two route predicates on the original plan. *)
Theorem feasibility_gap trials e :
  covered e = true -> universal e ->
  (decideWith trials e = None <->
   exists w, possible (rawProgram e) w /\ ~ feasible (rawProgram e) w /\
     observePath (view w (rawProgram e)) = Some false).
Proof.
  intros C U. rewrite (covered_unknown _ _ C). split.
  - intros [[w B] _]. unfold result, program in B. rewrite view_refine in B.
    exists (restrict w). split; [exists w; apply follows_refl|]. split; auto.
    intro F. pose proof (proj2 (feasible_exact e C) U _ F). congruence.
  - intros [w [[v F] [_ B]]]. split.
    + exists v. unfold result, program. now rewrite view_refine, <- (follows_view _ _ _ F).
    + intros t _. exact (U _ (conforms t) (Num (input t)) I).
Qed.
Print Assumptions feasibility_gap.
