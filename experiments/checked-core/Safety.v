(* One question about a numeric body. Does it meet the result contract
   for every legal implementation of Self? Keep a refutation separate from
   a lack of proof. A refutation need not describe the closed program. *)
Require Import Core Erasure Termination ShapeCounts Relational Symbolic.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

Definition legalFor q (call : value -> trace) :=
  forall x, has Number x -> meets q (call x).
Definition obligation q e :=
  forall call, legalFor q call -> forall x, has Number x -> meets q (evalIn call [] e x).
Definition counter q e :=
  exists call n, legalFor q call /\ ~ meets q (evalIn call [] e (Num n)).
Definition evidence q e (r : option bool) :=
  match r with
  | Some true => obligation q e
  | Some false => counter q e
  | None => True
  end.
Lemma counter_fails q e : counter q e -> ~ obligation q e.
Proof. intros [c [n [L F]]] U. exact (F (U c L (Num n) I)). Qed.

(* The old open guarantee holds at any interface, including fixed arguments. *)
Theorem acceptsIn_open d q ctx fixed e :
  Forall2 has ctx fixed -> acceptsIn d q ctx e = true ->
  forall call, (forall x, has d x -> meets q (call x)) ->
  forall x, has d x -> meets q (evalIn call fixed e x).
Proof.
  intros V A call L x X. unfold acceptsIn in A.
  apply andb_true_iff in A as [_ A].
  destruct (inferIn d q ctx e d) as [[u c]|] eqn:E; try discriminate.
  unfold meets. apply (widen u (fst q) c (snd q)); [destruct q; exact A|].
  exact (infer_sound d q call L e ctx fixed d u c x V E X).
Qed.

Fixpoint terminal s :=
  match s with Cut => false | Give _ r => terminal r | _ => true end.
Lemma terminal_spec s : terminal s = true <-> finished s.
Proof. induction s; simpl; intuition discriminate. Qed.
Definition inspectPrefix q s :=
  if terminal s then Some (satisfies q (observe s)) else None.

(* All arms must succeed, one bad input suffices for a counterexample. *)
Fixpoint throughInputs (test : nat -> option bool) n :=
  match n with
  | 0 => test 0
  | S k => Relational.combine (test n) (throughInputs test k)
  end.
Definition sweep q e := throughInputs (fun n => inspectPrefix q (prefix e n)) (budget e).

Lemma through_true test b : throughInputs test b = Some true <->
  forall n, n <= b -> test n = Some true.
Proof.
  induction b as [|b IH]; simpl.
  - split; [intros E n D; now replace n with 0 by lia|intro H; apply H; lia].
  - rewrite combine_true, IH. split.
    + intros [A B] n D. destruct (Nat.eq_dec n (S b)); [now subst|apply B; lia].
    + intros H. split; [apply H; lia|intros; apply H; lia].
Qed.
Lemma through_false test b : throughInputs test b = Some false <->
  exists n, n <= b /\ test n = Some false.
Proof.
  induction b as [|b IH]; simpl.
  - split; [intro E; exists 0; auto|intros [n [D E]]; now replace n with 0 in E by lia].
  - rewrite combine_false, IH. split.
    + intros [A|[n [D E]]]; [exists (S b)|exists n]; auto.
    + intros [n [D E]]. destruct (Nat.eq_dec n (S b)); [now left; subst|].
      right. exists n. split; [lia|assumption].
Qed.

Lemma prefix_same q d s t : same d s t -> inspectPrefix q s = inspectPrefix q t.
Proof.
  intro H. unfold inspectPrefix.
  assert (E : terminal s = terminal t).
  { apply Bool.eq_true_iff_eq. rewrite !terminal_spec. now apply (terminal_same d). }
  rewrite E. destruct (terminal t); [f_equal|reflexivity].
  apply Bool.eq_true_iff_eq. rewrite !satisfies_spec. now apply (same_contract d).
Qed.
Lemma sweep_true q e : sweep q e = Some true <->
  forall n, complete (prefix e n) /\ meets q (prefix e n).
Proof.
  unfold sweep. rewrite through_true. split.
  - intros H n. specialize (H (representativeInput e n) (Nat.le_min_r _ _)).
    rewrite (prefix_same _ _ _ _ (representatives e n)) in H.
    unfold inspectPrefix in H. destruct (terminal _) eqn:E; try discriminate.
    apply satisfies_spec. now injection H.
  - intros H n _. unfold inspectPrefix.
    assert (T : terminal (prefix e n) = true).
    { apply terminal_spec. destruct (H n) as [C _]. clear H.
      induction (prefix e n); simpl in *; auto. }
    rewrite T. f_equal. apply satisfies_spec. apply H.
Qed.
Lemma stop_legal q : legalFor q stop.
Proof. intros x X. apply cut_good. Qed.
Lemma sweep_evidence q e : evidence q e (sweep q e).
Proof.
  destruct (sweep q e) as [[|]|] eqn:E; [| |exact I].
  - intros call L [n|xs] T; [|contradiction]. rewrite sweep_true in E.
    destruct (E n) as [C M]. rewrite <- (complete_final _ _ C
      (eval_mono e stop call (fun _ => fill _) [] (Num n))). exact M.
  - unfold sweep in E. rewrite through_false in E. destruct E as [n [_ N]].
    exists stop,n. split; [apply stop_legal|].
    unfold inspectPrefix in N. destruct (terminal _) eqn:F; try discriminate.
    apply terminal_spec in F. change (~ meets q (prefix e n)). intro M.
    assert (Y : satisfies q (observe (prefix e n)) = true).
    { apply satisfies_spec. split; [eapply safe_finished; [exact (proj1 M)|exact F]|exact M]. }
    congruence.
Qed.

Lemma sweep_unknown q e : sweep q e = None ->
  exists n, n <= budget e /\ terminal (prefix e n) = false.
Proof.
  unfold sweep. generalize (budget e). intro b.
  induction b as [|b IH]; simpl.
  - unfold inspectPrefix. destruct (terminal (prefix e 0)) eqn:E; try discriminate.
    exists 0. auto.
  - unfold inspectPrefix at 1. destruct (terminal (prefix e (S b))) eqn:E;
      [|intro; exists (S b); auto].
    destruct (satisfies _ _); simpl; try discriminate.
    destruct (throughInputs _ b) as [[|]|] eqn:T; try discriminate.
    intros _. destruct (IH eq_refl) as [n [L F]]. exists n. auto.
Qed.

(* The existing table proof is available for exactly its own interface.
   Lack of a proof in one component never counts as a counterexample. *)
Definition sharing key q e :=
  match q with
  | (Any, B 0 (Some 1)) => openCheck key e
  | _ => None
  end.
Lemma sharing_evidence key q e : evidence q e (sharing key q e).
Proof.
  destruct q as [[] [[|l] [[|[|h]]|]]]; try exact I.
  change (evidence signature e (openCheck key e)).
  destruct (openCheck key e) as [[|]|] eqn:E; [exact (open_sound _ _ E)| |exact I].
  destruct (open_counterexample _ _ E) as [a [b [L M]]].
  exists (realize key a b),(S key). auto.
Qed.

(* Proofs compose across subexpressions. An independent numeric
   singleton can feed ANY proof for the continuation. A positive case
   covers every predecessor, so a counterexample there lifts too. *)
Definition compose a (r : option bool) :=
  match r with Some true => sweep (Number,single) a | _ => None end.
(* The producer's singleton obligation is sufficient only. A failed
   obligation for that intermediate value cannot refute the whole. *)
Definition proved (r : option bool) :=
  match r with Some true => Some true | _ => None end.

Lemma then_evidence q a b r : evidence q b r ->
  evidence q (Then a b) (proved (compose a r)).
Proof.
  destruct r as [[|]|]; try exact (fun _ => I).
  unfold compose. destruct (sweep (Number,single) a) as [[|]|] eqn:E;
    try exact (fun _ => I).
  intros B call L [n|xs] X; [|contradiction].
  rewrite sweep_true in E. destruct (E n) as [C M].
  assert (G : good Number single (evalIn call [] a (Num n))).
  { rewrite <- (complete_final _ _ C (eval_mono a stop call (fun _ => fill _) [] _)).
    exact M. }
  unfold meets. cbn [evalIn].
  replace (snd q) with (times single (snd q)).
  - eapply times_good; [exact G|]. intros y Y. exact (B call L y Y).
  - destruct q as [u [l [h|]]]; unfold times, single; simpl;
      rewrite !Nat.add_0_r; reflexivity.
Qed.

Definition splitProof (z p : option bool) :=
  match p with
  | Some false => Some false
  | Some true => proved z
  | None => None
  end.
Lemma cases_evidence q annot z p r s : evidence q z r -> evidence q p s ->
  evidence q (Cases annot z p) (splitProof r s).
Proof.
  destruct s as [[|]|]; [| |intros; exact I].
  - destruct r as [[|]|]; try (intros; exact I).
    intros Z P call L [[|n]|xs] X; [exact (Z call L (Num 0) I)|
      exact (P call L (Num n) I)|contradiction].
  - intros _ [call [n [L F]]]. exists call,(S n). auto.
Qed.

(* A single open obligation. Each proof can stop the search. The
   delayed argument keeps vm_compute from eagerly exploring subgoals. *)
Definition resolve key q e (next : unit -> option bool) :=
  if accepts Number q e then Some true else
  match sharing key q e with
  | Some b => Some b
  | None => match sweep q e with Some b => Some b | None => next tt end
  end.

Lemma resolve_sound key q e next :
  evidence q e (next tt) -> evidence q e (resolve key q e next).
Proof.
  intro H. unfold resolve. destruct (accepts Number q e) eqn:A.
  - exact (acceptsIn_open Number q [] [] e (Forall2_nil _) A).
  - pose proof (sharing_evidence key q e) as R. destruct (sharing key q e); auto.
    pose proof (sweep_evidence q e) as S0. destruct (sweep q e); auto.
Qed.

Fixpoint safety key q e : option bool :=
  resolve key q e (fun _ =>
    match e with
    | Then a b => proved (compose a (safety key q b))
    | Cases _ z p => splitProof (safety key q z) (safety key q p)
    | _ => None
    end).

Theorem safety_evidence key q e : evidence q e (safety key q e).
Proof.
  induction e; cbn [safety]; apply resolve_sound; try exact I;
    auto using then_evidence, cases_evidence.
Qed.

Lemma safety_search key q e : exists next, safety key q e = resolve key q e next.
Proof.
  destruct e; cbn [safety];
    match goal with |- exists _, resolve _ _ _ ?f = _ => exists f; reflexivity end.
Qed.

Theorem safety_includes_old key q e :
  accepts Number q e = true -> safety key q e = Some true.
Proof.
  intros A. destruct (safety_search key q e) as [f E]. rewrite E. unfold resolve. now rewrite A.
Qed.
Theorem safety_includes_shared key e b :
  openCheck key e = Some b -> safety key signature e = Some b.
Proof.
  intros E. destruct (safety_search key signature e) as [f F]. rewrite F.
  unfold resolve. destruct (accepts Number signature e) eqn:A.
  - f_equal. symmetry. apply (proj2 (open_exact key e b E)).
    exact (acceptsIn_open Number signature [] [] e (Forall2_nil _) A).
  - change (sharing key signature e = Some b) in E. now rewrite E.
Qed.

Theorem uncertainty key q e : safety key q e = None ->
  accepts Number q e = false /\ sharing key q e = None /\
  exists n, n <= budget e /\ terminal (prefix e n) = false.
Proof.
  destruct (safety_search key q e) as [f F]. rewrite F. unfold resolve.
  destruct (accepts Number q e), (sharing key q e); try discriminate.
  destruct (sweep q e) eqn:E; try discriminate.
  intro. repeat split; eauto using sweep_unknown.
Qed.

Theorem safety_exact key q e b :
  safety key q e = Some b -> (b = true <-> obligation q e).
Proof.
  intro H. pose proof (safety_evidence key q e) as S0. rewrite H in S0.
  destruct b; [tauto|]. split; [discriminate|intro U; exfalso; exact (counter_fails _ _ S0 U)].
Qed.
Theorem independent_decided key q e : independent e ->
  exists b, safety key q e = Some b /\ (b = true <-> obligation q e).
Proof.
  intro H. destruct (safety key q e) as [b|] eqn:E.
  - exists b. split; auto. exact (safety_exact _ _ _ _ E).
  - destruct (uncertainty _ _ _ E) as [_ [_ [n [_ F]]]].
    specialize (H n). apply terminal_spec in H. congruence.
Qed.
Corollary free_decided key q e : callFree e = true -> safety key q e <> None.
Proof.
  intro H. destruct (independent_decided key q e (free_independent _ H)) as [b [E _]].
  congruence.
Qed.
Theorem independent_coherence key q e f :
  independent e -> independent f ->
  (forall call n, legalFor q call ->
    evalIn call [] e (Num n) = evalIn call [] f (Num n)) ->
  safety key q e = safety key q f.
Proof.
  intros E F R. destruct (independent_decided key q _ E) as [a [A U]].
  destruct (independent_decided key q _ F) as [b [B V]].
  rewrite A,B. f_equal. apply Bool.eq_true_iff_eq. rewrite U,V.
  split; intros H c L [n|xs] X; try contradiction.
  - rewrite <- R by exact L. exact (H c L _ X).
  - rewrite R by exact L. exact (H c L _ X).
Qed.

(* Public entry point. Numeric bodies with no fixed arguments have
   extra evidence. Other interfaces retain all previous approvals. *)
Definition verify key d q ctx e :=
  match d, ctx with
  | Number, [] => safety key q e
  | _, _ => if acceptsIn d q ctx e then Some true else None
  end.

Theorem verify_includes key d q ctx e :
  acceptsIn d q ctx e = true -> verify key d q ctx e = Some true.
Proof.
  intro A. destruct d,ctx; unfold verify; try now rewrite A.
  now apply safety_includes_old.
Qed.
Theorem verify_open key d q ctx e :
  verify key d q ctx e = Some true ->
  forall fixed, Forall2 has ctx fixed ->
  forall call, (forall x, has d x -> meets q (call x)) ->
  forall x, has d x -> meets q (evalIn call fixed e x).
Proof.
  intros E fixed V. destruct (acceptsIn d q ctx e) eqn:A.
  - exact (acceptsIn_open _ _ _ _ _ V A).
  - destruct d,ctx; unfold verify in E; try (rewrite A in E; discriminate).
    inversion V; subst. exact (proj1 (safety_exact _ _ _ _ E) eq_refl).
Qed.
Theorem verify_counter key d q ctx e :
  verify key d q ctx e = Some false ->
  d = Number /\ ctx = [] /\ counter q e.
Proof.
  intro E. destruct d,ctx; unfold verify in E;
    try solve [destruct (acceptsIn _ _ _ _); discriminate].
  split; [reflexivity|]. split; [reflexivity|].
  pose proof (safety_evidence key q e) as H. now rewrite E in H.
Qed.
Theorem verify_closed key d q ctx e :
  verify key d q ctx e = Some true ->
  forall fixed, Forall2 has ctx fixed ->
  forall depth x, has d x -> meets q (runIn fixed depth e x).
Proof.
  intros E fixed V depth. induction depth.
  - intros x _. apply cut_good.
  - exact (verify_open _ _ _ _ _ E fixed V _ IHdepth).
Qed.

Theorem verify_agreement k j d q ctx e a b :
  verify k d q ctx e = Some a -> verify j d q ctx e = Some b -> a = b.
Proof.
  destruct d,ctx; cbn [verify]; intros A B; try congruence.
  apply Bool.eq_true_iff_eq. rewrite (safety_exact _ _ _ _ A), (safety_exact _ _ _ _ B).
  reflexivity.
Qed.

Print Assumptions verify_agreement.
Print Assumptions verify_includes.
Print Assumptions verify_open.
Print Assumptions verify_counter.
Print Assumptions verify_closed.
Print Assumptions safety_includes_shared.
Print Assumptions uncertainty.
Print Assumptions independent_decided.
Print Assumptions independent_coherence.
