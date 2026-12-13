(* One numeric entry point for arbitrary answer shapes and intervals.
   A sweep is an observation under stop, independent of proof search.
   Replay uses actual evaluation, even if a symbolic path has a hole. *)
Require Import Core Termination ShapeCounts Relational Symbolic Safety CallPaths SharedWorlds
  Feasibility ContractPaths StreamBounds StreamInclusion.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

(* The underlying sweep has a stronger invariance than the syntax gate.
   No requirement of independence, equal budgets or matching syntax. *)
Lemma sweep_false_all q e :
  sweep q e = Some false <-> exists n, inspectPrefix q (prefix e n) = Some false.
Proof.
  unfold sweep. rewrite through_false. split.
  - intros [n [_ H]]. now exists n.
  - intros [n H]. exists (representativeInput e n). split.
    + apply Nat.le_min_r.
    + rewrite (prefix_same q _ _ _ (representatives e n)). exact H.
Qed.
Theorem sweep_extensional q e f :
  (forall n, prefix e n = prefix f n) -> sweep q e = sweep q f.
Proof.
  intros E.
  assert (T : sweep q e = Some true <-> sweep q f = Some true).
  { rewrite !sweep_true. split; intros H n; [rewrite <- E|rewrite E]; auto. }
  assert (F : sweep q e = Some false <-> sweep q f = Some false).
  { rewrite !sweep_false_all. split; intros [n H]; exists n;
    [rewrite <- E|rewrite E]; auto. }
  destruct (sweep q e) as [[|]|], (sweep q f) as [[|]|]; intuition discriminate.
Qed.
Theorem independent_sweep q e : independent e ->
  exists b, sweep q e = Some b /\ (b = true <-> obligation q e).
Proof.
  intro H. destruct (sweep q e) as [b|] eqn:E.
  - exists b. split; auto. pose proof (sweep_evidence q e) as S. rewrite E in S.
    destruct b; [tauto|]. split; [discriminate|intro U; exfalso; exact (counter_fails _ _ S U)].
  - destruct (sweep_unknown _ _ E) as [n [_ T]].
    specialize (H n). apply terminal_spec in H. congruence.
Qed.

Corollary call_free_decided q e : callFree e = true ->
  exists b, sweep q e = Some b /\ (b = true <-> obligation q e).
Proof. intro C. apply independent_sweep. now apply free_independent. Qed.

(* Only certified functions can refute a contract. Arbitrary test data
   can be made legal by replacing an out-of-contract reply with Cut.
   The trial records the actual function used in evaluation. *)
Record testCase (q : spec) := TestCase {
  entry : nat;
  method : value -> trace;
  legalMethod : legalFor q method
}.
Arguments TestCase {q}.
Arguments entry {q}.
Arguments method {q}.
Arguments legalMethod {q}.
Definition adapt q (call : value -> trace) x :=
  match x with
  | Num _ => if meetsb q (call x) then call x else Cut
  | Tup _ => call x
  end.
Lemma adapt_legal q call : legalFor q (adapt q call).
Proof.
  intros [n|xs] X; [|contradiction]. unfold adapt.
  destruct (meetsb _ _) eqn:E; [now apply meetsb_spec|apply cut_good].
Qed.
Definition sample q n call := TestCase n (adapt q call) (adapt_legal q call).
Definition reuse q t := sample q (input t) (implementation t).
Fixpoint copies n v :=
  match n with 0 => Done | S k => Give v (copies k v) end.
Definition examplesFor (q : spec) :=
  let b := snd q in
  let upper := match hi b with Some h => h | None => S (S (lo b)) end in
  let lengths := [lo b; upper] in
  let manyReplies := flat_map (fun len =>
    map (fun v => sample q 0 (fun _ => copies len v)) [Num 0; Tup []]) lengths in
  map (reuse q) defaults ++ manyReplies.

Definition holdsAt {q} e (t : testCase q) :=
  meets q (evalIn (method t) [] e (Num (entry t))).
Definition violates {q} e (t : testCase q) :=
  negb (meetsb q (evalIn (method t) [] e (Num (entry t)))).
Lemma violates_spec q e (t : testCase q) :
  violates e t = false <-> holdsAt e t.
Proof. unfold violates, holdsAt. rewrite negb_false_iff. apply meetsb_spec. Qed.
Definition search {q} (tests : list (testCase q)) e := find (violates e) tests.
Lemma search_none q (tests : list (testCase q)) e :
  search tests e = None <-> forall t, In t tests -> holdsAt e t.
Proof.
  split.
  - intros N t I. apply violates_spec. exact (find_none _ _ N _ I).
  - intro P. unfold search. destruct (find _ _) as [t|] eqn:F; auto.
    apply find_some in F as [I B]. rewrite (proj2 (violates_spec _ _ _) (P t I)) in B.
    discriminate.
Qed.
Lemma search_bad q (tests : list (testCase q)) e t :
  search tests e = Some t -> ~ holdsAt e t.
Proof.
  intros F H. apply find_some in F as [_ V]. apply violates_spec in H. congruence.
Qed.

(* Both proofs are sufficient for approval. Try the stream transformer
   first so a successful proof never constructs a tree of call replies. *)
Definition proofFor q e :=
  if streamProof q e then true else provedByPlan q e.
Lemma proofFor_ok q e : proofFor q e = true -> obligation q e.
Proof.
  unfold proofFor. destruct (streamProof q e) eqn:S.
  - intro. now apply stream_obligation.
  - apply plan_obligation.
Qed.
Definition usingProof (approve : spec -> expr -> bool) {q} (tests : list (testCase q)) e :=
  match sweep q e with
  | Some b => Some b
  | None => if approve q e then Some true else
            match search tests e with Some _ => Some false | None => None end
  end.
(* Retain the Review 13 baseline for the comparison theorems. *)
Definition prefixWith {q} := @usingProof provedByPlan q.
Definition prefixContract q e := prefixWith (examplesFor q) e.
Definition checkWith {q} := @usingProof proofFor q.
Definition checkContract q e := checkWith (examplesFor q) e.

(* A failed sweep also has executable evidence. The prefix is already
   terminal at this representative, so stop itself is a legal witness. *)
Definition stoppedTest q n := TestCase n stop (stop_legal q).
Definition failedPrefix q e n :=
  match inspectPrefix q (prefix e n) with Some false => true | _ => false end.
Definition explainWith {q} (tests : list (testCase q)) e :=
  match sweep q e with
  | Some false => option_map (stoppedTest q)
      (find (failedPrefix q e) (seq 0 (S (budget e))))
  | Some true => None
  | None => if proofFor q e then None else search tests e
  end.
Definition explainContract q e := explainWith (examplesFor q) e.

Lemma prefix_witness q e : sweep q e = Some false ->
  exists n, find (failedPrefix q e) (seq 0 (S (budget e))) = Some n /\
            ~ holdsAt e (stoppedTest q n).
Proof.
  intro S0. destruct (find _ _) as [n|] eqn:F.
  - exists n. split; auto. apply find_some in F as [_ F].
    unfold failedPrefix, inspectPrefix in F.
    destruct (terminal _) eqn:T; try discriminate. apply terminal_spec in T.
    change (~ meets q (prefix e n)). intro M.
    assert (H : satisfies q (observe (prefix e n)) = true).
    { apply satisfies_spec. split; [eapply safe_finished; [exact (proj1 M)|exact T]|exact M]. }
    now rewrite H in F.
  - unfold sweep in S0. apply through_false in S0 as [n [B E]].
    assert (I : In n (seq 0 (S (budget e)))) by (apply in_seq; lia).
    pose proof (find_none _ _ F n I) as N. unfold failedPrefix in N. now rewrite E in N.
Qed.

Theorem check_replay q (tests : list (testCase q)) e :
  checkWith tests e = Some false <->
  exists t, explainWith tests e = Some t /\ ~ holdsAt e t.
Proof.
  unfold checkWith, usingProof, explainWith. destruct (sweep q e) as [[|]|] eqn:S.
  - split; [discriminate|intros [t [H _]]; discriminate].
  - destruct (prefix_witness q e S) as [n [-> N]]. simpl. split; eauto.
  - destruct (proofFor q e); [split; [discriminate|intros [t [H _]]; discriminate]|].
    destruct (search tests e) as [t|] eqn:T.
    + split; auto. intro. exists t. split; auto. exact (search_bad _ _ _ _ T).
    + split; [discriminate|intros [t [H _]]; discriminate].
Qed.
Theorem explanation_valid q (tests : list (testCase q)) e t :
  explainWith tests e = Some t -> ~ holdsAt e t.
Proof.
  unfold explainWith. destruct (sweep q e) as [[|]|] eqn:S; [discriminate| |].
  - destruct (prefix_witness _ _ S) as [n [-> N]]. intro E. now inversion E; subst.
  - destruct (proofFor q e); [discriminate|]. apply search_bad.
Qed.
Theorem check_open q (tests : list (testCase q)) e :
  checkWith tests e = Some true -> obligation q e.
Proof.
  unfold checkWith, usingProof. destruct (sweep q e) as [[|]|] eqn:S; try discriminate.
  - intros _. pose proof (sweep_evidence q e) as H. now rewrite S in H.
  - destruct (proofFor q e) eqn:P; [intro; now apply proofFor_ok|].
    destruct (search tests e); discriminate.
Qed.
Theorem check_counter q (tests : list (testCase q)) e :
  checkWith tests e = Some false -> counter q e.
Proof.
  rewrite check_replay. intros [t [_ F]]. exists (method t), (entry t).
  split; [apply legalMethod|exact F].
Qed.
Theorem check_exact q (tests : list (testCase q)) e b :
  checkWith tests e = Some b -> (b = true <-> obligation q e).
Proof.
  destruct b; intro D.
  - split; [intro; exact (check_open _ _ _ D)|auto].
  - split; [discriminate|intro U; exfalso; exact (counter_fails _ _ (check_counter _ _ _ D) U)].
Qed.
Theorem check_closed q (tests : list (testCase q)) e :
  checkWith tests e = Some true -> forall d, legalFor q (run d e).
Proof.
  intros H d. induction d.
  - intros x X. apply cut_good.
  - exact (check_open _ _ _ H _ IHd).
Qed.
Theorem check_independent q (tests : list (testCase q)) e :
  independent e -> exists b, checkWith tests e = Some b /\ (b = true <-> obligation q e).
Proof.
  intro I. destruct (independent_sweep q e I) as [b [S E]].
  exists b. split; [unfold checkWith, usingProof; now rewrite S|exact E].
Qed.

Definition allRunsEqual q e f := forall call n, legalFor q call ->
  evalIn call [] e (Num n) = evalIn call [] f (Num n).
Definition coveredFor q e :=
  allPaths (fun p => match inspect q 0 p with Some _ => true | None => false end)
    blank (planFor q e).
Definition blockedPath q e := exists w, outcome q e w <> Some true.
Definition badPath q e := exists w, outcome q e w = Some false.

Theorem check_unknown q (tests : list (testCase q)) e :
  checkWith tests e = None <->
  sweep q e = None /\ streamProof q e = false /\ blockedPath q e /\
  forall t, In t tests -> holdsAt e t.
Proof.
  rewrite <- search_none. unfold checkWith, usingProof. split.
  - destruct (sweep q e); [discriminate|].
    destruct (proofFor q e) eqn:P; [discriminate|].
    destruct (search tests e); [discriminate|]. intros _.
    unfold proofFor in P. destruct (streamProof q e); [discriminate|].
    destruct (rejecting_world _ _ _ P) as [w [_ W]].
    repeat split; auto. exists w. unfold outcome, passes in *.
    intro E. rewrite E in W. discriminate.
  - intros [-> [B [[w F] S]]]. unfold proofFor. rewrite S,B. destruct (provedByPlan q e) eqn:P; auto.
    apply plan_approval with (w:=w) in P. contradiction.
Qed.
Theorem check_covered_unknown q (tests : list (testCase q)) e :
  coveredFor q e = true ->
  (checkWith tests e = None <->
   sweep q e = None /\ streamProof q e = false /\ badPath q e /\ forall t, In t tests -> holdsAt e t).
Proof.
  intro C. rewrite check_unknown. split; intros [S [B [[w W] H]]];
    split; [exact S| |exact S|]; split; [exact B| |exact B|];
    split; [|exact H| |exact H]; exists w.
  - pose proof (proj1 (allPaths_spec _ _ _) C w (fun _ _ E => ltac:(discriminate))) as R.
    unfold outcome in *. destruct (inspect _ _ _) as [[|]|]; congruence.
  - congruence.
Qed.

(* If the body is safe, no legal call can even realize the failing
   observation. Otherwise every genuine violation escaped the suite. *)
Theorem impossible_path q (tests : list (testCase q)) e :
  coveredFor q e = true -> obligation q e -> checkWith tests e = None ->
  exists w, outcome q e w = Some false /\
    forall n call, legalFor q call -> ~ follows (planFor q e) w (concrete n call).
Proof.
  intros C U D. apply (check_covered_unknown _ _ _ C) in D as [_ [_ [[w W] _]]].
  exists w. split; auto. intros n call L F. unfold outcome in W.
  rewrite (follows_view _ _ _ F) in W.
  pose proof (proj2 (outcome_ok q e n call false L W) (U _ L (Num n) I)). discriminate.
Qed.
Theorem missed_test q (tests : list (testCase q)) e t :
  checkWith tests e = None -> ~ holdsAt e t -> ~ In t tests.
Proof. rewrite check_unknown. intros [_ [_ [_ H]]] B I. exact (B (H _ I)). Qed.

Lemma rejection_iff q (tests : list (testCase q)) e :
  checkWith tests e = Some false <->
  sweep q e = Some false \/ exists t, In t tests /\ ~ holdsAt e t.
Proof.
  split.
  - unfold checkWith, usingProof. destruct (sweep q e) as [b|]; [now left|].
    destruct (proofFor q e); [discriminate|].
    destruct (search tests e) as [t|] eqn:F; [|discriminate].
    intro. right. exists t. split; [now apply find_some in F as [I _]|].
    exact (search_bad _ _ _ _ F).
  - intros [S|[t [I F]]]; [unfold checkWith, usingProof; now rewrite S|].
    destruct (checkWith tests e) as [[|]|] eqn:D; auto.
    + exfalso. apply F. exact (check_open _ _ _ D _ (legalMethod t) (Num (entry t)) Logic.I).
    + exfalso. exact (missed_test _ _ _ _ D F I).
Qed.
Theorem refutation_transfers q (tests : list (testCase q)) e f :
  allRunsEqual q e f -> checkWith tests e = Some false -> checkWith tests f = Some false.
Proof.
  intro R. rewrite !rejection_iff. intros [S|[t [I H]]].
  - left. rewrite <- S. symmetry. apply sweep_extensional. intro n.
    apply R. apply stop_legal.
  - right. exists t. split; auto. unfold holdsAt. rewrite <- R by apply legalMethod. exact H.
Qed.
(* Concrete counterexamples are complete if we quantify over all suites.
   The default finite suite need not contain a particular counterexample. *)
Theorem refutable_iff q e :
  counter q e <-> exists t : testCase q, checkWith [t] e = Some false.
Proof.
  split.
  - intros [call [n [L F]]]. exists (TestCase n call L). apply rejection_iff.
    right. exists (TestCase n call L). split; [now left|exact F].
  - intros [t R]. exact (check_counter _ _ _ R).
Qed.
Theorem equal_definite q (s t : list (testCase q)) e f a b :
  allRunsEqual q e f -> checkWith s e = Some a -> checkWith t f = Some b -> a = b.
Proof.
  intros E A B. apply Bool.eq_true_iff_eq.
  rewrite (check_exact _ _ _ _ A), (check_exact _ _ _ _ B).
  split; intros H call L [n|xs] X; try contradiction;
    [rewrite <- E|rewrite E]; auto.
Qed.
Theorem tests_agree q (s t : list (testCase q)) e a b :
  checkWith s e = Some a -> checkWith t e = Some b -> a = b.
Proof.
  intros A B. eapply equal_definite; [|exact A|exact B]. intros call n L. reflexivity.
Qed.
Theorem agrees_verify q (tests : list (testCase q)) key e a b :
  checkWith tests e = Some a -> verify key Number q [] e = Some b -> a = b.
Proof.
  intros A B. apply Bool.eq_true_iff_eq.
  rewrite (check_exact _ _ _ _ A), (safety_exact _ _ _ _ B). reflexivity.
Qed.

Theorem stream_approval q (tests : list (testCase q)) e :
  streamProof q e = true -> checkWith tests e = Some true.
Proof.
  intro P. unfold checkWith, usingProof, proofFor. rewrite P.
  destruct (sweep q e) as [[|]|] eqn:S; auto.
  exfalso. pose proof (sweep_evidence q e) as E. rewrite S in E.
  exact (counter_fails _ _ E (stream_obligation _ _ P)).
Qed.
Theorem includes_accepts q (tests : list (testCase q)) e :
  accepts Number q e = true -> checkWith tests e = Some true.
Proof. intro A. apply stream_approval. now apply stream_includes. Qed.

Theorem preserves_prefix q (tests : list (testCase q)) e b :
  prefixWith tests e = Some b -> checkWith tests e = Some b.
Proof.
  unfold prefixWith, checkWith, usingProof, proofFor.
  destruct (sweep q e); auto. destruct (streamProof q e) eqn:S; auto.
  destruct (provedByPlan q e); auto. destruct (search tests e) as [t|] eqn:T; [|discriminate].
  exfalso. apply (search_bad _ _ _ _ T).
  exact (stream_obligation _ _ S _ (legalMethod t) (Num (entry t)) I).
Qed.

Print Assumptions stream_approval.
Print Assumptions includes_accepts.
Print Assumptions preserves_prefix.
Print Assumptions sweep_extensional.
Print Assumptions independent_sweep.
Print Assumptions call_free_decided.
Print Assumptions check_replay.
Print Assumptions explanation_valid.
Print Assumptions refutable_iff.
Print Assumptions equal_definite.
Print Assumptions check_exact.
Print Assumptions check_closed.
Print Assumptions check_independent.
Print Assumptions check_unknown.
Print Assumptions check_covered_unknown.
Print Assumptions impossible_path.
Print Assumptions missed_test.
Print Assumptions refutation_transfers.
Print Assumptions tests_agree.
Print Assumptions agrees_verify.
