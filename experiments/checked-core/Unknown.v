(* Diagnostics for the frozen checkContract procedure. A recorded world
   can replay a symbolic obstacle. It is never evidence of a concrete
   violation. For a refutation use explainContract instead. *)
Require Import Core Symbolic Safety CallPaths SharedWorlds ContractPaths
  StreamBounds ContractCheck Feasibility.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

(* Explain the first failed condition in certifies. The summary itself
   records the inferred interval, if the transformer returned one. *)
Inductive streamIssue :=
  | NoEstimate
  | ShapeTooBroad
  | LowerTooLow
  | UpperTooHigh.
Definition countIssue a b :=
  if lo b <=? lo a then
    match hi a,hi b with
    | _, None => None
    | None, Some _ => Some UpperTooHigh
    | Some x, Some y => if x <=? y then None else Some UpperTooHigh
    end
  else Some LowerTooLow.
Definition streamIssueFor (q : spec) p :=
  match p with
  | Unproved => Some NoEstimate
  | Silent => countIssue zero (snd q)
  | Stream t a =>
      if subtype t (fst q) then countIssue a (snd q) else Some ShapeTooBroad
  end.
Lemma countIssue_ok a b : countIssue a b = None <-> subcount a b = true.
Proof.
  unfold countIssue, subcount. destruct (lo b <=? lo a), (hi a), (hi b);
    simpl; try destruct (n <=? n0); intuition discriminate.
Qed.
Lemma streamIssue_ok q p :
  streamIssueFor q p = None <-> certifies p (fst q) (snd q) = true.
Proof.
  destruct p; simpl; [intuition discriminate|apply countIssue_ok|].
  unfold fits; simpl. destruct (subtype t (fst q)); simpl;
    [apply countIssue_ok|intuition discriminate].
Qed.

(* Counts on the path refer to the number of answers observed. Wrong
   shape carries the zero-based index of the answer that failed. *)
Inductive pathIssue :=
  | MissingInformation (seen : nat)
  | SymbolicFault (seen : nat)
  | UnexpectedShape (index : nat) (answer : item)
  | BelowMinimum (seen : nat)
  | AboveMaximum (seen : nat).
Fixpoint pathIssueFor (q : spec) i p :=
  if underCap (snd q) i then
    match p with
    | End => if lo (snd q) <=? i then None else Some (BelowMinimum i)
    | Pause => None
    | Fault => Some (SymbolicFault i)
    | Hole => Some (MissingInformation i)
    | Emit v r => if fitsItem (fst q) v then pathIssueFor q (S i) r
                  else Some (UnexpectedShape i v)
    end
  else Some (AboveMaximum i).
Definition observation reason :=
  match reason with
  | None => Some true
  | Some (MissingInformation _) => None
  | Some _ => Some false
  end.
Lemma pathIssue_ok q p : forall i,
  observation (pathIssueFor q i p) = inspect q i p.
Proof.
  induction p; intro i; cbn [pathIssueFor inspect];
    destruct (underCap _ _); try reflexivity.
  - now destruct (lo (snd q) <=? i).
  - destruct (fitsItem _ _); auto.
Qed.

(* Store each question only at its first read. Most recent first.
   Unasked questions are irrelevant, so replay defaults them to false. *)
Definition decisions := list (question * bool).
Fixpoint recorded (xs : decisions) : memory :=
  match xs with
  | [] => blank
  | (j,b)::rest => remember (recorded rest) j b
  end.
Definition playback xs : world := fun j =>
  match recorded xs j with Some b => b | None => false end.
Lemma playback_agrees xs : agrees (recorded xs) (playback xs).
Proof. intros j b E. unfold playback. now rewrite E. Qed.

(* Search the refined plan with the same sharing as allPaths. Stop at
   the first unresolved or failing path. No feasibility claim is made. *)
Fixpoint findBlock q a xs : option decisions :=
  match a with
  | Leaf p => if passes q p then None else Some xs
  | Ask j child =>
    match recorded xs j with
    | Some b => findBlock q (child b) xs
    | None =>
      match findBlock q (child true) ((j,true)::xs) with
      | Some ys => Some ys
      | None => findBlock q (child false) ((j,false)::xs)
      end
    end
  end.
Lemma findBlock_ok q a : forall xs,
  match findBlock q a xs with
  | None => allPaths (passes q) (recorded xs) a = true
  | Some ys => agrees (recorded xs) (playback ys) /\
               passes q (view (playback ys) a) = false
  end.
Proof.
  unfold allPaths. induction a as [p|j child IH]; intro xs; cbn [findBlock explore view].
  - destruct (passes q p); auto using playback_agrees.
  - destruct (recorded xs j) as [b|] eqn:R.
    + specialize (IH b xs). destruct (findBlock _ _ _) as [ys|]; auto.
      destruct IH as [A B]. rewrite (A j b R). auto.
    + pose proof (IH true ((j,true)::xs)) as T.
      destruct (findBlock q (child true) _) as [ys|] eqn:L.
      * destruct T as [A B]. apply (proj1 (remember_spec _ _ _ _ R)) in A as [A E].
        rewrite E. auto.
      * cbn [recorded] in T. rewrite T. simpl.
        specialize (IH false ((j,false)::xs)).
        destruct (findBlock q (child false) _) as [ys|]; auto.
        destruct IH as [A B]. apply (proj1 (remember_spec _ _ _ _ R)) in A as [A E].
        rewrite E. auto.
Qed.

Definition waiting e n := negb (terminal (prefix e n)).
Definition stoppedInput e := find (waiting e) (seq 0 (S (budget e))).
Lemma stoppedInput_exists q e :
  sweep q e = None -> exists n, stoppedInput e = Some n.
Proof.
  intro S0. unfold stoppedInput. destruct (find _ _) eqn:F; eauto.
  destruct (sweep_unknown _ _ S0) as [n [B E]].
  assert (I : In n (seq 0 (S (budget e)))) by (apply in_seq; lia).
  pose proof (find_none _ _ F n I) as N. unfold waiting in N. now rewrite E in N.
Qed.

Record diagnosis := Report {
  representative : nat;
  stoppedTrace : trace;
  estimate : summary;
  streamReason : streamIssue;
  answersToQuestions : decisions;
  symbolicTrace : path;
  pathReason : pathIssue;
  trialsPassed : nat
}.

Definition diagnoseWith {q} (tests : list (testCase q)) e :=
  match sweep q e with
  | Some _ => None
  | None =>
    let p := transfer q e [] Number emit in
    match streamIssueFor q p with
    | None => None
    | Some s =>
      let a := planFor q e in
      match findBlock q a [] with
      | None => None
      | Some xs =>
        let r := view (playback xs) a in
        match pathIssueFor q 0 r, stoppedInput e, search tests e with
        | Some why, Some n, None =>
            Some (Report n (prefix e n) p s xs r why (length tests))
        | _,_,_ => None
        end
      end
    end
  end.
Definition explainUnknown q e := diagnoseWith (examplesFor q) e.

Record validDiagnosis q (tests : list (testCase q)) e (d : diagnosis) : Prop := {
  sweepUndecided : sweep q e = None;
  inBudget : representative d <= budget e;
  actualPrefix : stoppedTrace d = prefix e (representative d);
  hitCut : terminal (stoppedTrace d) = false;
  actualEstimate : estimate d = transfer q e [] Number emit;
  streamObstacle : streamIssueFor q (estimate d) = Some (streamReason d);
  streamUndecided : streamProof q e = false;
  replayPath : symbolicTrace d = view (playback (answersToQuestions d)) (planFor q e);
  pathObstacle : pathIssueFor q 0 (symbolicTrace d) = Some (pathReason d);
  replayObservation : outcome q e (playback (answersToQuestions d)) =
                      observation (Some (pathReason d));
  actualTrials : trialsPassed d = length tests;
  suitePassed : forall t, In t tests -> holdsAt e t
}.

Theorem diagnosis_valid q (tests : list (testCase q)) e d :
  diagnoseWith tests e = Some d -> validDiagnosis q tests e d.
Proof.
  unfold diagnoseWith. destruct (sweep q e) eqn:S; [discriminate|].
  destruct (streamIssueFor _ _) as [s|] eqn:T; [|discriminate].
  destruct (findBlock _ _ _) as [xs|] eqn:F; [|discriminate].
  destruct (pathIssueFor _ _ _) as [why|] eqn:P; [|discriminate].
  destruct (stoppedInput e) as [n|] eqn:N; [|discriminate].
  destruct (search tests e) eqn:B; [discriminate|].
  intro D. inversion D; subst d. apply find_some in N as [I W]. apply in_seq in I.
  unfold waiting in W. apply negb_true_iff in W.
  constructor; cbn [representative stoppedTrace estimate streamReason answersToQuestions
    symbolicTrace pathReason trialsPassed]; auto.
  - lia.
  - apply not_true_is_false. intro A. unfold streamProof in A.
    apply streamIssue_ok in A. congruence.
  - unfold outcome. now rewrite <- pathIssue_ok, P.
  - now apply search_none.
Qed.

Theorem diagnosis_exact q (tests : list (testCase q)) e :
  checkWith tests e = None <-> exists d, diagnoseWith tests e = Some d.
Proof.
  rewrite check_unknown. split.
  - intros [S [T [[w W] B]]]. apply search_none in B.
    destruct (stoppedInput_exists _ _ S) as [n N].
    unfold diagnoseWith. rewrite S.
    destruct (streamIssueFor _ _) as [s|] eqn:E.
    2: { apply streamIssue_ok in E. unfold streamProof in T. congruence. }
    pose proof (findBlock_ok q (planFor q e) []) as H.
    destruct (findBlock _ _ _) as [xs|].
    + destruct H as [_ R]. unfold passes in R.
      rewrite <- pathIssue_ok in R.
      destruct (pathIssueFor _ _ _) as [why|]; [|discriminate].
      rewrite N, B. eauto.
    + exfalso. apply W. apply (proj1 (plan_approval _ _) H).
  - intros [d D]. destruct (diagnosis_valid _ _ _ _ D) as [S _ _ _ _ _ T _ _ P _ B].
    split; [exact S|]. split; [exact T|]. split; [|exact B]. exists (playback (answersToQuestions d)).
    rewrite P. destruct (pathReason d); discriminate.
Qed.

Corollary unknown_report q e :
  checkContract q e = None <-> exists d, explainUnknown q e = Some d.
Proof. apply diagnosis_exact. Qed.

(* If every symbolic observation is definite, the reported obstacle
   must be a symbolic failure. The test suite still has no refutation. *)
Theorem covered_report q (tests : list (testCase q)) e d :
  coveredFor q e = true -> diagnoseWith tests e = Some d ->
  outcome q e (playback (answersToQuestions d)) = Some false.
Proof.
  intros C D. destruct (diagnosis_valid _ _ _ _ D) as [_ _ _ _ _ _ _ _ _ P _ _].
  pose proof (proj1 (allPaths_spec _ _ _) C (playback (answersToQuestions d))
    (fun _ _ E => ltac:(discriminate))) as R.
  unfold outcome in *. rewrite P in R |- *. destruct (pathReason d); auto; discriminate.
Qed.

Print Assumptions streamIssue_ok.
Print Assumptions pathIssue_ok.
Print Assumptions findBlock_ok.
Print Assumptions diagnosis_valid.
Print Assumptions diagnosis_exact.
Print Assumptions unknown_report.
Print Assumptions covered_report.

(* A reported symbolic failure for a safe body cannot be replayed by
   any legal concrete implementation. This says nothing about a hole. *)
Theorem safe_report_infeasible q (tests : list (testCase q)) e d :
  diagnoseWith tests e = Some d -> obligation q e ->
  observation (Some (pathReason d)) = Some false ->
  forall n call, legalFor q call ->
    ~ follows (planFor q e) (playback (answersToQuestions d)) (concrete n call).
Proof.
  intros D U F n call L R.
  pose proof (replayObservation _ _ _ _ (diagnosis_valid _ _ _ _ D)) as P.
  unfold outcome in P. rewrite (follows_view _ _ _ R), F in P.
  pose proof (proj2 (outcome_ok q e n call false L P) (U _ L (Num n) I)). discriminate.
Qed.
Print Assumptions safe_report_infeasible.
