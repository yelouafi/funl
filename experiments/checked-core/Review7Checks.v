(* Response to REVIEW-7 at 405c2cc. The original judgments are unchanged.
   Compare the separate profile experiment introduced in 375569b. *)
Require Import Core Erasure Termination Productivity Checks Branching ShapeCounts.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

(* Site B includes a different stream. One consumes just the first
   answer of the recursive call. Both programs are productive. *)
Definition up := Or Input (Then Inc Self).
Definition shortUp := Or Input (One (Then Inc Self)).
Example siteB_difference n :
  run 3 up (Num n) = Give (Num n) (Give (Num (S n)) (Give (Num (S (S n))) Cut)) /\
  run 3 shortUp (Num n) = Give (Num n) (Give (Num (S n)) Done).
Proof. split; reflexivity. Qed.

(* Distribution preserves every observation but not every count.
   A merged Number/Tuple becomes Any before filtering. *)
Definition merged := Then (Or (Lit (Num 1)) (Lit (Tup []))) FilterNum.
Definition separate := Or (Then (Lit (Num 1)) FilterNum) (Then (Lit (Tup [])) FilterNum).
Example same_filter fixed fuel x :
  runIn fixed fuel merged x = runIn fixed fuel separate x.
Proof. destruct fuel; reflexivity. Qed.

Theorem different_counts r :
  countAt Number (Number,many) [] merged r = Some (B 0 (Some 2)) /\
  countAt Number (Number,many) [] separate r = Some single /\
  countAt Number oneNumber [] merged r = None /\
  countAt Number oneNumber [] separate r = Some single.
Proof.
  repeat split.
  - apply (curve_induction _ _ _ _ (fun _ => B 0 (Some 2))). reflexivity.
  - apply (curve_induction _ _ _ _ (fun _ => single)). reflexivity.
  - destruct (countAt Number oneNumber [] merged r) as [b|] eqn:E; auto.
    destruct (countAt_through _ _ _ _ _ _ E 0 (Nat.le_0_l _)) as [a A]. discriminate.
  - apply (curve_induction _ _ _ _ (fun _ => single)). reflexivity.
Qed.

(* A positive law. This is for a top-level rewrite of the body. *)
Lemma times_single a : times a single = a.
Proof.
  destruct a as [l [h|]]; unfold times, single; simpl; rewrite !Nat.mul_1_r; auto.
  destruct h; reflexivity.
Qed.
Lemma right_row d q ctx body r f :
  checkRank d q ctx (Then body Input) r f = checkRank d q ctx body r f.
Proof.
  unfold checkRank. cbn [onPath inspect inferNode]. rewrite andb_true_r.
  destruct (inspect d q r f (repeat Untracked (length ctx)) (Exact 0) false body ctx d)
    as [[v a]|]; [now rewrite times_single|reflexivity].
Qed.
Theorem right_identity d q ctx body r :
  countAt d q ctx (Then body Input) r = countAt d q ctx body r.
Proof.
  assert (B : build d q ctx (Then body Input) r = build d q ctx body r).
  { induction r; [reflexivity|]. cbn [build]. rewrite IHr.
    destruct (build d q ctx body r); [now rewrite right_row|reflexivity]. }
  unfold countAt. rewrite B. destruct (build d q ctx body r); [apply right_row|reflexivity].
Qed.

(* A restricted semantic guard rule for Or g Self. Prove progress
   separately from the ordinary type and count safety check.
   Use guarded Exhaust to require a nonrecursive left operand. *)
Definition emitsHere d q ctx g :=
  guarded Exhaust g &&
  match inferIn d q ctx g d with
  | Some (_,a) => 0 <? lo a
  | None => false
  end.
Definition repeatable d q ctx g :=
  acceptsIn d q ctx (Or g Self) && emitsHere d q ctx g.

Lemma complete_append_size s t :
  complete s -> size (append s t) = size s + size t.
Proof. induction s; simpl; intuition. Qed.

Theorem repeatable_progress d q ctx fixed g :
  Forall2 has ctx fixed -> repeatable d q ctx g = true ->
  forall x, has d x -> forall k, k <= size (runIn fixed k (Or g Self) x).
Proof.
  intros V A x X k. unfold repeatable, emitsHere in A.
  rewrite !andb_true_iff in A. destruct A as [T [D L]].
  destruct (inferIn d q ctx g d) as [[u b]|] eqn:B; try discriminate.
  apply Nat.ltb_lt in L. induction k as [|k IH]; [lia|].
  set (call := runIn fixed k (Or g Self)).
  pose proof (infer_sound d q call (soundIn d q ctx fixed _ V T k)
    g ctx fixed d u b x V B X) as [S0 [P U]].
  assert (F : finished (evalIn call fixed g x)).
  { exact (guarded_sound 0 call (fun _ => or_intror (Nat.le_0_l _)) g Exhaust fixed x D). }
  pose proof (safe_finished _ _ S0 F) as C. specialize (P C).
  change (S k <= size (append (evalIn call fixed g x) (call x))).
  rewrite complete_append_size by exact C. fold call in IH. lia.
Qed.

Definition sample_guards :=
  [Input; Then Input Input; One Input; LetIn Input (Var 0);
   Or Input (Fail Number); Or (Fail Number) Input; FilterNum; AssertOne Input].
Example all_eight :
  forallb (repeatable Number (Number,many) []) sample_guards = true.
Proof. reflexivity. Qed.

(* The following arm passes when checked as its own definition.
   Self has a different meaning once it is used as an arm. *)
Definition collector := Cases oneNumber (Lit (Num 0))
  (Then (All Self) (Lit (Num 0))).
Definition blocked := Or collector Self.
Example separate_check_is_insufficient :
  total Number oneNumber collector = true /\
  accepts Number (Number,many) blocked = true /\
  repeatable Number (Number,many) [] collector = false.
Proof. repeat split; reflexivity. Qed.

Lemma collect_never_done k : collect (run k blocked (Num 0)) = Cut.
Proof.
  induction k as [|k IH]; [reflexivity|].
  change (match collect (run k blocked (Num 0)) with
          | Give (Tup ns) _ => ret (Tup (0 :: ns))
          | Cut => Cut
          | _ => Wrong end = Cut).
  now rewrite IH.
Qed.
Theorem forever_blocked k : run k blocked (Num 1) = Cut.
Proof.
  destruct k as [|k]; [reflexivity|].
  change (append (bind (collect (run k blocked (Num 0))) (fun _ => ret (Num 0)))
                  (run k blocked (Num 1)) = Cut).
  now rewrite collect_never_done.
Qed.

(* Lift the review's open evaluator equations to recursive definitions
   at every observation depth without assuming function extensionality. *)
Lemma trace_antisym s t : extendsTrace s t -> extendsTrace t s -> s = t.
Proof.
  intro A. induction A; intro B; inversion B; subst; auto. f_equal. auto.
Qed.
Theorem run_congruence a b :
  (forall call env x, evalIn call env a x = evalIn call env b x) ->
  forall fixed k x, runIn fixed k a x = runIn fixed k b x.
Proof.
  intros E fixed k. induction k as [|k IH]; intro x; [reflexivity|].
  cbn [runIn]. rewrite E.
  apply trace_antisym; apply eval_mono; intro y; rewrite IH; apply stable.
Qed.

Definition longWayUp := Or Input (Then (Then Inc Self) Input).
Lemma bind_identity s : bind s (fun x => ret x) = s.
Proof. induction s; simpl; congruence. Qed.
Theorem true_B_exception :
  (forall fixed k x, runIn fixed k up x = runIn fixed k longWayUp x) /\
  productive Number (Number,many) up = true /\
  productive Number (Number,many) longWayUp = false.
Proof.
  split; [|split; reflexivity]. apply run_congruence. intros call env x.
  cbn [up longWayUp evalIn]. now rewrite bind_identity.
Qed.

Corollary eight_progress g : In g sample_guards ->
  forall x k, k <= size (run k (Or g Self) (Num x)).
Proof.
  intro H. pose proof all_eight as E. rewrite forallb_forall in E.
  intros x k. exact (repeatable_progress _ _ _ [] _ (Forall2_nil _) (E g H) (Num x) I k).
Qed.

(* Site A. Losing the gap changes the old result even though the
   entire recursive definitions agree at every depth. *)
Definition countdownWith tail := Cases oneNumber (Lit (Num 0)) tail.
Definition extraFailure := Then (Or Input (Fail Number)) Self.

Theorem siteA_exception :
  (forall fixed k x,
      runIn fixed k (countdownWith extraFailure) x = runIn fixed k (countdownWith Self) x) /\
  countAt Number oneNumber [] (countdownWith extraFailure) 1 = None /\
  countAt Number oneNumber [] (countdownWith Self) 1 = Some single.
Proof.
  split; [|split; reflexivity]. apply run_congruence.
  intros call env [[|n]|]; try reflexivity.
  change (append (call (Num n)) Done = call (Num n)).
  induction (call (Num n)); simpl; congruence.
Qed.

(* Site C. The mixed case disagrees in countAt at every rank
   (different_counts above). The new analysis checks both spellings. *)
Example mixed_verdict :
  verdict Any oneNumber [] merged = Some true /\
  verdict Any oneNumber [] separate = Some true.
Proof. split; reflexivity. Qed.

(* Site D. Strengthen the rank-three observations for this body. *)
Theorem countdown_declarations r :
  countAt Number oneNumber [] (countdownWith Self) r = Some single /\
  countAt Number (Number,optional) [] (countdownWith Self) r = Some single /\
  countAt Number (Number,many) [] (countdownWith Self) r = Some single.
Proof.
  repeat split; apply (curve_induction _ _ _ _ (fun _ => single)); intros [|n]; reflexivity.
Qed.

Print Assumptions siteA_exception.
Print Assumptions mixed_verdict.
Print Assumptions countdown_declarations.
Print Assumptions siteB_difference.
Print Assumptions same_filter.
Print Assumptions different_counts.
Print Assumptions right_identity.
Print Assumptions repeatable_progress.
Print Assumptions eight_progress.
Print Assumptions separate_check_is_insufficient.
Print Assumptions forever_blocked.
Print Assumptions run_congruence.
Print Assumptions true_B_exception.
