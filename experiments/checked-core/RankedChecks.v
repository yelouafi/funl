(* Adversarial examples for the numeric size split. *)
Require Import Core Erasure Sizes Relational Batches Review8Checks RankedCalls.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

(* F(0) = 0. At n+1, require a number from F(n), then increment F(0).
   For the open question F is an arbitrary legal implementation of Self. *)
Definition probe := Cases signature (Lit (Num 0)) (guardedUse atZero).

Example coincidence :
  openAt [] probe 0 = Some true /\
  openAt [0] probe 1 = Some true /\
  openAt [0;0] probe 1 = Some true /\
  openAt [0] probe 2 = None /\
  openAt [1;0] probe 2 = Some false.
Proof. repeat split; reflexivity. Qed.

(* The split at 1 is essential. A function that returns a tuple at
   zero and a number elsewhere violates the body on EVERY larger input. *)
Theorem distinct_keys n :
  openAt [S n;0] probe (S (S n)) = Some false /\
  evalIn distinguish [] probe (Num (S (S n))) = Wrong.
Proof.
  split; [|reflexivity].
  unfold openAt, row, probe, guardedUse, atZero. cbn [assignments]. unfold everyReply, replies.
  cbn [assignments fold_right analyze sequence choice unitEffect keyed consult assign].
  unfold consult, assign.
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem probe_boundary n : universalAt probe n <-> n <= 1.
Proof.
  destruct n as [|[|n]].
  - rewrite <- (openAt_exact [] probe 0 true eq_refl). intuition lia.
  - rewrite <- (openAt_exact [0] probe 1 true eq_refl). intuition lia.
  - rewrite <- (openAt_exact _ _ _ _ (proj1 (distinct_keys n))). intuition (discriminate || lia).
Qed.

(* Even a computed key must use the existing table entry. *)
Theorem computed_key n :
  openAt [n] (guardedUse computedEntry) n = Some true.
Proof.
  unfold openAt, row, guardedUse, computedEntry. cbn [assignments]. unfold everyReply, replies.
  cbn [assignments fold_right analyze sequence choice unitEffect keyed consult assign
    nth_error numeric sumTag andb].
  unfold consult, assign. rewrite Nat.add_0_r, Nat.eqb_refl. reflexivity.
Qed.

(* Close the SAME body. Its zero case fixes F(0), so every positive
   input returns 1. This is a proof for arbitrary n, not a bounded run. *)
Definition probeResult n :=
  unitEffect (Constant (match n with 0 => 0 | S _ => 1 end)).
Theorem probe_rows : forall n, ranked probe n = probeResult n.
Proof.
  apply solve_rows. intros [|n]; [reflexivity|].
  unfold row, probe, guardedUse, atZero, below.
  cbn [analyze keyed]. rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r n)).
  destruct n; reflexivity.
Qed.

Theorem probe_closed n d : n < d ->
  run d probe (Num n) = ret (Num (match n with 0 => 0 | S _ => 1 end)).
Proof.
  intro D. pose proof (ranked_sound probe n d D) as R. rewrite probe_rows in R.
  unfold probeResult, unitEffect in R. inversion R; subst.
  match goal with
  | H : tracks _ _ ?v, T : models _ Ended _ |- _ =>
    inversion T; subst; destruct v; simpl in H; [now subst|contradiction]
  end.
Qed.

(* Control: make the counterexample real. The zero case now returns a
   tuple, the one case returns a number, and at n+2 we test F(n+1)
   before incrementing F(0). After the first fault the filter itself
   encounters it. *)
Definition broken := Cases signature (Lit (Tup []))
  (Cases signature (Lit (Num 1)) (Then Inc (guardedUse atZero))).
Definition brokenResult n :=
  match n with
  | 0 => unitEffect PlainTuple
  | 1 => unitEffect (Constant 1)
  | _ => Faulted
  end.
Theorem broken_rows : forall n, ranked broken n = brokenResult n.
Proof.
  apply solve_rows. intros [|[|n]]; try reflexivity.
  unfold row, broken, guardedUse, atZero, below.
  cbn [analyze keyed sequence choice unitEffect successor numeric].
  rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r (S n))).
  destruct n; reflexivity.
Qed.
Theorem broken_fault n d : S (S n) < d ->
  run d broken (Num (S (S n))) = Wrong.
Proof.
  intro D. pose proof (ranked_sound broken _ _ D) as R.
  rewrite broken_rows in R. inversion R. reflexivity.
Qed.

(* No optional bound here. Derive the entire ordered answer sequence,
   then read off its size with the same measure used by batchSize. *)
Definition countdown := Cases (Number,many) Input (Or Inc Self).
Fixpoint descending n :=
  Yield (Constant n) (match n with 0 => Ended | S k => descending k end).
Theorem countdown_rows : forall n, ranked countdown n = descending n.
Proof.
  apply solve_rows. intros [|n]; [reflexivity|].
  change (Yield (Constant (S n)) (below descending (S n) n) = descending (S n)).
  unfold below. rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r n)). reflexivity.
Qed.
Theorem countdown_count n : countRow Number countdown n = Batch (S n).
Proof.
  unfold countRow. rewrite countdown_rows.
  induction n; [reflexivity|].
  change (bump (measure Number (descending n)) = Batch (S (S n))). now rewrite IHn.
Qed.
Corollary countdown_total n d :
  good Number (exactly (S n)) (run d countdown (Num n)) /\
  (n < d -> complete (run d countdown (Num n))).
Proof. exact (ranked_total _ _ _ _ (countdown_count n) d). Qed.

(* A real boundary. At zero this definition calls itself on 1, which
   terminates immediately. Increasing natural order cannot justify the
   call. An ignored occurrence, however, costs no precision. *)
Definition upward := Cases signature (Then (Lit (Num 1)) Self) Input.
Example upward_loss :
  ranked upward 0 = Unknown /\ run 2 upward (Num 0) = ret (Num 0) /\
  ranked (One (Or Input (Then Inc Self))) 0 = unitEffect (Constant 0) /\
  ranked (Then Inc Self) 0 = Unknown.
Proof. repeat split; reflexivity. Qed.

(* Equal observations at every depth can still cross the boundary.
   At input 1 the first version calls 0 and the second calls 2.
   Both callees immediately return zero. *)
Definition via k :=
  Cases signature Input
    (Cases signature (Then (Lit (Num k)) Self) (Lit (Num 0))).
Theorem equal_runs_different_precision :
  (forall d n, run d (via 0) (Num n) = run d (via 2) (Num n)) /\
  countRow Any (via 0) 1 = Batch 1 /\
  countRow Any (via 2) 1 = Undetermined.
Proof.
  split; [intros [|[|d]] [|[|n]]; reflexivity|split; reflexivity].
Qed.

(* Distribution holds through the recursive table, even if a call or
   an unhandled tuple operation makes a row unknown. *)
Example distribution_rows a b c n :
  ranked (Then (Or a b) c) n = ranked (Or (Then a c) (Then b c)) n.
Proof. apply ranked_congruent. apply distributes. Qed.

Print Assumptions probe_boundary.
Print Assumptions computed_key.
Print Assumptions probe_closed.
Print Assumptions broken_fault.
Print Assumptions countdown_total.
Print Assumptions equal_runs_different_precision.
Print Assumptions upward_loss.
Print Assumptions distribution_rows.
