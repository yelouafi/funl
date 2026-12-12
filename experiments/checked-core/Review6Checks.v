(* Independent checks for REVIEW-6 at 719279f. Compile beside the
   sixteen checked-core modules. No dependency on review appendices. *)
Require Import Core Erasure Termination Checks Tuples SizeChecks
  Refinement RefinementChecks Branching BranchCompatibility BranchChecks.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

(* A constant inferred interval need not equal the declared interval.
   Even a test asking only for success fails with the latter at rank 1. *)
Example declared_guess_fails :
  (forall r, countAt Tuple loose [] hinted r = Some single) /\
  checkRank Tuple loose [] hinted 1 (fun _ => snd loose) = None /\
  checkRank Tuple loose [] hinted 1 (fun _ => single) = Some single.
Proof. split; [exact hinted_count|split; reflexivity]. Qed.

(* A unique candidate for a constant inferred result is available at
   rank zero. Locality also gives the converse of curve_induction. *)
Theorem exact_curve d q ctx body (c : curve) :
  (forall r, countAt d q ctx body r = Some (c r)) <->
  (forall r, checkRank d q ctx body r c = Some (c r)).
Proof.
  split; [|apply curve_induction].
  intros H r. pose proof (H r) as E. unfold countAt in E.
  destruct (build d q ctx body r) as [f|] eqn:B; try discriminate.
  rewrite (checkRank_local _ _ _ _ _ c f); [exact E|].
  intros i L. pose proof (build_lookup _ _ _ _ _ _ B i L).
  specialize (H i). congruence.
Qed.

Corollary constant_candidate d q ctx body b :
  (forall r, countAt d q ctx body r = Some b) <->
  countAt d q ctx body 0 = Some b /\
  (forall r, checkRank d q ctx body r (fun _ => b) = Some b).
Proof.
  split.
  - intro H. split; [apply H|apply (proj1 (exact_curve d q ctx body (fun _ => b)) H)].
  - intros [_ H]. apply (curve_induction _ _ _ _ (fun _ => b) H).
Qed.

(* The second recursive call is never executed. Its guard is always
   false, but the literal's rank is not tracked, so it looks optional. *)
Definition never := Then (Lit (Num 0)) (Cases (Number,optional) (Fail Number) Input).
Definition once := Cases loose (Lit (Num 7)) (Or Self (LetIn never Self)).

Example ordinary_total : totalIn Number loose [] once = true.
Proof. reflexivity. Qed.

Theorem once_run x : forall n, x < n -> run n once (Num x) = ret (Num 7).
Proof.
  induction x as [|x IH]; intros [|n] H; try lia; [reflexivity|].
  change (append (run n once (Num x)) Done = ret (Num 7)).
  rewrite IH by lia. reflexivity.
Qed.

Theorem once_report r :
  countAt Number loose [] once r = Some (B 1 (Some (2 ^ r))).
Proof.
  apply (curve_induction _ _ _ _ (fun n => B 1 (Some (2 ^ n)))).
  intros [|n]; [reflexivity|]. cbn. rewrite Nat.sub_0_r.
  unfold plus, times, meet, single, optional. simpl.
  repeat rewrite Nat.add_0_r. reflexivity.
Qed.

(* Generalize the review's rank-12 computation without constructing
   the large unary numerals that an evaluation would require. *)
Definition eitherCurve r :=
  match r with
  | 0 => single
  | 1 => zero
  | S (S n) => B 0 (Some (2 ^ S n))
  end.

Lemma either_hull n : through eitherCurve (S n) = B 0 (Some (2 ^ n)).
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (hull (through eitherCurve (S n)) (B 0 (Some (2 ^ S n))) =
          B 0 (Some (2 ^ S n))).
  rewrite IH. unfold hull. cbn [lo hi lift2].
  rewrite Nat.max_r; [reflexivity|simpl; lia].
Qed.

Theorem either_report r :
  countAt Tuple (Tuple,many) [] oneOrTwo r = Some (eitherCurve r).
Proof.
  apply (curve_induction _ _ _ _ eitherCurve).
  intros [|[|n]]; try reflexivity.
  cbn -[through eitherCurve]. rewrite either_hull.
  unfold times, meet, many, plus, single. simpl. reflexivity.
Qed.

(* wellFormed validates annotations only. Scope needs its own check.
   The ordinary checker is too strong as a precondition because it
   also rejects a reachable assertion that needs the size facts. *)
Definition unreachable e := TupleCases oneNumber
  (TupleCases oneNumber (Lit (Num 7)) e) (Var 0).
Example scope_and_counts :
  wellFormed (unreachable (Var 99)) = true /\
  (forall r, countAt Tuple oneNumber [] (unreachable (Var 99)) r = Some single) /\
  accepts Tuple oneNumber inside = false /\
  (forall r, countAt Tuple oneNumber [] inside r = Some single).
Proof.
  split; [reflexivity|]. split.
  - apply (curve_induction _ _ _ _ (fun _ => single)). intros [|n]; reflexivity.
  - split; [reflexivity|exact inside_count].
Qed.

(* Prove that the reported upper bound can exceed any fixed limit
   even among definitions already accepted by the totality check. *)
Corollary no_fixed_cap cap :
  exists r hi, cap < hi /\ countAt Number loose [] once r = Some (B 1 (Some hi)).
Proof.
  exists cap, (2 ^ cap). split; [|apply once_report].
  induction cap; simpl; lia.
Qed.

Print Assumptions declared_guess_fails.
Print Assumptions exact_curve.
Print Assumptions constant_candidate.
Print Assumptions ordinary_total.
Print Assumptions once_run.
Print Assumptions once_report.
Print Assumptions either_report.
Print Assumptions scope_and_counts.
Print Assumptions no_fixed_cap.
