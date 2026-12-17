(* Review 21. Concrete boundaries of the sharing laws. The large finite
   sweep remains optional. The proofs in SetSharing and SetBinding use
   neither the operand pool nor the sampled traces. *)
Require Import Safety StreamBounds ContractLaws PathLaws DisciplineChecks
  Review12Checks Review18Checks SharingBoundary SetCore.
From Coq Require Import List Arith Lia.
Import ListNotations Repros.

(* Finding 1. This predicate is a semantic specification. No decision
   procedure for it is assumed. It meets the soundness premise of
   forced_rejection, so accepting copied rules out interface stability. *)
Definition oneAtDepthOne e := forall n, meets (Any,single) (run 1 e (Num n)).
Lemma one_answer v : meets (Any,single) (ret v).
Proof. unfold meets, good, counted. cbn. repeat split; auto; try lia; intros []. Qed.
Lemma copied_meets_claim : oneAtDepthOne copied.
Proof. intros [|[|n]]; apply one_answer. Qed.
Theorem semantic_not_stable q :
  ~ (forall e f, sameSet q e f -> oneAtDepthOne e -> oneAtDepthOne f).
Proof.
  intro S. exact (forced_rejection q oneAtDepthOne (fun _ T => T) S copied_meets_claim).
Qed.

(* The producers agree at zero. The one positive class hides which
   producer gives zero at 1 and which one gives zero from 2 onwards. *)
Example d_table n :
  (run 1 d (Num n), run 1 flipped (Num n)) =
    match n with
    | 0 => (ret (Num 0), ret (Num 0))
    | 1 => (ret (Num 0), ret (Tup []))
    | _ => (ret (Tup []), ret (Num 0))
    end.
Proof. destruct n as [|[|n]]; reflexivity. Qed.

(* Finding 2. Both sharing laws apply to d directly. *)
Lemma stable_d : unchanged_by_one d.
Proof. unfold d, t0. repeat apply stable_cases; try apply stable_input; apply stable_lit. Qed.
Lemma shareable_d : shareable d.
Proof. exact (unchanged_shareable _ stable_d). Qed.
Theorem plain_sharing b c :
    preservesSharing (Then d (Or b c)) (Or (Then d b) (Then d c)).
Proof. apply share_then, shareable_d. Qed.
Example plain_copy_rejected :
  okS oneNum (Then d (Or keepNum keepEmpty)) (Any,single) = true /\
  okS oneNum (Or (Then d keepNum) (Then d keepEmpty)) (Any,single) = false.
Proof. split; reflexivity. Qed.

Definition uses2 := Or (Then (Var 0) keepNum) (Then (Var 1) keepEmpty).
Lemma twice_runs :
  runsSame (reuseBinding d uses2) (repeatBinding d uses2) /\
  runsSame (reuseBinding (One d) uses2) (repeatBinding (One d) uses2).
Proof.
  split; [apply (proj1 (second_binding _ _ stable_d))|
    apply (proj1 (second_binding _ _ (collector_suffices _ d first_collector)))].
Qed.
Example twice_verdicts :
  okS oneNum (reuseBinding d uses2) (Any,single) = true /\
  okS oneNum (repeatBinding d uses2) (Any,single) = false /\
  okS oneNum (reuseBinding (One d) uses2) (Any,single) = true /\
  okS oneNum (repeatBinding (One d) uses2) (Any,single) = false.
Proof. repeat split; reflexivity. Qed.

(* The general law speaks about every valid output claim in every
   context. Here the executable comparison confirms the direction. *)
Example twice_direction :
  lostApproval oneNum [] Number (repeatBinding d uses2) (reuseBinding d uses2) = None /\
  lostApproval oneNum [] Number (reuseBinding d uses2) (repeatBinding d uses2) =
    Some (Any,B 1 None).
Proof. split; reflexivity. Qed.

(* Index 0 of p refers to the outer 2. Unshifted, the second copy
   reads 3 instead. This changes the result even with a collector. *)
Example capture :
  let p := One (AddVar 0) in
  evalIn ret [Num 2] (reuseBinding p (Var 0)) (Num 1) = ret (Num 3) /\
  evalIn ret [Num 2] (repeatBinding p (Var 0)) (Num 1) = ret (Num 3) /\
  evalIn ret [Num 2] (LetIn p (LetIn p (Var 0))) (Num 1) = ret (Num 4).
Proof. repeat split; reflexivity. Qed.

(* A count comparison alone would miss a change of shape, or a new
   fault. A malformed call contract approves no result on either side. *)
Example approval_edges :
  lostApproval oneNum [] Number Input t0 = Some (Number,B 1 None) /\
  lostApproval oneNum [] Number (Fail Number) Each = Some (Number,zero) /\
  lostApproval (Any,B 3 (Some 2)) [] Number Input Each = None /\
  lostApproval oneNum [] Number Each Input = None.
Proof. repeat split; reflexivity. Qed.

(* Finding 4. The lower bound applies on normal exhaustion. A cutoff
   does not excuse exceeding the upper bound or hitting a fault. *)
Example guarantee_shape :
  meets (Number,single) Cut /\
  ~ meets (Number,single) (Give (Num 0) (Give (Num 0) Cut)) /\
  meets (Number, B 2 (Some 2)) (Give (Num 0) Cut) /\
  ~ meets (Number, B 2 (Some 2)) (ret (Num 0)) /\
  ~ meets (Number,single) Wrong.
Proof.
  unfold meets, good, counted. cbn. repeat split; auto; try lia; try (intros []);
    intro H; cbn in H; intuition (try discriminate; try lia).
Qed.

Print Assumptions copied_meets_claim.
Print Assumptions semantic_not_stable.
Print Assumptions d_table.
Print Assumptions stable_d.
Print Assumptions shareable_d.
Print Assumptions plain_sharing.
Print Assumptions plain_copy_rejected.
Print Assumptions twice_runs.
Print Assumptions twice_verdicts.
Print Assumptions twice_direction.
Print Assumptions capture.
Print Assumptions approval_edges.
Print Assumptions guarantee_shape.
