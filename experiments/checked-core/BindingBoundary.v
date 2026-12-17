(* A counterexample to using the Or condition at a second binding.
   Each forgets that the literal tuple contains only 1. The checker
   therefore considers a branch giving two zeros as well as the real
   branch giving a single positive number. The two-zero branch satisfies
   shares, but taking just its first answer would change the count. *)
Require Import ContractLaws PathLaws DisciplineChecks Review12Checks
  Review18Checks ClassLaws SetCore.
From Coq Require Import List Arith.
Import ListNotations Repros.

Definition producer := Then (One (Then (Lit (Tup [1])) Each)) (Cases s (Or z0 z0) n1).
Definition three := Or z0 (Or z0 z0).
(* Return one zero if both locals are zero, three zeros otherwise. *)
Definition useBoth := Then (Var 0) (Then (AddVar 1) (Cases s z0 three)).
Definition reuse := reuseBinding producer useBoth.
Definition twice := repeatBinding producer useBoth.

Example producer_actual : forall call env v, evalIn call env producer v = ret (Num 1).
Proof. reflexivity. Qed.
Example same_results : runsSame reuse twice /\ runsSame reuse three.
Proof. split; intros call env v; reflexivity. Qed.

(* Repeating the same class twice adds the same counts whether the
   consumers are grouped or copied. First-answer priority is idempotent. *)
Lemma together_swap a b : together a b = together b a.
Proof.
  destruct a as [| |c [l u]], b as [| |d [m v]]; try reflexivity.
  assert (E : merge c d = merge d c) by
    (destruct c as [[| | |]|[| |]], d as [[| | |]|[| |]]; reflexivity).
  cbn [together]. rewrite E. unfold plus. cbn [lo hi]. rewrite Nat.add_comm.
  destruct u as [p|],v as [r|]; cbn [lift2]; try reflexivity. now rewrite (Nat.add_comm p r).
Qed.
Lemma distribute_repeat a b :
  together (together a b) (together a b) = together (together a a) (together b b).
Proof.
  rewrite (ClassLaws.together_assoc a b), (ClassLaws.together_assoc a a).
  now rewrite <- (ClassLaws.together_assoc b a), (together_swap b a), ClassLaws.together_assoc.
Qed.
Lemma shares_twice x : shares (Both (Read x) (Read x)).
Proof.
  intros f g F G.
  destruct (improves_both _ _ _ _ (improves_refl _ (F x)) (improves_refl _ (G x))) as [A B].
  split; intros k h K.
  - cbn [wire evalCircuit]. rewrite <- distribute_repeat. apply more_together; apply A,K.
  - cbn [wire scan]. rewrite !priority_same. apply B,K.
Qed.
Theorem producer_shareable : shareable producer.
Proof.
  split; [intros; rewrite producer_actual; reflexivity|]. intros q G x.
  change (shares (Scale single
    (Branch (Both (Read Zero) (Read Zero)) (Branch (Read Pos) (Read Pos))))).
  eapply shares_equiv; [apply alike_single|].
  apply shares_branch; [apply shares_twice|apply shares_branch; apply shares_read].
Qed.

(* Reuse loses the lower bound, while copying loses the upper bound.
   The directions are incomparable, even with no free locals or calls. *)
Example actual_bounds :
  setSummary oneNum [] Number reuse = Stream (Exact Zero) (B 2 (Some 3)) /\
  setSummary oneNum [] Number twice = Stream (Exact Zero) (B 3 (Some 6)).
Proof. split; reflexivity. Qed.

Definition atLeastThree : spec := (Number, B 3 None).
Definition atMostThree : spec := (Number, B 0 (Some 3)).
Example incomparable :
    lostApproval oneNum [] Number twice reuse = Some atLeastThree /\
    lostApproval oneNum [] Number reuse twice = Some atMostThree.
Proof. split; reflexivity. Qed.

Example reverse_verdict :
    checkSets oneNum [] Number twice atLeastThree = true /\
    checkSets oneNum [] Number reuse atLeastThree = false.
Proof. eapply lostApproval_witness. exact (proj1 incomparable). Qed.

(* Both summaries are too large to fit the bounded contracts in the
   sweep, which never asks for a lower bound above two. *)
Definition sampleClaims : list spec :=
  flat_map (fun t => map (fun b => (t, b))
    [zero; single; optional; many; B 0 (Some 2); B 1 None; B 2 (Some 2); B 1 (Some 2)])
    [Number; Tuple; Any].
Example sample_agrees :
  map (checkSets oneNum [] Number reuse) sampleClaims =
  map (checkSets oneNum [] Number twice) sampleClaims.
Proof. reflexivity. Qed.

Lemma reuse_loses_approval : ~ preservesSharing reuse twice.
Proof.
  intro H. destruct (sharing_in_context _ _ _ H here) as [_ [_ [_ V]]].
  specialize (V oneNum [] Number atLeastThree (proj1 reverse_verdict)).
  rewrite (proj2 reverse_verdict) in V. discriminate.
Qed.

Theorem no_general_arrow :
  ~ (forall p b, shareable p ->
    preservesSharing (reuseBinding p b) (repeatBinding p b)).
Proof. intro H. exact (reuse_loses_approval (H producer useBoth producer_shareable)). Qed.

Corollary producer_changes_under_one : ~ unchanged_by_one producer.
Proof. intro H. exact (reuse_loses_approval (second_binding _ _ H)). Qed.

Print Assumptions producer_actual.
Print Assumptions same_results.
Print Assumptions producer_shareable.
Print Assumptions actual_bounds.
Print Assumptions incomparable.
Print Assumptions reverse_verdict.
Print Assumptions sample_agrees.
Print Assumptions no_general_arrow.
Print Assumptions producer_changes_under_one.
