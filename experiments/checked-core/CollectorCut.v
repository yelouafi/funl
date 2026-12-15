(* A single guaranteed answer on exhaustion does not imply exhaustion.
   Use each expression as the body of its own recursive definition. *)
Require Import Safety StreamBounds DisciplineChecks SetCore.
From Coq Require Import List.
Import ListNotations.

Definition loop := Then (Lit (Num 0)) (Or Input (Then Self (Fail Number))).
Example approved :
  checkSets oneNum [] Number loop oneNum = true /\
  checkSets oneNum [] Number (One loop) oneNum = true /\
  checkSets oneNum [] Number (AssertOne loop) oneNum = true.
Proof. vm_compute. repeat split. Qed.
Example same_interface G a :
  alike (setCircuit oneNum (One loop) G a) (setCircuit oneNum loop G a) /\
  alike (setCircuit oneNum (AssertOne loop) G a) (setCircuit oneNum loop G a).
Proof.
  eapply one_answer_collectors; reflexivity.
Qed.
Theorem runs_different n :
    run (S n) loop (Num 0) = Give (Num 0) Cut /\
    run (S n) (One loop) (Num 0) = Give (Num 0) Done /\
    run (S n) (AssertOne loop) (Num 0) = Cut.
Proof.
  induction n; [repeat split; reflexivity|].
  destruct IHn as [A [B C]]. unfold run in *.
  cbn [runIn loop evalIn] in A,C |- *.
  rewrite !bind_ret in A,C |- *. repeat rewrite bind_ret.
  rewrite A,C. repeat split; reflexivity.
Qed.

Theorem public_agreement :
  same_public oneNum (One loop) loop /\
  same_public oneNum (AssertOne loop) loop.
Proof.
  split; apply (proj1 (public_characterization oneNum _ _ eq_refl));
    apply setEqual_iff; intros G x; apply same_interface.
Qed.

(* Even at the same legal implementation of Self, agreement in every
   public typing context need not give the same execution. *)
Theorem same_typings_different_runs :
  same_typings oneNum (One loop) loop /\
  exists call, legalFor oneNum call /\
    evalIn call [] (One loop) (Num 0) <> evalIn call [] loop (Num 0).
Proof.
  split.
  - apply (proj1 (typing_characterization oneNum _ _ eq_refl)).
    intros G x. apply same_interface.
  - exists (fun _ => Cut). split; [intros v _; apply cut_good|discriminate].
Qed.
Print Assumptions same_typings_different_runs.
Print Assumptions approved.
Print Assumptions runs_different.
Print Assumptions public_agreement.
