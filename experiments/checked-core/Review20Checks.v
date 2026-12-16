(* Review 20. Keep the concrete distinctions and the limits of the
   rewrite sweep here. SharingBoundary has the call-free separation. *)
Require Import Safety StreamBounds ContractLaws PathLaws DisciplineChecks
  Review12Checks Review18Checks SetCore.
Require CollectorCut.
From Coq Require Import List Bool Arith Lia.
Import ListNotations Repros.

Definition okS q e r := checkSets q [] Number e r.

(* Check that the new proof through the rules retains the exact public
   statements of the earlier circuit proofs. *)
Example direct_is_same_statement : True.
Proof.
  pose proof (set_typing_direct : ltac:(let t := type of set_typing_sound in exact t)) as _.
  pose proof (set_recursion_direct : ltac:(let t := type of set_recursion in exact t)) as _.
  exact I.
Qed.

(* At an invalid call contract the checker rejects every annotation.
   The two interfaces and the underlying judgments still differ. *)
Definition rawQ : spec := (Number, B 3 (Some 2)).
Example valid_needed_public :
  same_public rawQ Input (Fail Number) /\ ~ sameSet rawQ Input (Fail Number) /\
  ~ (setEqual rawQ Input (Fail Number) = true).
Proof.
  assert (N : ~ sameSet rawQ Input (Fail Number)).
  { intro H. pose proof (proj1 (H [] Zero) emit) as E. vm_compute in E. discriminate. }
  split; [apply invalid_public; reflexivity|]. split; [exact N|].
  intro E. apply N, setEqual_iff, E.
Qed.

Example invalid_still_distinct : ~ same_typings rawQ Input (Fail Number).
Proof.
  rewrite <- raw_typing_characterization. exact (proj1 (proj2 valid_needed_public)).
Qed.

(* Contexts can supply a tuple input or a local from an empty environment. *)
Example contexts_reach_rows :
  okS oneNum FilterNum oneNum = true /\ okS oneNum Input oneNum = true /\
  okS oneNum (Then t0 FilterNum) (Any,zero) = true /\ okS oneNum (Then t0 Input) (Any,zero) = false /\
  okS oneNum (LetIn z0 (LetIn t0 (Var 0))) (Tuple,single) = true /\
  okS oneNum (LetIn z0 (LetIn t0 (Var 1))) (Tuple,single) = false.
Proof. vm_compute. repeat split. Qed.

(* An interface observes classes, so two different positive numbers
   can be interchanged. It can also equate two uncertified searches. *)
Lemma same_class_values q : sameSet q n1 (Lit (Num 2)).
Proof. intros G x. apply alike_refl. Qed.
Lemma same_class_order q : sameSet q (Or n1 (Lit (Num 2))) (Or (Lit (Num 2)) n1).
Proof. intros G x. apply alike_refl. Qed.
Example same_class_different_order :
    run 1 (Or n1 (Lit (Num 2))) (Num 0) <>
    run 1 (Or (Lit (Num 2)) n1) (Num 0).
Proof. discriminate. Qed.
Definition safeUnproved := Then (Lit (Tup [1])) (Then Each (Cases s bad Input)).
Example unproved_runs :
  run 1 safeUnproved (Num 0) = ret (Num 0) /\ run 1 bad (Num 0) = Wrong.
Proof. split; vm_compute; reflexivity. Qed.
Lemma unproved_same_set : sameSet oneNum safeUnproved bad.
Proof.
  intros G x.
  assert (E : forall y, setCircuit oneNum safeUnproved G y =
    Scale (B 1 None) (Branch Reject (Branch (Read Zero) (Read Pos)))) by (intros []; reflexivity).
  assert (F : forall y, setCircuit oneNum bad G y = Reject) by (intros []; reflexivity).
  rewrite E, F. split; intro k; cbn; reflexivity.
Qed.
Lemma unproved_same_typings : same_typings oneNum safeUnproved bad.
Proof. apply (proj1 (raw_typing_characterization oneNum _ _)), unproved_same_set. Qed.

(* Both sorts of cutoff respect the single-answer contract. *)
Example cut_meets_single :
  meets oneNum Cut /\ meets oneNum (Give (Num 0) Cut) /\ meets oneNum (ret (Num 0)).
Proof. unfold meets, good, counted. cbn. repeat split; auto; try lia; intros []. Qed.

(* A static count of one alone cannot authorize the sharing rewrite.
   The call cuts after the first zero. Only the grouped spelling gets
   to send that zero to both consumers. *)
Example single_is_insufficient :
    SetTyped oneNum [] Number CollectorCut.loop oneNum /\
    evalIn (fun _ => Cut) [] (Then CollectorCut.loop (Or Input Input)) (Num 0)
      = Give (Num 0) (Give (Num 0) Cut) /\
    evalIn (fun _ => Cut) []
      (Or (Then CollectorCut.loop Input) (Then CollectorCut.loop Input)) (Num 0)
      = Give (Num 0) Cut.
Proof.
  split; [|split; reflexivity].
  pose proof (proj1 CollectorCut.approved) as H. rewrite set_decision in H. tauto.
Qed.

(* Schema 16 is conditional. The right side never invokes b. *)
Example schema16_is_conditional :
  ~ runsSame (One (Or (Fail Number) Input))
    (One (Or (Fail Number) (Then (Then (Fail Number) (Fail Number)) Input))).
Proof. intro E. specialize (E ret [] (Num 0)). discriminate. Qed.

Lemma rhs16 a b :
  runsSame (One (Or a (Then (Then a (Fail Number)) b))) (One a).
Proof.
  intros call env v. cbn [evalIn]. destruct (evalIn call env a v); reflexivity.
Qed.

(* Both mismatches of schema 16 really do agree dynamically. *)
Lemma when_misses_agree a b :
  (forall call env x, evalIn call env a x = Done -> evalIn call env b x = Done) ->
  runsSame (One (Or a b)) (One (Or a (Then (Then a (Fail Number)) b))).
Proof.
  intros H call env x. rewrite (rhs16 _ _ call env x).
  cbn [evalIn]. destruct (evalIn call env a x) eqn:E; try reflexivity.
  now rewrite (H _ _ _ E).
Qed.
Example both_instances :
  runsSame (One (Or Self (Then Self pick)))
    (One (Or Self (Then (Then Self (Fail Number)) (Then Self pick)))) /\
  runsSame (One (Or (Then Self pick) Self))
    (One (Or (Then Self pick) (Then (Then (Then Self pick) (Fail Number)) Self))).
Proof.
  split; apply when_misses_agree; intros call env x; cbn [evalIn].
  - intros ->. reflexivity.
  - destruct (call x) as [| | |[[|n]|ns] t]; simpl; congruence.
Qed.

(* A case split may change the scope or input of another term. *)
Example schema20_capture :
  evalIn ret [Num 8] (Then (TupleCases s Input Input) (Var 0)) (Tup [3]) = ret (Num 8) /\
  evalIn ret [Num 8] (TupleCases s (Then Input (Var 0)) (Then Input (Var 0))) (Tup [3]) = ret (Num 3).
Proof. split; reflexivity. Qed.
Example schema21_input :
  evalIn ret [] (LetIn (Cases s Input Input) Input) (Num 1) = ret (Num 1) /\
  evalIn ret [] (Cases s (LetIn Input Input) (LetIn Input Input)) (Num 1) = ret (Num 0).
Proof. split; reflexivity. Qed.

Print Assumptions valid_needed_public.
Print Assumptions invalid_still_distinct.
Print Assumptions contexts_reach_rows.
Print Assumptions same_class_values.
Print Assumptions same_class_order.
Print Assumptions same_class_different_order.
Print Assumptions unproved_runs.
Print Assumptions unproved_same_set.
Print Assumptions unproved_same_typings.
Print Assumptions cut_meets_single.
Print Assumptions single_is_insufficient.
Print Assumptions schema16_is_conditional.
Print Assumptions both_instances.
Print Assumptions schema20_capture.
Print Assumptions schema21_input.
