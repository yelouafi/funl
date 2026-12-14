(* Positive derivations, useful failures and counterexamples to stronger
   rewrite principles. Every observation uses the existing evaluator. *)
Require Import Core Symbolic Safety StreamBounds ContractCheck ContractLaws
  Discipline ValueSubstitution EffectOrder Principal Composition DisciplineLaws.
From Coq Require Import List Lia.
Import ListNotations.

Definition oneNum := (Number,single).
Definition twoNums := (Number,B 2 (Some 2)).
Definition pairOfAnswers := Or (Lit (Num 1)) (Lit (Num 2)).
Definition mixedAnswers := Or (Lit (Num 1)) (Lit (Tup [])).

(* Proof by the rules alone. No common shape is chosen for both arms. *)
Definition afterFilter y :=
  match y with Number => emit Number | Tuple => Silent
  | Any => scale optional (emit Number) end.
Example filter_direct q :
  Typed q [] Number (Then mixedAnswers FilterNum) oneNum.
Proof.
  unfold Typed. apply DThen with (h := afterFilter).
  - apply DOr with (p := emit Number) (r := Silent).
    + exact (DLit q [] Number (Num 1) afterFilter).
    + exact (DLit q [] Number (Tup []) afterFilter).
  - intros [| |]; [exact (DKeep q [] emit)|exact (DDrop q [] emit)|exact (DFilter q [] emit)].
Qed.

(* Even the best sound ordinary intermediate shape and interval cannot
   recover a positive lower bound by multiplication on this example.
   The intermediate shape must include the tuple, which the filter drops. *)
Theorem no_positive_split q u d t c :
  Typed q [] Number mixedAnswers (u,d) -> Typed q [] u FilterNum (t,c) ->
  lo (times d c) = 0.
Proof.
  intros A B.
  pose proof (typing_sound _ _ _ _ _ A _ (stop_legal q) [] (Num 0) (Forall2_nil _) I)
    as [[_ [T _]] _].
  pose proof (typing_sound _ _ _ _ _ B _ (stop_legal q) [] (Tup []) (Forall2_nil _) T)
    as [_ [L _]].
  specialize (L I). simpl in L. simpl. nia.
Qed.

Example checked_interfaces :
  checkThen oneNum [] Number pairOfAnswers Inc twoNums oneNum = true /\
  checkThen oneNum [] Number pairOfAnswers Inc oneNum oneNum = false /\
  checkClaim oneNum [] Number (Then pairOfAnswers Inc) twoNums = true /\
  checkClaim oneNum [] Number (Then pairOfAnswers Inc) (Tuple,many) = false /\
  checkClaim oneNum [] Number (Then pairOfAnswers Inc) (Any,many) = true /\
  checkClaim oneNum [] Tuple (All (Then Each Inc)) (Tuple,single) = true.
Proof. repeat split. Qed.

Example share_one_value q :
  Typed q [] Number (LetIn pairOfAnswers (Then (Var 0) (AddVar 0))) twoNums.
Proof.
  change twoNums with (Number, times (B 2 (Some 2)) single).
  apply let_cut with (u := Number); apply decide_typing; reflexivity.
Qed.

(* Replacing a search by its text would run both choices independently. *)
Example sharing_matters :
  evalIn stop [] (LetIn pairOfAnswers (Or (Var 0) (Var 0))) (Num 0) =
    items [1;1;2;2] /\
  evalIn stop [] (Or pairOfAnswers pairOfAnswers) (Num 0) =
    items [1;2;1;2].
Proof. split; reflexivity. Qed.

Definition nestedLocal := LetIn (Lit (Num 2)) (Then (Var 0) (AddVar 1)).
Definition putBack := TupleCases (Tuple,single) Input (Then (ConsVar 0) (ConsVar 1)).
Example under_binders q :
  Typed q [] Number (substValues (replace (Num 5)) nestedLocal) oneNum /\
  evalIn stop [] (substValues (replace (Num 5)) nestedLocal) (Num 0) = ret (Num 7) /\
  Typed q [] Tuple (substValues (replace (Num 5)) putBack) (Tuple,single) /\
  evalIn stop [] (substValues (replace (Num 5)) putBack) (Tup [2;3]) = ret (Tup [5;2;3]).
Proof.
  split; [apply substitute_value with (t := Number); [apply decide_typing; reflexivity|exact I]|].
  split; [reflexivity|]. split; [|reflexivity].
  apply substitute_value with (t := Number); [apply decide_typing; reflexivity|exact I].
Qed.

Example narrowing_local q :
  Typed q [Any] Number (Then (Var 0) FilterNum) (Number,optional) /\
  Typed q [] Number (substValues (replace (Num 4)) (Then (Var 0) FilterNum)) oneNum /\
  ~ Typed q [Any] Number (Then (Var 0) FilterNum) oneNum.
Proof. rewrite <- !decide_typing. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.

Example recursive_claim :
  Typed oneNum [] Number Examples.countUp oneNum /\
  Typed oneNum [] Number Self oneNum /\
  (forall depth, run depth Self (Num 0) = Cut).
Proof.
  rewrite <- !decide_typing. split; [reflexivity|]. split; [reflexivity|].
  induction depth; auto.
Qed.

Definition fault := Then (Lit (Tup [])) Inc.
Definition hiddenFault := One (Or Input fault).
Definition discardAfter e := Then e (Fail Number).

(* Equal observations need not give interchangeable typings. In particular
   One is conservative about a tail that its first success can hide. *)
Theorem hidden_tail :
  runsSame hiddenFault Input /\
  Typed oneNum [] Number Input oneNum /\
  ~ Typed oneNum [] Number hiddenFault oneNum /\
  checkContract oneNum hiddenFault = Some true.
Proof.
  split; [intros call env v; reflexivity|]. rewrite <- !decide_typing.
  split; [reflexivity|]. split; [discriminate|reflexivity].
Qed.
Example complete_but_untypable :
  runsSame (discardAfter hiddenFault) (Fail Number) /\
  ~ Typed oneNum [] Number (discardAfter hiddenFault) (Number,zero) /\
  Typed oneNum [] Number (Fail Number) (Number,zero).
Proof.
  split; [apply right_zero_iff; intros; exact I|].
  rewrite <- !decide_typing. split; [discriminate|reflexivity].
Qed.
Example cutoff_and_fault :
  evalIn stop [] (discardAfter Self) (Num 0) = Cut /\
  evalIn stop [] (discardAfter fault) (Num 0) = Wrong /\
  evalIn stop [] (Fail Number) (Num 0) = Done /\
  Typed oneNum [] Number (discardAfter Self) (Number,zero) /\
  ~ Typed oneNum [] Number (discardAfter fault) (Number,zero).
Proof. rewrite <- !decide_typing. repeat split; discriminate. Qed.

(* Ordered choice, sequencing and distribution over consumers. *)
Example invalid_equations :
  ~ runsSame pairOfAnswers (Or (Lit (Num 2)) (Lit (Num 1))) /\
  ~ runsSame (Then Inc (Lit (Num 1))) (Then (Lit (Num 1)) Inc) /\
  ~ runsSame (Then pairOfAnswers (Or Input (Lit (Num 0))))
             (Or (Then pairOfAnswers Input) (Then pairOfAnswers (Lit (Num 0)))).
Proof.
  repeat split; intro E; specialize (E stop [] (Num 0)); discriminate.
Qed.

Print Assumptions filter_direct.
Print Assumptions no_positive_split.
Print Assumptions checked_interfaces.
Print Assumptions share_one_value.
Print Assumptions sharing_matters.
Print Assumptions under_binders.
Print Assumptions narrowing_local.
Print Assumptions recursive_claim.
Print Assumptions hidden_tail.
Print Assumptions complete_but_untypable.
Print Assumptions cutoff_and_fault.
Print Assumptions invalid_equations.

Example invalid_annotation :
  let impossible := (Number,B 2 (Some 1)) in
  checkClaim impossible [] Number Self impossible = true /\
  checkAnnotation impossible [] Number Self impossible = false.
Proof. split; reflexivity. Qed.

(* The old pipeline can obtain additional proofs from the sweep or plan.
   hidden_tail above witnesses strict inclusion on the common interface. *)
Theorem frozen_includes q e :
  Typed q [] Number e q -> checkContract q e = Some true.
Proof.
  intro D. apply stream_exact in D.
  unfold checkContract, checkWith, usingProof, proofFor. rewrite D.
  destruct (sweep q e) as [[|]|] eqn:S; try reflexivity.
  pose proof (sweep_evidence q e) as F. rewrite S in F.
  exfalso. exact (counter_fails q e F (stream_obligation q e D)).
Qed.
Print Assumptions invalid_annotation.
Print Assumptions frozen_includes.

(* Why principal requires monotonicity. Giving useful evidence only for
   Any lets a derivation improve by forgetting that its value is numeric.
   This cannot happen to a table inferred for an actual continuation. *)
Definition backwardsTable t := match t with
  | Any => Stream Number single
  | _ => Unproved
  end.
Example monotonicity_needed q :
  ~ monotone backwardsTable /\
  Derive q [] Number (One Input) backwardsTable (Stream Number single) /\
  transfer q (One Input) [] Number backwardsTable = Unproved.
Proof.
  split; [intro M; specialize (M Number Any eq_refl); discriminate|].
  split; [|reflexivity].
  apply DOne with (p := Stream Any single).
  eapply DSub; [apply DInput|reflexivity].
Qed.

Theorem inferred_monotone q G e k : monotone k ->
  monotone (fun y => transfer q e G y k).
Proof.
  intros M x y N.
  pose proof (most_precise _ _ _ _ _ _ (synthesis q e G y k)
    G Local x k (identity_typed G) N M) as P.
  now rewrite (subst_identity e Local (fun i => eq_refl)) in P.
Qed.
Print Assumptions monotonicity_needed.
Print Assumptions inferred_monotone.
