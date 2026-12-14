(* Regression proofs from REVIEW-14 at 57c6476 and the two open equality checks. *)
Require Import Core Erasure Sizes Relational Review7Checks Review8Checks Symbolic Safety Review9Checks CallPaths SharedWorlds
  PathLaws Review10Checks Feasibility Review11Checks ContractPaths ContractCheck ContractLaws
  Review12Checks StreamBounds StreamInclusion PrefixCoverage Review13Checks.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Definition qm := (Number, many).
Definition q1 := (Number, B 1 None).

(* ---- 1. Numeric-only answer to the author's challenge. ---- *)
Definition splitFive := Or (Cases s (Lit (Num 5)) N) (Cases s N (Lit (Num 5))).
Definition plainFive := Cases s (Lit (Num 5)) (Lit (Num 5)).

Lemma five_runs : runsSame splitFive plainFive.
Proof. intros call env [[|n]|xs]; reflexivity. Qed.
Lemma five_paths q : sameUsing (lookupFor q) splitFive plainFive.
Proof.
  intros ctx [k|] w; [|reflexivity].
  destruct k as [|[|m]|k|k|i j|k]; cbn; try reflexivity;
    destruct (w _) eqn:W; cbn; rewrite ?W; reflexivity.
Qed.

(* Both old components of equivalentFor hold in every context. *)
Theorem old_criterion_everywhere q c : context c ->
  runsSame (c splitFive) (c plainFive) /\
  sameUsing (lookupFor q) (c splitFive) (c plainFive).
Proof.
  intro C. split; [apply runs_context; auto using five_runs|].
  apply in_context_with; auto using five_paths.
Qed.
Lemma equal_all q c : context c -> allRunsEqual q (c splitFive) (c plainFive).
Proof. intros C call n _. apply runs_context; auto using five_runs. Qed.

Definition afterCall := fun e => Then Self (AssertOne e).
Definition beforeCall := fun e => Then e Self.
(* No tuple operation anywhere; same runs; same old observations. *)
Theorem numeric_boundary :
  context afterCall /\ context beforeCall /\
  streamProof qm (afterCall splitFive) = false /\
  prefixContract qm (afterCall splitFive) = None /\
  prefixContract qm (afterCall plainFive) = None /\
  checkContract qm (afterCall splitFive) = None /\
  checkContract qm (afterCall plainFive) = Some true /\
  prefixContract q1 (beforeCall splitFive) = None /\
  prefixContract q1 (beforeCall plainFive) = None /\
  checkContract q1 (beforeCall splitFive) = None /\
  checkContract q1 (beforeCall plainFive) = Some true.
Proof.
  split; [unfold afterCall; repeat constructor|].
  split; [unfold beforeCall; repeat constructor|].
  vm_compute. repeat split.
Qed.
(* Finite caps are rescued by the plan; and the pair is decided alone by the sweep. *)
Example numeric_boundary_capped :
  forallb (fun q => match checkContract q (afterCall splitFive), checkContract q (afterCall plainFive),
                         checkContract q (beforeCall splitFive), checkContract q (beforeCall plainFive) with
                    | Some true, Some true, Some true, Some true => negb (streamProof q (afterCall splitFive))
                    | _,_,_,_ => false end)
    [(Number,optional); (Number,single); (Number,B 0 (Some 3)); (Number,B 1 (Some 3))] = true /\
  sweep qm (AssertOne splitFive) = Some true /\ streamProof qm (AssertOne splitFive) = false.
Proof. vm_compute. repeat split. Qed.

(* Inc followed by predecessor. *)
Lemma incDec_id call env n : evalIn call env incDec (Num n) = ret (Num n).
Proof. reflexivity. Qed.
Theorem incDec_boundary :
  allRunsEqual q1 (Then incDec Self) Self /\
  samePlan (compileWith (lookupFor q1) (Then incDec Self) [] (Scalar Initial))
           (compileWith (lookupFor q1) Self [] (Scalar Initial)) /\
  checkContract q1 (Then incDec Self) = None /\ checkContract q1 Self = Some true /\
  checkContract q1 (Then Self incDec) = None /\
  checkContract qm (Then Self (AssertOne incDec)) = None /\
  checkContract qm (Then Self incDec) = Some true.
Proof.
  split.
  { intros call n _. cbn [evalIn]. rewrite incDec_id. cbn [ret bind]. apply append_done. }
  split.
  { intro w. unfold incDec. cbn [compileWith]. rewrite !view_pipe. cbn.
    rewrite ?view_pipe. cbn. rewrite ?concat_unit. reflexivity. }
  vm_compute. repeat split.
Qed.
Lemma safe_id (g : value -> trace) t :
  (forall n, g (Num n) = ret (Num n)) -> safe Number t -> bind t g = t.
Proof.
  intro G. induction t as [| | |v r IH]; cbn [bind safe]; auto; try contradiction.
  intros [H S]. destruct v as [n|xs]; [|contradiction]. rewrite G, (IH S). reflexivity.
Qed.
Theorem incDec_after :
  allRunsEqual q1 (Then Self incDec) Self /\ allRunsEqual qm (Then Self (AssertOne incDec)) Self.
Proof.
  split; intros call n L; cbn [evalIn]; destruct (L (Num n) I) as [S _];
    apply safe_id; auto; intro m; reflexivity.
Qed.

(* CPS makes these rewrites exact in the stream stage (not among the 13 laws). *)
Example cps_examples :
  forallb (fun q =>
    Bool.eqb (streamProof q (LetIn Self (Then (Var 0) Inc))) (streamProof q (Then Self Inc)) &&
    Bool.eqb (streamProof q (LetIn (Lit (Num 0)) (Then Self (AddVar 0)))) (streamProof q Self) &&
    Bool.eqb (streamProof q (Then Self (Cases s Input Input))) (streamProof q Self) &&
    Bool.eqb (streamProof q merged) (streamProof q separate))
   [qm; q1; (Number,optional); (Number,single); (Number,B 0 (Some 3))] = true.
Proof. vm_compute. reflexivity. Qed.

(* Stream analysis only approves. Both a sweep and trials can refute. *)
Example refuter :
  streamProof (Any,many) (Then Self Inc) = false /\
  sweep (Any,many) (Then Self Inc) = None /\
  checkContract (Any,many) (Then Self Inc) = Some false /\
  streamProof (Number, B 2 None) (One Self) = false /\
  checkContract (Number, B 2 None) (One Self) = Some false /\
  streamProof (Number, single) (Then Self Self) = true /\
  streamProof (Number, B 0 (Some 2)) (Then Self Self) = false /\
  checkContract (Number, B 0 (Some 2)) (Then Self Self) = Some false /\
  streamProof (Number, B 1 None) (Or Self Self) = true /\
  streamProof (Tuple, many) (Then Self (All Each)) = true /\
  streamProof (Tuple, many) (Then Self (Then (All Each) Each)) = false /\
  streamProof (Number, B 1 None) (Then Self (One (Or Input Self))) = true /\
  streamProof (Number, B 1 None) (Then Self (One (Or Self Input))) = true.
Proof. vm_compute. repeat split. Qed.

(* ---- 3. verify proves, checkContract unknown. ---- *)
Example verify_not_included :
  V parityCross = Some true /\ checkContract s parityCross = None /\
  V (afterwards (atThree bad)) = Some true /\ checkContract s (afterwards (atThree bad)) = None /\
  checkContract s A = None /\ checkContract s A' = Some true /\
  checkContract s E = None /\ checkContract s E' = Some true.
Proof. vm_compute. repeat split. Qed.

(* ---- 4. Round-13 items, restated against this commit. ---- *)
Example r13_flips :
  forallb (fun q => forallb (fun e =>
    match checkContract q e with Some true => true | _ => false end)
      [Self; Or Self Self; Or Input Self; Then Self Input; Or Self (Fail Number)])
    [(Number,many); (Number, B 1 None); (Any,many)] = true /\
  checkContract (Number,many) (Then Self Inc) = Some true /\
  checkContract (Number,many) (Then Self Self) = Some true /\
  coveredFor (Number,many) Self = false.
Proof. vm_compute. repeat split. Qed.

(* ---- 5. Stream/plan boundary at a finite cap: each stage proves one
   member; neither proves the composite. ---- *)
Definition viaTuple := fun e => Then firstElement (afterCall e).
Example stream_plan_boundary :
  checkContract capOne (afterCall splitFive) = Some true /\
  streamProof capOne (afterCall splitFive) = false /\
  checkContract capOne (afterCall plainFive) = Some true /\
  checkContract capOne (viaTuple splitFive) = None /\
  checkContract capOne (viaTuple plainFive) = Some true /\
  checkContract (Number,single) (viaTuple plainFive) = None /\
  checkContract (Number,single) (afterCall plainFive) = Some true.
Proof. vm_compute. repeat split. Qed.
Lemma viaTuple_runs q : context viaTuple /\ allRunsEqual q (viaTuple splitFive) (viaTuple plainFive).
Proof.
  assert (C : context viaTuple) by (unfold viaTuple, afterCall; repeat constructor).
  split; [exact C|now apply equal_all].
Qed.

(* ---- 6. A verdict cliff beside the cost cliff. ---- *)
Definition dep2 := One (Then Self (Then (AssertOne incDec) (Then Inc Self))).
Example dependent_variant :
  checkContract (Number, B 0 None) dep2 = None /\
  checkContract (Number, B 0 None) (One dependentCalls) = Some true /\
  checkContract (Number, B 0 (Some 3)) dep2 = Some true.
Proof. vm_compute. repeat split. Qed.

(* Every numeric answer to the first call makes the assertion the identity.
   Preserve Cut and the order of all prior answers. *)
Lemma dependent_bind call env s :
  safe Number s ->
  bind s (evalIn call env (Then (AssertOne incDec) (Then Inc Self))) =
  bind s (evalIn call env (Then Inc Self)).
Proof.
  induction s as [| | |v r IH]; cbn [safe bind]; auto.
  intros [H S]. destruct v; [|contradiction]. rewrite (IH S).
  f_equal. cbn [evalIn]. apply append_done.
Qed.
Theorem dependent_equal b : allRunsEqual (Number,b) dep2 (One dependentCalls).
Proof.
  intros call n L. unfold dep2, dependentCalls.
  change (first (bind (call (Num n)) (evalIn call [] (Then (AssertOne incDec) (Then Inc Self)))) =
          first (bind (call (Num n)) (evalIn call [] (Then Inc Self)))).
  f_equal. apply dependent_bind. exact (proj1 (L (Num n) I)).
Qed.

Lemma numeric_path_identity w read env p :
  safe Number (visible p) ->
  bindPath p (fun v => view w (compileWith read incDec env v)) = p.
Proof.
  induction p as [| | | |v p IH]; cbn [bindPath]; auto.
  intros [T S]. rewrite (IH S). destruct v as [j|]; [|contradiction].
  destruct j; reflexivity.
Qed.
Theorem incDec_everywhere b c : context c ->
  sameUsing (lookupFor (Number,b)) (c (Then Self incDec)) (c Self).
Proof.
  intro C. apply in_context_with; auto. intros env [k|] w; [|reflexivity].
  cbn [compileWith]. rewrite view_pipe. apply numeric_path_identity.
  unfold lookupFor. apply vsplit.
  - exact (proj1 (vread w Number b _)).
  - intro j. exact (proj1 (vread w Number b _)).
Qed.
Print Assumptions old_criterion_everywhere.
Print Assumptions numeric_boundary.
Print Assumptions numeric_boundary_capped.
Print Assumptions incDec_boundary.
Print Assumptions incDec_after.
Print Assumptions cps_examples.
Print Assumptions refuter.
Print Assumptions verify_not_included.
Print Assumptions r13_flips.
Print Assumptions stream_plan_boundary.
Print Assumptions viaTuple_runs.
Print Assumptions dependent_variant.
Print Assumptions dependent_equal.
Print Assumptions incDec_everywhere.
