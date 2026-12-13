(* Review 11 at 48ed0f7. Compare the original symbolic questions with
   their arithmetic refinement on the very same compiled bodies. *)
Require Import Core Relational Review8Checks Symbolic Safety Review9Checks
  CallPaths SharedWorlds PathLaws Review10Checks Feasibility.
From Coq Require Import List Arith Bool Lia NArith.
Import ListNotations.

Definition bad := Then (Lit (Tup [])) Inc.
Definition baseline e := decidePlan defaults (rawProgram e).
Definition V e := verify 0 Number signature [] e.
Definition plusOneB := LetIn (Lit (Num 1)) (AddVar 0).

(* The old arithmetic allowed impossible answers even without calls. *)
(* The baseline could answer that x+1 was zero. *)
Definition e1 := Then plusOneB (Cases signature bad Input).
Definition e1' := Then Inc (Cases signature bad Input).
Theorem call_free_recovered :
  (forall call env n, evalIn call env e1 (Num n) = evalIn call env e1' (Num n)) /\
  callFree e1 = true /\ covered e1 = true /\
  baseline e1 = None /\ decideOpen e1 = Some true /\ decideOpen e1' = Some true /\ V e1 = Some true.
Proof.
  split; [|repeat split; vm_compute; reflexivity].
  intros call env n. cbn [e1 e1' plusOneB evalIn addLocal nth_error ret bind append].
  rewrite Nat.add_1_r. reflexivity.
Qed.
(* In the zero arm the baseline could still treat x+x as nonzero. *)
Definition e2 := Cases signature (Then twiceInput (Cases signature Input bad)) Input.
Theorem zero_of_sum_recovered :
  (forall call env n, evalIn call env e2 (Num n) = evalIn call env (Cases signature Input Input) (Num n)) /\
  callFree e2 = true /\ baseline e2 = None /\ decideOpen e2 = Some true /\
  decideOpen (Cases signature Input Input) = Some true /\ V e2 = Some true.
Proof.
  split; [intros call env [|n]; reflexivity|repeat split; vm_compute; reflexivity].
Qed.

(* Argument spelling, including a call on a result of another call. *)
Definition gk a b := LetIn (Then a (Then Self FilterNum)) (Then b (Then Self Inc)).
Definition plusTwoA := Then Inc Inc.
Definition plusTwoB := LetIn (Lit (Num 2)) (AddVar 0).
Definition rebuiltSum := LetIn Input (Then rebuild (AddVar 0)).
Theorem original_key_spellings :
  (* x+1: Inc vs adding the literal 1 *)
  baseline (gk Inc Inc) = Some true /\ baseline (gk Inc plusOneB) = None /\
  (* x+2: two increments vs adding the literal 2 *)
  baseline (gk plusTwoA plusTwoA) = Some true /\ baseline (gk plusTwoA plusTwoB) = None /\
  (* x+x vs (pred x + 1)+x *)
  baseline (gk twiceInput twiceInput) = Some true /\ baseline (gk twiceInput rebuiltSum) = None /\
  (* a payload key works when spelled identically, not across Inc / +1 *)
  baseline (gk (Then Self FilterNum) (Then Self FilterNum)) = Some true /\
  baseline (gk (Then Inc (Then Self FilterNum)) (Then plusOneB (Then Self FilterNum))) = None.
Proof. vm_compute. repeat split. Qed.
Theorem normalized_key_spellings :
  proveAll [
    gk Inc plusOneB;
    gk plusTwoA plusTwoB;
    gk twiceInput rebuiltSum;
    gk (Then Inc (Then Self FilterNum)) (Then plusOneB (Then Self FilterNum));
    gk (Then (Then Self FilterNum) Inc) (Then (Then Self FilterNum) plusOneB);
    sumGuard; sameSum
  ] = true.
Proof. vm_compute. reflexivity. Qed.
Theorem key_spellings_same_runs call env x :
  evalIn call env (gk Inc plusOneB) x = evalIn call env (gk Inc Inc) x /\
  evalIn call env (gk plusTwoA plusTwoB) x = evalIn call env (gk plusTwoA plusTwoA) x.
Proof.
  split; destruct x as [n|xs]; try reflexivity;
    cbn [gk plusOneB plusTwoA plusTwoB evalIn addLocal nth_error ret bind append];
    rewrite ?Nat.add_1_r, ?(Nat.add_comm n 2); reflexivity.
Qed.

(* These tuple examples still encounter holes. *)
Definition firstElement := Then (All Input) (One Each).
Theorem accepted_but_unknown :
  accepts Number signature firstElement = true /\ V firstElement = Some true /\
  decideOpen firstElement = None /\ covered firstElement = false.
Proof. vm_compute. repeat split. Qed.
Definition hidden := Or (Then (Lit (Tup [])) Each) bad.
Theorem hole_hides_refutation :
  (forall call env x, evalIn call env hidden x = evalIn call env bad x) /\
  decideOpen hidden = None /\ decideOpen bad = Some false /\ V hidden = Some false.
Proof. split; [reflexivity|vm_compute; repeat split]. Qed.

(* The same opaque summary can stand for opposite definite verdicts. *)
Definition unpack xs := Then (Lit (Tup xs)) Each.
Example opaque_collision :
  same (unpack []) (unpack [1;2]) /\
  V (unpack []) = Some true /\ V (unpack [1;2]) = Some false.
Proof. split; [intros ctx x w; reflexivity|vm_compute; auto]. Qed.

Theorem more_laws :
  same (LetIn Input (Then (Var 0) Self)) Self /\ same (One Input) Input /\
  same (Then (Lit (Num 2)) Inc) (Lit (Num 3)) /\ same (AssertOne Input) Input.
Proof.
  repeat split; intros env x w.
  - cbn [compile compileWith]. rewrite view_pipe. cbn [view bindPath singleton].
    rewrite view_pipe. cbn [view bindPath singleton compile compileWith nth_error concatPath].
    now rewrite !concat_unit.
Qed.
(* Program-level agreement is enough for the verdict even when [same]
   fails on tuple inputs: a numeric case with equal constant arms. *)
Theorem constant_case trials :
  decideWith trials (Cases signature (Lit (Num 0)) (Lit (Num 0))) = decideWith trials (Lit (Num 0)).
Proof.
  unfold decideWith, decidePlan.
  assert (P : samePlan (program (Cases signature (Lit (Num 0)) (Lit (Num 0)))) (program (Lit (Num 0)))).
  { intro w. unfold program. rewrite !view_refine. cbn [rawProgram compile compileWith splitKey view].
    destruct (restrict w (Zero, Initial)); reflexivity. }
  now rewrite (proves_same _ _ P), (witness_same trials _ _ P).
Qed.

(* The first fallback counterexample, before and after normalization. *)
Definition fallback (d : expr -> option bool) e :=
  match d e with None => V e | r => r end.
Definition cross := Cases signature e1 guarded.
Example split_then_identity :
  same (Then cross Input) cross /\
  baseline cross = None /\ baseline (Then cross Input) = None /\
  fallback baseline cross = Some true /\ fallback baseline (Then cross Input) = None /\
  decideOpen cross = Some true /\ decideOpen (Then cross Input) = Some true.
Proof.
  split; [exact (proj1 (proj2 (path_units cross Number)))|].
  vm_compute. repeat split.
Qed.

(* A sharper boundary. Positive x implies 2*x >= 2. The remaining
   abstract questions can still let 2*x be exactly 3. *)
Definition atThree action :=
  Then twiceInput (Cases signature Input
    (Cases signature Input (Cases signature Input (Cases signature action Input)))).
Theorem parity_boundary :
  sameOpenRuns (atThree bad) (atThree Input) /\
  covered (atThree bad) = true /\ decideOpen (atThree bad) = None /\
  decideOpen (atThree Input) = Some true /\ V (atThree bad) = Some true.
Proof.
  split; [|vm_compute; repeat split].
  intros call n L. cbn [atThree twiceInput evalIn addLocal nth_error ret bind append].
  destruct (n+n) as [|[|[|[|k]]]] eqn:E; try reflexivity; lia.
Qed.

(* A whole-body fallback still loses the right unit even with arithmetic,
   on covered bodies. Either order of trying the two methods fails. *)
Definition parityCross := Cases signature guarded (atThree bad).
Example fallback_boundary :
  covered parityCross = true /\ covered (Then parityCross Input) = true /\
  decideOpen parityCross = None /\ decideOpen (Then parityCross Input) = None /\
  fallback decideOpen parityCross = Some true /\
  fallback decideOpen (Then parityCross Input) = None.
Proof. vm_compute. repeat split. Qed.

Theorem no_fallback (d : expr -> option bool) :
  (forall e, covered e = true -> V e = Some true -> d e = Some true) ->
  (forall e, covered e = true -> V e = None -> decideOpen e = None -> d e = None) ->
  ~ (forall e, d (Then e Input) = d e).
Proof.
  intros A N U. specialize (U parityCross).
  rewrite (A parityCross eq_refl eq_refl),
          (N (Then parityCross Input) eq_refl eq_refl eq_refl) in U.
  discriminate.
Qed.

Print Assumptions call_free_recovered.
Print Assumptions zero_of_sum_recovered.
Print Assumptions original_key_spellings.
Print Assumptions normalized_key_spellings.
Print Assumptions key_spellings_same_runs.
Print Assumptions accepted_but_unknown.
Print Assumptions hole_hides_refutation.
Print Assumptions opaque_collision.
Print Assumptions more_laws.
Print Assumptions constant_case.
Print Assumptions split_then_identity.
Print Assumptions parity_boundary.
Print Assumptions fallback_boundary.
Print Assumptions no_fallback.

(* The parity example strictly separates possible and feasible. *)
Example parity_gap :
  exists w, possible (rawProgram (atThree bad)) w /\
    ~ feasible (rawProgram (atThree bad)) w /\
    observePath (view w (rawProgram (atThree bad))) = Some false.
Proof.
  destruct parity_boundary as [_ [C [D [_ V0]]]].
  assert (U : universal (atThree bad)).
  { exact (verify_open _ _ _ _ _ V0 [] (Forall2_nil _)). }
  exact (proj1 (feasibility_gap _ _ C U) D).
Qed.

(* As in the review, count leaves separately from wall time. *)
Fixpoint links depth :=
  match depth with
  | 0 => Self
  | S d => Then Self (Then FilterNum (links d))
  end.
Example chain_cost :
  map (fun d => N.of_nat (leaves (program (links d)))) [2;4;6] =
  [138%N;930%N;5250%N].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions parity_gap.
Print Assumptions chain_cost.
