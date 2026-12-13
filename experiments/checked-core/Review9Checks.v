(* Regression checks and independent extensions of REVIEW-9 at 006ac13. *)
Require Import Core Erasure Checks Relational RankedCalls RankedChecks Review7Checks
  Review8Checks Symbolic Safety Batches BinaryCounts.
From Coq Require Import List Bool Arith Lia NArith.
Import ListNotations.

Definition chain := Then Self (Then FilterNum Self).
Theorem chain_safe : universal chain.
Proof. exact (acceptsIn_open Number signature [] [] chain (Forall2_nil _) eq_refl). Qed.

(* In every enumeration there is a branch where the first call is
   untracked or replies with a number of unknown magnitude. *)
Lemma assignment_none keys : forall test,
  (forall f, test f <> Some false) ->
  (forall f, (forall k, f k = None \/ f k = Some NumberDone) -> test f = None) ->
  assignments keys test = None.
Proof.
  induction keys as [|k rest IH]; intros test F N.
  - apply N. auto.
  - destruct (assignments (k::rest) test) as [[|]|] eqn:E; auto.
    + cbn [assignments] in E. rewrite every_true in E.
      specialize (E NumberDone).
      assert (A : assignments rest (fun f => test (assign k NumberDone f)) = None).
      { apply IH; auto. intros f H. apply N. intro j.
        unfold assign. destruct (j =? k); auto. }
      congruence.
    + apply assignments_witness in E as [f H]. contradiction (F f H).
Qed.

Theorem chain_unknown keys n : openAt keys chain n = None.
Proof.
  apply assignment_none.
  - intro f. unfold row, chain. cbn [analyze keyed]. unfold consult.
    destruct (f n) as [[]|]; discriminate.
  - intros f H. unfold row, chain. cbn [analyze keyed]. unfold consult.
    destruct (H n) as [E|E]; rewrite E; reflexivity.
Qed.

(* Inc and adding zero both produce PlainNum at an unsplit entry.
   A continuation requiring a predecessor can safely use only Inc
   across all numeric inputs. A join that sees the summary alone
   cannot make the distinction. *)
Definition plusZero := LetIn (Lit (Num 0)) (AddVar 0).
Definition requirePred := AssertOne (Cases signature (Fail Number) Input).
Example magnitude_lost calls :
  analyze calls Inc [] Entry = analyze calls plusZero [] Entry.
Proof. reflexivity. Qed.
Example magnitude_matters :
  universal (Then Inc requirePred) /\ ~ universal (Then plusZero requirePred).
Proof.
  split.
  - intros call L [n|xs] X; [|contradiction].
    change (meets signature (ret (Num n))).
    unfold meets, signature, good, counted, optional; simpl; intuition lia.
  - intro U. specialize (U (fun _ => Done) (fun _ _ => representative_legal Empty) (Num 0) I).
    exact (proj1 U).
Qed.

Theorem join_alone_insufficient (use : effect -> option bool) :
  ~ (forall e, use (analyze (fun _ => Unknown) e [] Entry) = Some true <->
              universal (Then e requirePred)).
Proof.
  intro E. destruct magnitude_matters as [A B]. apply B. apply E.
  rewrite <- magnitude_lost. now apply E.
Qed.
Print Assumptions acceptsIn_open.
Print Assumptions chain_safe.
Print Assumptions chain_unknown.
Print Assumptions join_alone_insufficient.

Definition constCases := Cases signature (Lit (Num 0)) (Lit (Num 0)).
Definition incDec := Then Inc (Cases signature (Fail Number) Input).
Definition eachDead := Or Input (Then (Lit (Tup [])) Each).
Example earlier_leaks :
  verify 0 Number oneNumber [] constCases = Some true /\
  verify 0 Number oneNumber [] incDec = Some true /\
  verify 0 Number oneNumber [] eachDead = Some true /\
  verify 0 Number signature [] (Then Inc requirePred) = Some true /\
  verify 0 Number signature [] (Then plusZero requirePred) = Some false /\
  count Any eachDead 4 = Count 1%N.
Proof. repeat split; reflexivity. Qed.
Example predecessors call env n :
  evalIn call env incDec (Num n) = ret (Num n) /\
  evalIn call env (Then Inc requirePred) (Num n) = ret (Num n).
Proof. split; reflexivity. Qed.

Example sharing_and_contract :
  verify 0 Number signature [] chain = Some true /\
  verify 0 Number signature [] (Then Inc Self) = Some true /\
  verify 0 Number signature [] merged = Some true /\
  verify 0 Number signature [] (guardedUse Self) = Some true /\
  verify 0 Number signature [] (guardedUse atZero) = Some false /\
  verify 0 Number signature [] probe = Some false /\
  count Any probe 2 = Count 1%N.
Proof. repeat split; reflexivity. Qed.

(* A whole-body disjunction of earlier passes would fail here. *)
Definition mixedProof := Then incDec (guardedUse Self).
Example joint_success :
  accepts Number signature mixedProof = false /\
  openCheck 0 mixedProof = None /\
  sweep signature mixedProof = None /\
  verify 0 Number signature [] mixedProof = Some true.
Proof. repeat split; reflexivity. Qed.

Definition doubling := Cases (Number,many) (Lit (Num 0)) (Or Self Self).
Theorem doubling_binary n : compact Number doubling n = Some (2 ^ N.of_nat n)%N.
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (addBinary (binaryHistory Number doubling (S n) n)
                    (binaryHistory Number doubling (S n) n) = Some (2 ^ N.of_nat (S n))%N).
  cbn [binaryHistory]. unfold compact in IH.
  rewrite Nat.eqb_refl, IH. unfold addBinary. f_equal.
  rewrite Nat2N.inj_succ, N.pow_succ_r'. lia.
Qed.
Theorem doubling_count n : count Number doubling n = Count (2 ^ N.of_nat n)%N.
Proof. unfold count. now rewrite doubling_binary. Qed.
Example thousand :
  count Number doubling 1000 = Count (2 ^ 1000)%N.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions earlier_leaks.
Print Assumptions sharing_and_contract.
Print Assumptions joint_success.
Print Assumptions doubling_count.
Print Assumptions thousand.

(* The ordered domain itself still satisfies these laws from the review. *)
Theorem assoc_laws a b c :
  equivalent (Then (Then a b) c) (Then a (Then b c)) /\
  equivalent (Or (Or a b) c) (Or a (Or b c)).
Proof.
  split; intros calls ctx t; cbn [analyze]; [apply sequence_assoc|apply choice_assoc].
Qed.
Lemma takeFirst_idem a : takeFirst (takeFirst a) = takeFirst a.
Proof. destruct a; reflexivity. Qed.
Lemma exactlyOne_idem a : exactlyOne (exactlyOne a) = exactlyOne a.
Proof. destruct a as [| | | |t [| | | |u r]]; reflexivity. Qed.
Theorem idempotence e :
  equivalent (One (One e)) (One e) /\ equivalent (AssertOne (AssertOne e)) (AssertOne e) /\
  equivalent (One (AssertOne e)) (AssertOne e) /\ equivalent (LetIn e (Var 0)) e.
Proof.
  repeat split; intros calls ctx t; cbn [analyze].
  - apply takeFirst_idem.
  - apply exactlyOne_idem.
  - destruct (analyze calls e ctx t) as [| | | |u [| | | |v r]]; reflexivity.
  - change (sequence (analyze calls e ctx t) unitEffect = analyze calls e ctx t).
    apply sequence_unit.
Qed.
Theorem congruence a a' b b' q : equivalent a a' -> equivalent b b' ->
  equivalent (Then a b) (Then a' b') /\ equivalent (Or a b) (Or a' b') /\
  equivalent (LetIn a b) (LetIn a' b') /\ equivalent (One a) (One a') /\
  equivalent (All a) (All a') /\ equivalent (AssertOne a) (AssertOne a') /\
  equivalent (Cases q a b) (Cases q a' b').
Proof.
  intros A B. repeat split; intros calls ctx t; cbn [analyze]; rewrite ?A, ?B; auto.
  - apply sequence_ext. intro u. apply B.
  - apply sequence_ext. intro u. apply B.
  - destruct t as [|[|k]| |]; auto.
Qed.

(* They do not automatically transfer to mixed proof search. *)
Theorem mixed_boundary :
  equivalent (Then mixedProof Input) mixedProof /\
  (forall fixed d x, runIn fixed d (Then mixedProof Input) x = runIn fixed d mixedProof x) /\
  verify 0 Number signature [] mixedProof = Some true /\
  verify 0 Number signature [] (Then mixedProof Input) = None.
Proof.
  split; [exact (proj1 (proj2 (units mixedProof Number)))|].
  split; [|split; reflexivity]. apply run_congruence.
  intros call env x. change (bind (evalIn call env mixedProof x) ret = evalIn call env mixedProof x).
  apply bind_identity.
Qed.

(* Reuse the all-input prefix proof for progress. Each input can
   produce a different complete batch, including a batch of size zero. *)
Theorem swept_repetition u b g : sweep (u,b) g = Some true ->
  forall n k, safe u (run k (Or g Self) (Num n)) /\
    size (run k (Or g Self) (Num n)) = k * size (prefix g n).
Proof.
  rewrite sweep_true. intros A n k. destruct (A n) as [C [S0 _]].
  induction k as [|k [P M]]; [simpl; auto|].
  change (safe u (append (evalIn (run k (Or g Self)) [] g (Num n))
                          (run k (Or g Self) (Num n))) /\
          size (append (evalIn (run k (Or g Self)) [] g (Num n))
                       (run k (Or g Self) (Num n))) = S k * size (prefix g n)).
  rewrite <- (complete_final _ _ C (eval_mono g stop (run k (Or g Self))
    (fun _ => fill _) [] (Num n))).
  split; [now apply append_safe|]. rewrite complete_append_size, M; auto.
Qed.
Example sweep_guards :
  sweep oneNumber constCases = Some true /\
  sweep oneNumber incDec = Some true /\
  sweep oneNumber widenedGuard = Some true /\
  sweep oneNumber (One (Or Input Self)) = Some true /\
  sweep oneNumber collector = None.
Proof. repeat split; reflexivity. Qed.

Print Assumptions assoc_laws.
Print Assumptions idempotence.
Print Assumptions congruence.
Print Assumptions mixed_boundary.
Print Assumptions swept_repetition.
Print Assumptions sweep_guards.
