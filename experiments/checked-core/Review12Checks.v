(* Regression tests from REVIEW-12, followed by tests of the combined checker. *)
Require Import Core Relational Review8Checks Symbolic Safety Review9Checks CallPaths SharedWorlds
  PathLaws Review10Checks Feasibility Review11Checks ContractPaths ContractCheck ContractLaws.
From Coq Require Import List Arith Bool Lia NArith.
Import ListNotations.

Definition N := Fail Number.
Definition s := signature.

(* ---- 0. REVIEW-11 items against this commit: what flipped. ---- *)
Example r11_flips :
  decideOpen e1 = Some true /\ decideOpen e2 = Some true /\
  decideOpen (gk Inc plusOneB) = Some true /\ decideOpen (gk plusTwoA plusTwoB) = Some true /\
  decideOpen (gk twiceInput rebuiltSum) = Some true /\
  decideOpen (gk (Then Inc (Then Self FilterNum)) (Then plusOneB (Then Self FilterNum))) = Some true /\
  decideOpen sumGuard = Some true /\
  (* unchanged *)
  decideOpen firstElement = None /\ decideOpen hidden = None /\ decideOpen bad = Some false.
Proof. vm_compute. repeat split. Qed.

(* ---- 1c. The contextual laws are theorems about the checker run. ---- *)
Theorem laws_for_decideOpen c e : context c ->
  decideOpen (c (Then e Input)) = decideOpen (c e) /\
  decideOpen (c (Or e (Fail Number))) = decideOpen (c e) /\
  decideOpen (c (LetIn e (Var 0))) = decideOpen (c e).
Proof.
  intro C. destruct (path_units e Number) as [_ [R [O [_ [Lt _]]]]].
  split; [|split]; apply verdict_in_context; assumption.
Qed.

(* ---- 3b. Next gaps on covered bodies, each with equal open runs. ---- *)
Definition oneArm body := LetIn Input (Cases s N (Cases s body N)).

(* (i) In the arm x = 1, a call on x and a call on the literal 1. *)
Definition A  := oneArm (LetIn (Then (Var 0) (Then Self FilterNum)) (Then (Lit (Num 1)) (Then Self Inc))).
Definition A' := oneArm (LetIn (Then (Var 0) (Then Self FilterNum)) (Then (Var 1) (Then Self Inc))).
Theorem known_one_not_constant :
  sameOpenRuns A A' /\ covered A = true /\ covered A' = true /\
  decideOpen A = None /\ decideOpen A' = Some true /\ V A = None.
Proof.
  split; [|vm_compute; repeat split].
  intros call n L. destruct n as [|[|n]]; reflexivity.
Qed.

(* (ii) The fact x = 1 does not reach a later test on 2x - 2. *)
Definition T1 last :=
  oneArm (Then (Var 0) (Then twiceInput (Cases s bad (Cases s bad (Cases s Input last))))).
Theorem fact_not_propagated :
  sameOpenRuns (T1 bad) (T1 Input) /\ covered (T1 bad) = true /\ callFree (T1 bad) = true /\
  decideOpen (T1 bad) = None /\ decideOpen (T1 Input) = Some true /\ V (T1 bad) = Some true.
Proof.
  split; [|vm_compute; repeat split].
  intros call n L. destruct n as [|[|n]]; reflexivity.
Qed.

(* (iii) The author's question. x = 1, y = f(x) is a number and y = 1.
   Each test is feasible and so is the path. A call on y is then a call
   on x, already seen to return a number; the abstract world may still
   answer it with a tuple. *)
Definition yArm inner :=
  Then (Var 0) (Then Self (Then FilterNum (LetIn Input (Cases s N (Cases s inner N))))).
Definition E  := oneArm (yArm (Then (Var 0) (Then Self Inc))).
Definition E' := oneArm (yArm (Then (Var 1) (Then Self Inc))).
Theorem calls_disagree_on_equal_numbers :
  sameOpenRuns E E' /\ covered E = true /\ covered E' = true /\
  decideOpen E = None /\ decideOpen E' = Some true /\ V E = None.
Proof.
  split; [|vm_compute; repeat split].
  intros call n L. pose proof (L (Num 1) I) as M.
  destruct n as [|[|n]]; try reflexivity.
  unfold E, E', oneArm, yArm, s, N. simpl.
  destruct (call (Num 1)) as [| | |[[|[|m]]|xs] [| | |v r]] eqn:C; simpl; rewrite ?C; try reflexivity;
    exfalso; unfold meets, signature, good, counted, optional in M; simpl in M; lia.
Qed.

(* (iv) Divisibility beyond parity: 3x = 4. *)
Definition triple := LetIn Input (Then twiceInput (AddVar 0)).
Definition atFour a :=
  Then triple (Cases s Input (Cases s Input (Cases s Input (Cases s Input (Cases s a Input))))).
Theorem divisibility :
  sameOpenRuns (atFour bad) (atFour Input) /\ covered (atFour bad) = true /\
  decideOpen (atFour bad) = None /\ decideOpen (atFour Input) = Some true /\ V (atFour bad) = Some true.
Proof.
  split; [|vm_compute; repeat split].
  intros call n L. cbn [atFour triple twiceInput evalIn addLocal nth_error ret bind append].
  destruct (n+n+n) as [|[|[|[|[|k]]]]] eqn:Q; try reflexivity; lia.
Qed.

(* What does unify. *)
Definition Z := LetIn Input (Cases s (LetIn (Then (Var 0) (Then Self FilterNum)) (Then (Lit (Num 0)) (Then Self Inc))) N).
Definition P := LetIn Input (Cases s N (LetIn (Then (Var 0) (Then Self FilterNum)) (Then Inc (Then Self Inc)))).
Definition Y0 := Then Self (Then FilterNum (LetIn Input
  (Cases s (LetIn (Then (Lit (Num 0)) (Then Self FilterNum)) (Then (Var 1) (Then Self Inc))) N))).
Definition Y2 := LetIn Input (LetIn (Then Self FilterNum) (Then (Var 0)
  (Cases s (Then (Var 1) (Then Self (Then FilterNum (Cases s Input bad)))) Input))).
Example unified :
  decideOpen Z = Some true /\ decideOpen P = Some true /\ decideOpen Y0 = Some true /\
  decideOpen Y2 = Some true /\ decideOpen (Then twiceInput (Cases s Input (Cases s bad Input))) = Some true.
Proof. vm_compute. repeat split. Qed.

(* ---- 4. Call-free bodies are decided exactly by finitely many
   concrete inputs (the Symbolic.v budget), where the symbolic worlds
   are not: parity, divisibility and the propagated fact all fall. ---- *)
(* The generalized proof is in ContractCheck.independent_sweep. *)
Example representatives_suffice :
  callFree (atThree bad) = true /\ budget (atThree bad) = 4 /\ sweep s (atThree bad) = Some true /\
  callFree (atFour bad) = true /\ budget (atFour bad) = 5 /\ sweep s (atFour bad) = Some true /\
  sweep s (T1 bad) = Some true /\
  decideOpen (atThree bad) = None /\ decideOpen (atFour bad) = None /\ decideOpen (T1 bad) = None.
Proof. vm_compute. repeat split. Qed.

Print Assumptions laws_for_decideOpen.
Print Assumptions known_one_not_constant.
Print Assumptions fact_not_propagated.
Print Assumptions calls_disagree_on_equal_numbers.
Print Assumptions divisibility.
Print Assumptions call_free_decided.

(* An unreachable tuple traversal witnesses a strict gain in coverage. *)
Definition unreachableHole :=
  Then plusOneB (Cases signature (unpack []) Input).
Example coverage_changes :
  allPaths resolved blank (rawProgram unreachableHole) = false /\
  covered unreachableHole = true /\
  baseline unreachableHole = None /\ decideOpen unreachableHole = Some true.
Proof. vm_compute. auto. Qed.

(* Syntactic call-freedom is too restrictive. *)
Definition sweepIfFree e :=
  if callFree e then sweep signature e else decideOpen e.
Example syntactic_gate :
  let e := atThree bad in
  let f := Or e (Then (Fail Number) Self) in
  same e f /\ sweepIfFree e = Some true /\ sweepIfFree f = None.
Proof.
  cbn zeta. split; [|vm_compute; auto].
  intros ctx x w. cbn [compile compileWith]. rewrite view_alt, view_pipe.
  cbn [view bindPath]. now rewrite concat_unit.
Qed.

Example combined_sweep :
  checkContract s (atThree bad) = Some true /\
  checkContract s (atFour bad) = Some true /\
  checkContract s (T1 bad) = Some true /\
  checkContract s (Or (atThree bad) (Then N Self)) = Some true /\
  checkContract s firstElement = Some true /\
  checkContract s hidden = Some false /\
  checkContract s (unpack []) = Some true /\
  checkContract s (unpack [1;2]) = Some false.
Proof. vm_compute. repeat split. Qed.

Example scope_limits :
  checkContract s A = None /\ checkContract s A' = Some true /\
  checkContract s E = None /\ checkContract s E' = Some true /\
  checkContract s parityCross = None /\
  checkContract s (Then parityCross Input) = None /\
  V parityCross = Some true.
Proof. vm_compute. repeat split. Qed.

(* The successor arm reaches Self, so the sweep alone cannot approve. *)
Definition twoNumbers := (Number, B 2 (Some 2)).
Definition upToTwo := (Any, B 0 (Some 2)).
Definition twiceOrRecur := Cases twoNumbers (Or Input Input) Self.
Example bounded_contracts :
  sweep twoNumbers twiceOrRecur = None /\
  checkContract twoNumbers twiceOrRecur = Some true /\
  checkContract twoNumbers (Then Self Inc) = Some true /\
  checkContract twoNumbers (Or Self Self) = Some false /\
  checkContract twoNumbers (One Self) = Some false /\
  checkContract (Number, single) (AssertOne Self) = Some true /\
  checkContract (Number, optional) (AssertOne Self) = Some false /\
  checkContract (Tuple, single) Self = Some true /\
  checkContract (Tuple, single) (Then Self Inc) = Some false /\
  checkContract (Tuple, zero) Self = Some true /\
  checkContract (Number, single) N = Some false /\
  checkContract (Number, optional) N = Some true.
Proof. vm_compute. repeat split. Qed.

(* Testing only the first answer and repeating that test is safe. Using
   it to justify incrementing every answer is unsound. The first slot
   can be numeric even when the next slot contains a tuple. *)
Definition guardFirst k := LetIn (Then (One Self) FilterNum) (Then k Inc).
Definition mixed := sample upToTwo 0 (fun _ => Give (Num 7) (ret (Tup []))).
Example slots_are_distinct :
  checkContract upToTwo (guardFirst (One Self)) = Some true /\
  checkContract upToTwo (guardFirst Self) = None /\
  checkWith [mixed] (guardFirst Self) = Some false /\
  evalIn (method mixed) [] (guardFirst Self) (Num 0) = Give (Num 8) Wrong /\
  outcome upToTwo (guardFirst Self) (concrete 0 (method mixed)) = Some false.
Proof. vm_compute. repeat split. Qed.

(* Shape alone is insufficient to distinguish the slots. Repeating a
   zero test on slot 0 must not constrain the number in slot 1. *)
Definition testZeros :=
  LetIn (Then (One Self) (Cases twoNumbers Input N))
        (Then Self (Cases twoNumbers Input bad)).
Definition different := sample twoNumbers 0 (fun _ => Give (Num 0) (ret (Num 1))).
Example numbers_are_distinct :
  outcome twoNumbers testZeros (concrete 0 (method different)) = Some false /\
  checkWith [different] testZeros = Some false /\
  checkWith (q:=twoNumbers) [] testZeros = None.
Proof. vm_compute. repeat split. Qed.

(* Lower bounds apply on exhaustion. An unfinished prefix can be empty,
   but even an unfinished prefix cannot exceed the cap or change shape. *)
Example contract_boundaries :
  meetsb twoNumbers Cut = true /\
  meetsb twoNumbers (Give (Num 1) Cut) = true /\
  meetsb twoNumbers (ret (Num 1)) = false /\
  meetsb twoNumbers (Give (Tup []) Cut) = false /\
  meetsb twoNumbers (Give (Num 0) (Give (Num 1) (Give (Num 2) Cut))) = false /\
  meetsb (Any,many) Wrong = false /\
  meetsb (Any,many) Done = true.
Proof. vm_compute. repeat split. Qed.

Example unbounded_contracts :
  checkContract (Number, B 1 None) (One Self) = Some true /\
  checkContract (Number, many) Self = Some true /\
  coveredFor (Number, many) Self = false /\
  checkContract (Number, many) (AssertOne Self) = Some false /\
  checkContract (Number, many) (One (Or Input Self)) = Some true /\
  checkContract (Any, many) (Then Self Inc) = Some false.
Proof. vm_compute. repeat split. Qed.

(* The plan cannot inspect the returned tuple. A real call returning
   the empty tuple still witnesses the missing answer. *)
Definition opaqueCall := Then Self Each.
Definition replayTrace q e :=
  option_map (fun t => evalIn (method t) [] e (Num (entry t))) (explainContract q e).
Example both_sources_of_replay :
  replayTrace s hidden = Some Wrong /\
  sweep (Tuple,single) opaqueCall = None /\
  coveredFor (Tuple,single) opaqueCall = false /\
  checkContract (Tuple,single) opaqueCall = Some false /\
  replayTrace (Tuple,single) opaqueCall = Some Done.
Proof. vm_compute. repeat split. Qed.
Fixpoint nestedCases d :=
  match d with 0 => Input | S k => Cases signature Input (nestedCases k) end.
Fixpoint questions p :=
  match p with
  | Leaf _ => 0%N
  | Ask _ k => N.succ (questions (k false))
  end.
Definition compareDepth d :=
  (questions (rawProgram (nestedCases d)), questions (program (nestedCases d))).

(* Count questions on the all-successor path, including repeated reads.
   These are finite observations, not a complexity or timing theorem. *)
Example repeated_questions :
  map compareDepth [1;2;5;10;25;50] =
    [(1%N,1%N); (2%N,3%N); (5%N,15%N); (10%N,55%N);
     (25%N,325%N); (50%N,1275%N)].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions coverage_changes.
Print Assumptions syntactic_gate.
Print Assumptions combined_sweep.
Print Assumptions scope_limits.
Print Assumptions bounded_contracts.
Print Assumptions slots_are_distinct.
Print Assumptions numbers_are_distinct.
Print Assumptions contract_boundaries.
Print Assumptions unbounded_contracts.
Print Assumptions both_sources_of_replay.
Print Assumptions repeated_questions.
