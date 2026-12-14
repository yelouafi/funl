(* Appendix to REVIEW-15.md at 4bafcea, reproduced for regression checks. *)
Require Import Core BranchChecks Checks DisciplineChecks FilterChecks RankedChecks RefinementChecks Review10Checks Review11Checks Review12Checks Review13Checks Review14Checks Review6Checks Review7Checks Review8Checks Review9Checks SizeChecks UnknownChecks.
Require Import Core Erasure Sizes Symbolic Safety StreamBounds ContractCheck ContractLaws PathLaws
  Discipline ValueSubstitution EffectOrder Principal Composition DisciplineLaws DisciplineChecks
  Review11Checks Review12Checks Review13Checks Review14Checks.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

(* Part one: the declarative judgment of a444042. *)

(* Every closed example body of type expr in the *Checks.v modules, plus the
   boundary bodies of SPEC.md. Used by unfolding_tested and loss_counts. *)
Definition bodies : list expr := [
  (Review12Checks.A);
  (Review12Checks.A');
  (Review12Checks.E);
  (Review12Checks.E');
  (Review12Checks.N);
  (Review12Checks.P);
  (Review12Checks.Y0);
  (Review12Checks.Y2);
  (Review12Checks.Z);
  (Review8Checks.atZero);
  (Review11Checks.bad);
  (RefinementChecks.badBase);
  (BranchChecks.base0);
  (Review7Checks.blocked);
  (RankedChecks.broken);
  (Review9Checks.chain);
  (Review7Checks.collector);
  (Review8Checks.computedEntry);
  (Review8Checks.computedZero);
  (Review9Checks.constCases);
  (RankedChecks.countdown);
  (Review11Checks.cross);
  (Checks.delayed);
  (Review14Checks.dep2);
  (Review13Checks.dependentCalls);
  (Checks.doubles);
  (Review9Checks.doubling);
  (Review10Checks.dynamic);
  (Review11Checks.e1);
  (Review11Checks.e1');
  (Review11Checks.e2);
  (Review9Checks.eachDead);
  (RefinementChecks.emptyOnly);
  (SizeChecks.evenLength);
  (Review13Checks.extra);
  (Review7Checks.extraFailure);
  (DisciplineChecks.fault);
  (Review11Checks.firstElement);
  (Review13Checks.firstNumber);
  (Checks.fromHere);
  (SizeChecks.grid);
  (Review10Checks.guarded);
  (Review11Checks.hidden);
  (DisciplineChecks.hiddenFault);
  (BranchChecks.hinted);
  (Review9Checks.incDec);
  (BranchChecks.inside);
  (BranchChecks.later);
  (Review10Checks.leftSum);
  (Review7Checks.longWayUp);
  (BranchChecks.loopAboveZero);
  (Review7Checks.merged);
  (BranchChecks.mixed);
  (DisciplineChecks.mixedAnswers);
  (Review9Checks.mixedProof);
  (DisciplineChecks.nestedLocal);
  (Checks.nestedLocals);
  (Review6Checks.never);
  (RefinementChecks.noAnswers);
  (BranchChecks.noCall);
  (Review6Checks.once);
  (SizeChecks.oneOrTwo);
  (Review12Checks.opaqueCall);
  (DisciplineChecks.pairOfAnswers);
  (Review11Checks.parityCross);
  (FilterChecks.perLeafNNT);
  (FilterChecks.perLeafNTT);
  (Review14Checks.plainFive);
  (Review11Checks.plusOneB);
  (Review11Checks.plusTwoA);
  (Review11Checks.plusTwoB);
  (Review9Checks.plusZero);
  (Review10Checks.predecessor);
  (SizeChecks.prefixes);
  (RankedChecks.probe);
  (DisciplineChecks.putBack);
  (Review10Checks.rebuild);
  (Review11Checks.rebuiltSum);
  (RefinementChecks.recursiveSeven);
  (Review9Checks.requirePred);
  (Checks.reset);
  (Review10Checks.rightSum);
  (Review10Checks.sameSum);
  (Review7Checks.separate);
  (Review7Checks.shortUp);
  (Review14Checks.splitFive);
  (Review10Checks.splitGuard);
  (SizeChecks.suffixes);
  (Review10Checks.sumGuard);
  (Checks.sumTo);
  (Review12Checks.testZeros);
  (Review13Checks.throughAll);
  (Checks.throughLocal);
  (Review13Checks.throughTuple);
  (BranchChecks.tight);
  (Checks.trap);
  (Review12Checks.triple);
  (BranchChecks.twice);
  (Review10Checks.twice3);
  (Review10Checks.twiceInput);
  (Review12Checks.twiceOrRecur);
  (SizeChecks.twoDown);
  (BranchChecks.typeFault);
  (Review12Checks.unreachableHole);
  (Review7Checks.up);
  (RankedChecks.upward);
  (Review8Checks.widenedGuard);
  (Review10Checks.wrongAfterTwo);
  (RefinementChecks.zeroEach);
  (afterwards (atThree bad));
  (afterwards (atThree Input));
  (afterCall splitFive);
  (afterCall plainFive);
  (beforeCall splitFive);
  (beforeCall plainFive);
  (viaTuple splitFive);
  (viaTuple plainFive);
  (Then incDec Self);
  (Then Self incDec);
  (One dependentCalls);
  (guardFirst Self);
  (guardFirst (One Self));
  (Then Self (AssertOne incDec));
  (Self)].


Definition ok q G x e claim := checkClaim q G x e claim.
Ltac byCheck := rewrite <- ?decide_typing; vm_compute; repeat split; try discriminate; try reflexivity.

(* ================= A. What the judgment is ================= *)

(* The general invariance theorem behind `coherence`: typing depends on an
   expression only through its transformer. The sixteen laws are instances. *)
Theorem stream_invariance q a b c : sameStream q a b -> context c ->
  forall G x claim, Typed q G x (c a) claim <-> Typed q G x (c b) claim.
Proof.
  intros E C G x claim. rewrite <- !decide_typing. unfold checkClaim.
  now rewrite (stream_context _ _ _ _ E C).
Qed.

(* The public judgment is not compositional. Two producers with the same
   runs and the same principal public effect at every q, G, x; the same
   consumer; different typing of the composition. *)
Definition firstOf a b := One (Or a b).
Definition mixedViaFirst :=
  Or (firstOf (Lit (Num 1)) (Lit (Tup []))) (firstOf (Lit (Tup [])) (Lit (Num 1))).
Theorem public_not_compositional :
  runsSame mixedViaFirst mixedAnswers /\
  (forall q G x, transfer q mixedViaFirst G x emit = transfer q mixedAnswers G x emit) /\
  (forall q G x claim, Typed q G x mixedViaFirst claim <-> Typed q G x mixedAnswers claim) /\
  Typed oneNum [] Number (Then mixedAnswers FilterNum) oneNum /\
  ~ Typed oneNum [] Number (Then mixedViaFirst FilterNum) oneNum /\
  transfer oneNum (Then mixedViaFirst FilterNum) [] Number emit = Stream Number (B 0 (Some 2)).
Proof.
  split; [intros call env x; reflexivity|].
  split; [intros q G x; reflexivity|].
  split; [intros q G x claim; rewrite <- !decide_typing; reflexivity|].
  byCheck.
Qed.

(* no_positive_split is relative to ONE joined shape. An interface with
   one count per shape composes to exactly one on the same example. *)
Theorem per_shape_split q :
  Typed q [] Number (Lit (Num 1)) (Number, single) /\
  Typed q [] Number (Lit (Tup [])) (Tuple, single) /\
  Typed q [] Number FilterNum (Number, single) /\
  Typed q [] Tuple FilterNum (Number, zero) /\
  plus (times single single) (times single zero) = single.
Proof. byCheck. Qed.

(* ================= B. Coherence ================= *)

(* ---- B1. Valid in every context, typing NOT invariant, same domain
   could validate (class ii). ---- *)

(* (a) Case analysis distributes over choice. *)
Lemma cases_or_runs t a b c d :
  runsSame (Or (Cases t a b) (Cases t c d)) (Cases t (Or a c) (Or b d)).
Proof. intros call env [[|n]|xs]; reflexivity. Qed.
Lemma tuple_cases_or_runs t a b c d :
  runsSame (Or (TupleCases t a b) (TupleCases t c d)) (TupleCases t (Or a c) (Or b d)).
Proof. intros call env [n|[|h xs]]; reflexivity. Qed.
Definition five := Lit (Num 5).
Example cases_or_gap :
  ~ Typed oneNum [] Number (Or (Cases s five N) (Cases s N five)) oneNum /\
  Typed oneNum [] Number (Cases s (Or five N) (Or N five)) oneNum.
Proof. byCheck. Qed.

(* (b) First answer of a choice whose first arm surely answers. No fault
   is involved: the shapes are joined before One takes the first. *)
Lemma first_literal_runs v b : runsSame (One (Or (Lit v) b)) (Lit v).
Proof. intros call env x. reflexivity. Qed.
Lemma first_input_runs b : runsSame (One (Or Input b)) Input.
Proof. intros call env x. reflexivity. Qed.
Example first_shape_gap :
  Typed oneNum [] Number (Lit (Num 0)) oneNum /\
  ~ Typed oneNum [] Number (One (Or (Lit (Num 0)) (Lit (Tup [])))) oneNum /\
  ~ Typed oneNum [] Number (Then (One (Or (Lit (Num 0)) (Lit (Tup [])))) Inc) oneNum /\
  Typed oneNum [] Tuple Input (Tuple,single) /\
  ~ Typed oneNum [] Tuple (One (Or Input (Lit (Num 0)))) (Tuple,single).
Proof. byCheck. Qed.

(* (c) A successful FilterNum does not refine the shape of the input that
   LetIn keeps. Visible at the public interface through an Any contract. *)
Lemma guard_runs : runsSame (LetIn FilterNum Inc) (Then FilterNum Inc).
Proof. intros call env [n|xs]; reflexivity. Qed.
Lemma guard_input_runs : runsSame (LetIn FilterNum Input) FilterNum.
Proof. intros call env [n|xs]; reflexivity. Qed.
Definition anyMany := (Any, many).
Example guard_gap :
  context (fun e => Then Self e) /\
  Typed anyMany [] Number (Then Self (Then FilterNum Inc)) (Number,many) /\
  ~ Typed anyMany [] Number (Then Self (LetIn FilterNum Inc)) (Any,many) /\
  Typed anyMany [Any] Number (Then (Var 0) FilterNum) (Number,optional) /\
  ~ Typed anyMany [Any] Number (Then (Var 0) (LetIn FilterNum Input)) (Number,optional).
Proof. split; [repeat constructor|]. byCheck. Qed.

(* (d) One commutes with case analysis; the transformers differ, and the
   public typing differs under a zero contract. *)
Lemma one_cases_runs t a b : runsSame (One (Cases t a b)) (Cases t (One a) (One b)).
Proof. intros call env [[|n]|xs]; reflexivity. Qed.
Definition qz := (Number, zero).
Example one_cases_gap :
  ~ Typed qz [] Number (Then (One (Cases s (Lit (Tup [])) Self)) FilterNum) (Number,zero) /\
  Typed qz [] Number (Cases s (Then (One (Lit (Tup []))) FilterNum) (Then (One Self) FilterNum)) (Number,zero).
Proof. byCheck. Qed.

(* (e) An empty stream is exempt from typing its consumer only when it is
   Silent, not when it is Stream _ zero. *)
Lemma zero_legal call : legalFor qz call -> forall n, call (Num n) = Done \/ call (Num n) = Cut.
Proof.
  intros L n. pose proof (L (Num n) I) as M. unfold meets, good, counted in M.
  destruct (call (Num n)); auto;
    [destruct M as [[] _] | destruct M as [_ [_ C]]; simpl in C; lia].
Qed.
Theorem zero_stream :
  allRunsEqual qz (Then Self fault) (Then (Then Self N) fault) /\
  ~ Typed qz [] Number (Then Self fault) (Number,zero) /\
  Typed qz [] Number (Then (Then Self N) fault) (Number,zero) /\
  allRunsEqual qz (Then Self (Lit (Tup []))) Self /\
  Typed qz [] Number Self (Number,zero) /\
  ~ Typed qz [] Number (Then Self (Lit (Tup []))) (Number,zero).
Proof.
  split; [intros call n L; cbn [evalIn]; destruct (zero_legal call L n) as [E|E]; rewrite E; reflexivity|].
  split; [byCheck|]. split; [byCheck|].
  split; [intros call n L; cbn [evalIn]; destruct (zero_legal call L n) as [E|E]; rewrite E; reflexivity|].
  byCheck.
Qed.

(* ---- B2. Valid, not invariant, information the domain lacks (class i). ---- *)
Example value_dependent :
  runsSame (Then (Lit (Num 0)) (Cases s (Lit (Num 1)) N)) (Lit (Num 1)) /\
  ~ Typed oneNum [] Number (Then (Lit (Num 0)) (Cases s (Lit (Num 1)) N)) oneNum /\
  runsSame (Then (Lit (Tup [])) Each) N /\
  ~ Typed oneNum [] Number (Then (Then (Lit (Tup [])) Each) fault) (Number,zero) /\
  runsSame (Then (All (Lit (Num 0))) Each) (Lit (Num 0)) /\
  ~ Typed oneNum [] Number (Then (All (Lit (Num 0))) Each) oneNum /\
  runsSame (Then (All Input) Each) (AssertOne FilterNum).
Proof.
  split; [intros call env x; reflexivity|]. split; [byCheck|].
  split; [intros call env x; reflexivity|]. split; [byCheck|].
  split; [intros call env x; reflexivity|]. split; [byCheck|].
  intros call env [n|xs]; reflexivity.
Qed.

(* ---- B3. Preserved, valid, but NOT among the sixteen. ---- *)
Theorem unlisted_laws q t a b c v :
  sameStream q (One Input) Input /\ runsSame (One Input) Input /\
  sameStream q (One (Lit v)) (Lit v) /\ runsSame (One (Lit v)) (Lit v) /\
  sameStream q (AssertOne (Lit v)) (Lit v) /\ runsSame (AssertOne (Lit v)) (Lit v) /\
  sameStream q (Then (Cases t a b) c) (Cases t (Then a c) (Then b c)) /\
  runsSame (Then (Cases t a b) c) (Cases t (Then a c) (Then b c)) /\
  sameStream q (Then Inc FilterNum) Inc /\ runsSame (Then Inc FilterNum) Inc /\
  sameStream q (Then FilterNum FilterNum) FilterNum /\ runsSame (Then FilterNum FilterNum) FilterNum /\
  sameStream q (One N) N /\ runsSame (One N) N.
Proof.
  repeat match goal with |- _ /\ _ => split end;
    try (intros G x k; cbn [transfer]; unfold emit, once, ensureOne, feed; cbn;
         try (destruct x; reflexivity); apply scale_single);
    try (intros call env x; cbn [evalIn]; try reflexivity).
  - destruct x as [[|n]|xs]; reflexivity.
  - destruct x as [n|xs]; reflexivity.
  - destruct x as [n|xs]; reflexivity.
Qed.

(* ---- B4. Undemanded code: no uniform position. ---- *)
Example dead_code_lenient :
  ok oneNum [] Number (Then N fault) (Number,zero) = true /\
  ok oneNum [] Number (LetIn N fault) (Number,zero) = true /\
  ok oneNum [] Number (Then (One N) fault) (Number,zero) = true /\
  ok oneNum [] Number (Then (Lit (Tup [])) (Then FilterNum fault)) (Number,zero) = true /\
  ok oneNum [] Number (Or (Lit (Num 1)) (Then N fault)) oneNum = true /\
  ok oneNum [] Number (Then (Lit (Num 1)) (Or Inc (Then N (TupleCases s Each Each)))) oneNum = true.
Proof. vm_compute. repeat split. Qed.
Example dead_code_strict :
  runsSame (One (Or Input fault)) Input /\
  ok oneNum [] Number (One (Or Input fault)) (Any,many) = false /\
  runsSame (Then (Lit (Num 0)) (Cases s Input fault)) (Lit (Num 0)) /\
  ok oneNum [] Number (Then (Lit (Num 0)) (Cases s Input fault)) (Any,many) = false /\
  runsSame (Then (Lit (Tup [])) (TupleCases s Input fault)) (Lit (Tup [])) /\
  ok oneNum [] Number (Then (Lit (Tup [])) (TupleCases s Input fault)) (Any,many) = false /\
  runsSame (Then (Then (Lit (Tup [])) Each) fault) N /\
  ok oneNum [] Number (Then (Then (Lit (Tup [])) Each) fault) (Any,many) = false /\
  runsSame (Then (Then (Lit (Num 1)) (Cases s (Lit (Num 1)) N)) fault) N /\
  ok oneNum [] Number (Then (Then (Lit (Num 1)) (Cases s (Lit (Num 1)) N)) fault) (Any,many) = false.
Proof.
  repeat match goal with |- _ /\ _ => split end; try (vm_compute; reflexivity);
    intros call env x; reflexivity.
Qed.

(* ---- B5. Reduction-direction rewrites. ---- *)
Theorem then_literal q G x v b claim :
  Typed q G x (Then (Lit v) b) claim <-> Typed q G (shapeOf v) b claim.
Proof. rewrite <- !decide_typing. unfold checkClaim. cbn [transfer]. destruct v; reflexivity. Qed.
(* The literal-binding law does not remove the binder for AddVar/ConsVar. *)
Example literal_binding_fixpoint v :
  substValues (replace v) (AddVar 0) = LetIn (Lit v) (AddVar 0) /\
  substValues (replace v) (ConsVar 0) = LetIn (Lit v) (ConsVar 0).
Proof. split; reflexivity. Qed.
(* Unfolding Self once, tested on every example body (not proved in general). *)
Fixpoint unfoldSelf body e :=
  match e with
  | Self => body
  | Or a b => Or (unfoldSelf body a) (unfoldSelf body b)
  | Then a b => Then (unfoldSelf body a) (unfoldSelf body b)
  | LetIn a b => LetIn (unfoldSelf body a) (unfoldSelf body b)
  | One a => One (unfoldSelf body a)
  | All a => All (unfoldSelf body a)
  | AssertOne a => AssertOne (unfoldSelf body a)
  | Cases t a b => Cases t (unfoldSelf body a) (unfoldSelf body b)
  | TupleCases t a b => TupleCases t (unfoldSelf body a) (unfoldSelf body b)
  | _ => e
  end.
Definition QS := [(Any,optional);(Number,single);(Number,optional);(Number,many);(Number,B 1 None);(Any,many);(Tuple,single)].
Definition pairs := flat_map (fun e => map (fun q => (e,q)) QS) bodies.
Definition isTrue (o : option bool) := match o with Some true => true | _ => false end.
Example unfolding_tested :
  List.length (filter (fun t => streamProof (snd t) (fst t)) pairs) = 361 /\
  forallb (fun t => implb (streamProof (snd t) (fst t))
                          (streamProof (snd t) (unfoldSelf (fst t) (fst t)))) pairs = true.
Proof. vm_compute. split; reflexivity. Qed.

(* ================= C. Relation to the frozen checker ================= *)
Example loss_counts :
  List.length bodies = 124 /\
  List.length (filter (fun t => isTrue (checkContract (snd t) (fst t))) pairs) = 440 /\
  List.length (filter (fun t => isTrue (checkContract (snd t) (fst t)) && negb (streamProof (snd t) (fst t))) pairs) = 79 /\
  List.length (filter (fun e => existsb (fun q => isTrue (checkContract q e) && negb (streamProof q e)) QS) bodies) = 33.
Proof. vm_compute. repeat split. Qed.
Example other_judgments :
  streamProof oneNum Review7Checks.merged = true /\ accepts Number oneNum Review7Checks.merged = false /\
  verify 0 Number s [] parityCross = Some true /\ streamProof s parityCross = false /\
  checkContract s parityCross = None /\
  verify 0 Number capOne [] throughAll = Some true /\ streamProof capOne throughAll = false.
Proof. vm_compute. repeat split. Qed.

Print Assumptions stream_invariance.
Print Assumptions public_not_compositional.
Print Assumptions per_shape_split.
Print Assumptions cases_or_runs.
Print Assumptions tuple_cases_or_runs.
Print Assumptions cases_or_gap.
Print Assumptions first_literal_runs.
Print Assumptions first_shape_gap.
Print Assumptions guard_runs.
Print Assumptions guard_gap.
Print Assumptions one_cases_runs.
Print Assumptions one_cases_gap.
Print Assumptions zero_stream.
Print Assumptions value_dependent.
Print Assumptions unlisted_laws.
Print Assumptions dead_code_lenient.
Print Assumptions dead_code_strict.
Print Assumptions then_literal.
Print Assumptions literal_binding_fixpoint.
Print Assumptions unfolding_tested.
Print Assumptions loss_counts.
Print Assumptions other_judgments.

(* Stream t zero and Silent describe exactly the same traces, yet only
   Silent exempts a consumer from typing (zero_stream above). *)
Theorem zero_is_silent t tr :
  describesStream (Stream t zero) tr <-> describesStream Silent tr.
Proof.
  unfold describesStream, good, counted, zero; simpl. split.
  - intros [Sf [_ C]]. destruct tr; simpl in *; auto; [contradiction|inversion C].
  - intros [->| ->]; simpl; intuition.
Qed.
Print Assumptions zero_is_silent.

(* Part two: SPEC.md and Unknown.v at c04cf53. *)
Require Import Core Erasure Sizes Relational Symbolic Safety CallPaths SharedWorlds Feasibility ContractPaths
  ContractCheck ContractLaws StreamBounds Unknown Review9Checks Review11Checks Review12Checks
  Review13Checks Review14Checks UnknownChecks.

(* ---- SPEC, the paragraph on Self alone. ---- *)
Theorem self_alone :
  (forall d n, run d Self (Num n) = Cut) /\
  checkContract (Number, single) Self = Some true.
Proof.
  split; [|vm_compute; reflexivity].
  induction d; intro n; [reflexivity|]. exact (IHd n).
Qed.

(* ---- SPEC table, "Positivity after increment". The unknown side listed
   there is Then incDec Self; incDec_everywhere is about Then Self incDec.
   For the listed side the symbolic paths do NOT agree in every context:
   they differ on a tuple input. ---- *)
Theorem listed_pair_not_everywhere :
  ~ sameUsing (lookupFor q1) (Then incDec Self) Self.
Proof.
  intro H. specialize (H [] OpaqueTuple (fun _ => false)). vm_compute in H. discriminate.
Qed.

(* ---- Reports. The six unknown sides of the SPEC table. ---- *)
Example reports_on_limits :
  reasons s A = Some (1, NoEstimate, SymbolicFault 0) /\
  reasons s E = Some (1, NoEstimate, SymbolicFault 0) /\
  reasons s (afterwards (atThree bad)) = Some (0, NoEstimate, SymbolicFault 0) /\
  reasons capOne throughAll = Some (0, UpperTooHigh, MissingInformation 0) /\
  reasons qm (afterCall splitFive) = Some (0, NoEstimate, MissingInformation 1) /\
  reasons q1 (Then incDec Self) = Some (0, LowerTooLow, MissingInformation 2) /\
  reasons s parityCross = Some (0, NoEstimate, SymbolicFault 0).
Proof. vm_compute. repeat split. Qed.

(* NoEstimate hides the interval the SPEC prose cites: the inner estimate
   0..2 exists but AssertOne turns it into Unproved for the whole body. *)
Example estimate_hidden :
  transfer qm splitFive [] Number emit = Stream Number (B 0 (Some 2)) /\
  option_map estimate (explainUnknown qm (afterCall splitFive)) = Some Unproved.
Proof. vm_compute. repeat split. Qed.

(* The reason is not a function of the open run. *)
Theorem report_not_run_invariant :
  allRunsEqual q1 (Then (AssertOne splitFive) Self) (beforeCall splitFive) /\
  reasons q1 (Then (AssertOne splitFive) Self) = Some (0, NoEstimate, MissingInformation 2) /\
  reasons q1 (beforeCall splitFive) = Some (0, LowerTooLow, MissingInformation 2).
Proof.
  split; [|vm_compute; split; reflexivity].
  intros call n _. unfold beforeCall. cbn [evalIn].
  assert (E : evalIn call [] splitFive (Num n) = ret (Num 5)) by (destruct n; reflexivity).
  now rewrite E.
Qed.
(* In the documented examples the labels invert: a safe body reports a
   fault, an unsafe one reports missing information. *)
Example labels_invert :
  reasons s (afterwards (atThree bad)) = Some (0, NoEstimate, SymbolicFault 0) /\
  V (afterwards (atThree bad)) = Some true /\
  reasons (Any,many) (guardFirst Self) = Some (0, NoEstimate, MissingInformation 1) /\
  checkWith [unboundedMixed] (guardFirst Self) = Some false.
Proof. vm_compute. repeat split. Qed.
(* The default suite has the same size for every contract tried. *)
Example suite_size :
  map (fun q => List.length (examplesFor q)) [qm; q1; s; capOne; (Number,single); (Any,many)] =
  [328; 328; 328; 328; 328; 328].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions self_alone.
Print Assumptions listed_pair_not_everywhere.
Print Assumptions reports_on_limits.
Print Assumptions estimate_hidden.
Print Assumptions report_not_run_invariant.
Print Assumptions labels_invert.
Print Assumptions suite_size.
