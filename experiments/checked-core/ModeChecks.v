(* Executable examples from RELATIONAL-TARGETS and Reviews 22 and 23.
   The head definition uses #0 for the next definition in the list.
   At the top level #0 names the head. All slots contain natural numbers. *)
Require Export ModeAgreement.
Import ListNotations.

Definition x := Slot 0.
Definition y := Slot 1.
Definition z := Slot 2.
Definition bindTo t n := Eq t (Lit n).
Definition generate := Spec [false] 2 (Some 2).
Definition test := Spec [true] 0 (Some 1).
Definition offer a b := Or (bindTo x a) (bindTo x b).
Definition two v a b := Def v [generate;test] (offer a b).
Definition pick v := two v 1 2.
Definition dup := two Transparent 1 1.
Definition px := Call 0 [x].
Definition py := Call 0 [y].
Definition oneSlot a := Give [Some a].
Definition row a b := Give [Some a;Some b].
Definition fresh : frame := [None].
Definition pair : frame := [None;None].

Example pick_certificates :
  certify [pick Transparent] = exact 0 /\ certify [pick Declared] = exact 0 /\
  infer [pick Transparent] px fresh = exact 2 /\
  infer [pick Transparent] px [Some 2] = exact 1 /\
  infer [pick Transparent] px [Some 3] = exact 0 /\
  infer [pick Declared] px [Some 2] = Bounds 0 (Some 1).
Proof. vm_compute. repeat split. Qed.

(* A good caller cannot rescue an invalid universal promise. *)
Example duplicate_witness :
  certify [Def Transparent [generate] (offer 1 1)] = exact 0 /\
  infer [dup] px fresh = Problem CountViolation /\
  countConflicts dup [] test = [([Some 1],exact 2)] /\
  program [dup] 0 [Some 1] = [oneSlot 1;oneSlot 1] /\
  run (program [dup]) (Then px px) fresh = repeat (oneSlot 1) 4.
Proof. vm_compute. repeat split. Qed.

Definition bothCalls := Then px py.
Definition callers := [Then px (Then (Eq y x) (Eq x y));
                       bothCalls; Then bothCalls (Eq x y); Then px px].
Example sharing :
  map (fun g => infer [pick Transparent] g pair) callers =
    [exact 2;exact 4;exact 2;exact 2] /\
  map (fun g => infer [pick Declared] g pair) callers =
    [exact 2;exact 4;Bounds 0 (Some 4);Bounds 0 (Some 2)] /\
  run (program [pick Declared]) bothCalls pair =
    [row 1 1;row 1 2;row 2 1;row 2 2] /\
  run (program [pick Transparent]) (Then px px) fresh = [oneSlot 1;oneSlot 2].
Proof. vm_compute. repeat split. Qed.

Definition mixed := Then (Or (bindTo x 1) Skip) px.
Example path_modes :
  infer [pick Transparent] mixed fresh = exact 3 /\
  infer [pick Declared] mixed fresh = Bounds 2 (Some 3) /\
  run (program [pick Declared]) mixed fresh = [oneSlot 1;oneSlot 1;oneSlot 2].
Proof. vm_compute. repeat split. Qed.
Definition onlyOut v := Def v [generate] (offer 1 2).
Example explicit_only :
  infer [onlyOut Transparent] mixed fresh = Problem MissingMode /\
  infer [onlyOut Declared] px [Some 2] = Problem MissingMode /\
  certify [Def Transparent [] Skip] = Problem MissingMode /\
  certify [Def Declared [test;test] Fail] = Problem Outside /\
  certify [Def Declared [test;Spec [] 0 None] Fail] = Problem Outside /\
  certify [Def Transparent [Spec [true] 1 (Some 0)] Fail] = Problem Outside /\
  certify [Def Transparent [generate] px] = Problem MissingMode.
Proof. vm_compute. repeat split. Qed.

Definition optional2 a b := Spec [a;b] 0 (Some 1).
Definition fourModes := [Spec [false;false] 2 (Some 2); optional2 true false;
                          optional2 false true; optional2 true true].
Definition edge v := Def v fourModes
   (Or (Then (bindTo x 1) (bindTo y 2)) (Then (bindTo x 2) (bindTo y 1))).
Definition edgeXY := Call 0 [x;y].
Example edge_modes :
  certify [edge Transparent] = exact 0 /\ certify [edge Declared] = exact 0 /\
  program [edge Transparent] 0 pair = [row 1 2; row 2 1] /\
  program [edge Transparent] 0 [Some 1;None] = [row 1 2] /\
  program [edge Transparent] 0 [None;Some 1] = [row 2 1] /\
  infer [edge Transparent] (Call 0 [x;x]) [Some 1] = exact 0 /\
  infer [edge Transparent] (Call 0 [x;x]) fresh = Problem Aliased /\
  infer [edge Transparent] (Then edgeXY (Eq x y)) pair = exact 0 /\
  infer [edge Transparent] (Call 0 [Lit 1;Lit 2]) [] = exact 1.
Proof. vm_compute. repeat split. Qed.

Definition meetBody := Then px (Call 1 [x]).
Definition meet v lo hi := Def v [Spec [false] lo (Some hi);test] meetBody.
Definition overlaps v := map (fun ab =>
  infer [pick v;two v (fst ab) (snd ab)] meetBody fresh) [(1,2);(2,3);(3,4)].
Example intersection :
  overlaps Transparent = [exact 2;exact 1;exact 0] /\
  overlaps Declared = repeat (Bounds 0 (Some 2)) 3 /\
  infer [meet Transparent 1 1;pick Transparent;two Transparent 2 3] px fresh = exact 1 /\
  infer [meet Declared 0 2;pick Transparent;two Transparent 2 3] px fresh = Bounds 0 (Some 2) /\
  certify [meet Transparent 0 2;pick Declared;two Declared 2 3] = exact 0 /\
  certify [meet Transparent 1 1;pick Declared;two Declared 2 3] = Problem Inconclusive /\
  certify [meet Transparent 3 3;pick Declared;two Declared 2 3] = Problem CountViolation.
Proof. vm_compute. repeat split. Qed.


Definition localFirst := Local (Then (bindTo x 2) (Eq y x)).
Definition linkFirst := Local (Then (Eq y x) (bindTo x 2)).
Definition single g := Def Transparent [Spec [false] 1 (Some 1)] g.
Definition isolate := Or (Then (bindTo x 1) (bindTo x 2)) (bindTo x 2).
Example order_and_scope :
  certify [single linkFirst] = Problem FreshLink /\
  certify [single localFirst] = exact 0 /\
  program [single localFirst] 0 fresh = [oneSlot 2] /\
  infer [] (Then isolate (Read x)) fresh = exact 1 /\
  run (program []) isolate fresh = [oneSlot 2] /\
  certify [single (Or (bindTo x 1) Skip)] = Problem OpenReturn /\
  infer [] (Then (Or (bindTo x 1) Skip) (Read x)) fresh = Problem BadRead /\
  certify [Def Transparent [Spec [false] 0 (Some 0)] Fail] = exact 0.
Proof. vm_compute. repeat split. Qed.

(* The numeric boundary checks the reads needed to compute an argument.
   It cannot pass a computed sum on to another goal. *)
Definition sumArgument t := Then (Read t) (Invalid ComputedArgument).
Example diagnostics :
  map verdict [
    infer [] (sumArgument x) fresh;
    infer [] (Then (Eq y x) px) pair;
    infer [] (Then (Read x) (bindTo x 2)) fresh;
    infer [pick Declared] (Invalid TupleAsNumber) [];
    infer [] (Then (Invalid TupleAsNumber) Fail) [];
    infer [] (Invalid Comparison) [Some 1];
    infer [pick Transparent] (Then px (sumArgument x)) fresh;
    certify [meet Transparent 1 1;pick Declared;two Declared 2 3];
    infer [onlyOut Transparent] px [Some 1]
  ] = [Reject;Unsupported;Reject;Reject;Reject;Unsupported;Unsupported;Unproved;Unsupported] /\
  infer [] (Or (Invalid Comparison) (Read x)) fresh = Problem BadRead /\
  infer [] (Or (Read x) (Invalid Comparison)) fresh = Problem BadRead /\
  infer [] (Then Fail (Eq x y)) pair = exact 0 /\
  infer [] (Then (Eq x y) Fail) pair = Problem FreshLink /\
  infer [] (Then (Read x) Fail) fresh = Problem BadRead /\
  infer [Def Declared [Spec [false] 0 (Some 0)] Fail]
        (Then px (Invalid Comparison)) fresh = exact 0.
Proof. vm_compute. repeat split. Qed.

Definition fan := Def Declared
  [Spec [false;false] 4 (Some 4);Spec [true;false] 0 (Some 3)]
  (Or (Then (bindTo x 1) (bindTo y 2))
  (Or (Then (bindTo x 2) (bindTo y 9))
  (Or (Then (bindTo x 1) (bindTo y 2))
      (Then (bindTo x 1) (bindTo y 1))))).
Example ordered_specialisation :
  certify [fan] = exact 0 /\
  program [fan] 0 pair = [row 1 2;row 2 9;row 1 2;row 1 1] /\
  program [fan] 0 [Some 1;None] = [row 1 2;row 1 2;row 1 1].
Proof. vm_compute. repeat split. Qed.

(* Arbitrary inputs can be equal to each other even when neither is a
   literal. All successful pairs below must return a ground third slot. *)
Definition echo := Def Transparent
  [Spec [true;false] 1 (Some 1);Spec [false;true] 1 (Some 1);optional2 true true]
  (Eq x y).
Definition third := Def Transparent [Spec [true;true;false] 0 (Some 1)]
  (Then (Call 0 [x;y]) (Call 0 [x;z])).
Example equality_classes :
  certify [third;echo] = exact 0 /\
  infer [third;echo] (Call 0 [Lit 5;Lit 5;x]) fresh = exact 1 /\
  infer [third;echo] (Call 0 [Lit 5;Lit 6;x]) fresh = exact 0 /\
  certify [Def Transparent [Spec [true;true] 1 (Some 1)] (Eq x y)] =
    Problem CountViolation /\
  certify [Def Transparent [Spec [true;true] 0 (Some 0)] (Eq x y)] =
    Problem CountViolation /\
  infer [Def Declared [Spec [false] 0 None] Fail] px fresh = Bounds 0 None.
Proof. vm_compute. repeat split. Qed.

(* Both ordered answers and the full public verdict. #0 and #1 differ
   only in visibility. The six operands times four starts give 24
   instances per unary law and 864 per ternary law. *)
Definition lawLib := [pick Transparent;pick Declared].
Definition operands := [Skip;Fail;bindTo x 1;bindTo x 2;px;Call 1 [x]].
Definition starts : list frame := [fresh;[Some 1];[Some 2];[Some 3]].
Definition observe s g := (run (program lawLib) g s, infer lawLib g s).
Definition issueEq : forall a b:issue, {a=b}+{a<>b}. decide equality. Defined.
Definition cellEq : forall a b:cell, {a=b}+{a<>b}. decide equality; apply Nat.eq_dec. Defined.
Definition answerEq : forall a b:answer, {a=b}+{a<>b}.
Proof. decide equality; [apply list_eq_dec,cellEq|apply issueEq]. Defined.
Definition resultEq : forall a b:result, {a=b}+{a<>b}.
Proof. decide equality; auto using Nat.eq_dec,cellEq,issueEq. Defined.
Definition same s a b :=
  let '(t,u) := observe s a in let '(r,v) := observe s b in
  if list_eq_dec answerEq t r then if resultEq u v then true else false else false.
Definition unary s a :=
  same s (Or a Fail) a && same s (Or Fail a) a &&
  same s (Then a Skip) a && same s (Then Skip a) a && same s (Then Fail a) Fail.
Definition ternary s a b c :=
  same s (Or (Or a b) c) (Or a (Or b c)) &&
  same s (Then (Then a b) c) (Then a (Then b c)) &&
  same s (Then (Or a b) c) (Or (Then a c) (Then b c)).
Example law_sweep :
  forallb (fun s => forallb (fun a => unary s a &&
    forallb (fun b => forallb (ternary s a b) operands) operands) operands) starts = true.
Proof. vm_compute. reflexivity. Qed.
Example order_matters :
  run (program lawLib) (Then px (Or Skip Skip)) fresh =
    map oneSlot [1;1;2;2] /\
  run (program lawLib) (Or (Then px Skip) (Then px Skip)) fresh =
    map oneSlot [1;2;1;2].
Proof. vm_compute. repeat split. Qed.
Print Assumptions law_sweep.
