(* For annotation checking, interpret both observations together. Share
   four entries at each continuation boundary. No expansion of the
   substitution tree, including for a long Then chain of calls. *)
Require Export OrderedAnswers.
From Coq Require Import List Bool.
Import ListNotations.

Definition cell := (effect * front)%type.
Definition consumers := four cell.
Definition whole (k : consumers) := tabulate (fun x => fst (atRow k x)).
Definition prefix (k : consumers) x := snd (atRow k x).
Definition initial := pack (fun a => (emit a, firstRow a)).
Lemma whole_initial : whole initial = emit.
Proof. reflexivity. Qed.
Lemma prefix_initial x : prefix initial x = firstRow x.
Proof. destruct x; reflexivity. Qed.
Definition observe c k : cell := (evalCircuit c (whole k),scan c (prefix k)).
Definition plusCell (a b : cell) : cell := (together (fst a) (fst b),priority (snd a) (snd b)).
Definition joinCell (a b : cell) : cell := (either (fst a) (fst b),possibilities (snd a) (snd b)).
Definition tupleCell k := joinCell (atRow k Empty) (atRow k Cons).

Lemma observe_wire a f k h :
  (forall y, atRow h y = observe (f y) k) ->
  observe (wire a f) k = observe a h.
Proof.
  intro H. unfold observe. rewrite wire_correct, scan_wire. f_equal.
  - f_equal. apply table_ext. intro x. unfold whole at 2. rewrite entry, read_row, H. reflexivity.
  - apply scan_ext. intro x. unfold prefix at 2. rewrite H. reflexivity.
Qed.

Definition collectCells (op : cell -> effect) (a k : consumers) :=
  pack (fun x => observe (feedCircuit (op (atRow a x))) k).
Section Check.
Variable q : spec.
Fixpoint analyze e (G : list atom) (k : consumers) : consumers :=
  match e with
  | Or a b =>
      let l := analyze a G k in let r := analyze b G k in
      pack (fun x => plusCell (atRow l x) (atRow r x))
  | Then a b => analyze a G (analyze b G k)
  | LetIn a b =>
      let bodies := pack (fun y => analyze b (y::G) k) in
      pack (fun x => atRow (analyze a G (pack (fun y => atRow (atRow bodies y) x))) x)
  | One a => collectCells (fun p => frontEffect (snd p)) (analyze a G initial) k
  | All a => collectCells (fun p => gather (fst p)) (analyze a G initial) k
  | AssertOne a => collectCells (fun p => ensure (fst p)) (analyze a G initial) k
  | Cases _ z s =>
      let t := analyze s G k in
      Four (atRow (analyze z G k) Zero) (joinCell (atRow t Zero) (atRow t Pos))
        (Unproved,Unsafe) (Unproved,Unsafe)
  | TupleCases _ z s =>
      Four (Unproved,Unsafe) (Unproved,Unsafe) (atRow (analyze z G k) Empty)
        (joinCell (tupleCell (analyze s (Zero::G) k)) (tupleCell (analyze s (Pos::G) k)))
  | _ => pack (fun x => observe (compile q e G x) k)
  end.
Lemma at_four (a b c d : cell) x : atRow (Four a b c d) x =
  match x with Zero => a | Pos => b | Empty => c | Cons => d end.
Proof. destruct x; reflexivity. Qed.
Theorem analyze_exact e : forall G k x,
  atRow (analyze e G k) x = observe (ordered q e G x) k.
Proof.
  induction e; intros G k x; cbn [analyze ordered]; rewrite ?pack_row; try reflexivity.
  - rewrite IHe1,IHe2. reflexivity.
  - rewrite IHe1. symmetry. apply observe_wire, IHe2.
  - unfold collectCells, firstCircuit. rewrite !pack_row, IHe.
    unfold observe at 2. cbn [snd]. now rewrite (scan_ext _ _ _ prefix_initial).
  - unfold collectCells, collectRows. rewrite !pack_row, IHe, read_row. reflexivity.
  - unfold collectCells, collectRows. rewrite !pack_row, IHe, read_row. reflexivity.
  - rewrite at_four. destruct x; rewrite ?IHe1, ?IHe2; reflexivity.
  - rewrite IHe1. symmetry. apply observe_wire. intro y. rewrite !pack_row. apply IHe2.
  - rewrite at_four. destruct x; unfold tupleCell;
      rewrite ?IHe1, ?IHe2; reflexivity.
Qed.
Definition sharedSummary G x e :=
  overLocals G (fun D => over (Group x) (whole (analyze e D initial))).
Definition checkOrdered G x e r := valid q && valid r && certifies (sharedSummary G x e) r.
Theorem shared_exact G x e : sharedSummary G x e = orderedSummary q G x e.
Proof.
  apply overLocals_ext. intro D. f_equal. apply table_ext. intro y.
  unfold whole. rewrite entry, analyze_exact, read_row. reflexivity.
Qed.
Theorem checkOrdered_exact G x e r : checkOrdered G x e r = true <->
  valid q = true /\ valid r = true /\ OrderedTyped q G x e r.
Proof. unfold checkOrdered. rewrite shared_exact. apply ordered_annotation. Qed.
End Check.
Print Assumptions analyze_exact.
Print Assumptions checkOrdered_exact.
