(* Give the same rules exact sets of classes. Shape contracts still
   describe callers. Only the boundary to a contract needs rounding. *)
Require Export OrderedDerivation SetObservations.
From Coq Require Import List Bool.
Import ListNotations.

Definition giveSet p (k : four views) :=
  match p with
  | Unknown => (Unknown,Risk)
  | Quiet => (Quiet,Absent)
  | Out s n => scaleViews n (pickSet joinViews s (atRow k))
  end.
Definition widenClasses c :=
  match c with
  | Exact x => singleton x
  | Group Number => Nums Pair | Group Tuple => Tups Pair | Group Any => Mixed Pair Pair
  end.
Definition liftEffect p :=
  match p with Unproved => Unknown | Silent => Quiet | Stream c b => Out (widenClasses c) b end.
Definition setReading := Reading (Quiet,Absent) (Unknown,Risk) (pack identityView)
  addViews joinViews scaleViews
  (fun p => giveSet (firstOut (snd p)))
  (fun p => giveSet (liftEffect (gather (totalAs Exact (fst p)))))
  (fun p => giveSet (assertOut (fst p)))
  (fun p => totalAs Exact (fst p)).
Definition SetTyped := Derivable setReading.
Definition analyzeSets := solveRows setReading.
Definition setSummary q G x e := overLocals G (fun D =>
  let m := analyzeSets q e D (pack identityView) in
  over (Group x) (tabulate (fun a => totalAs Exact (fst (atRow m a))))).
Definition checkSets q G x e r := valid q && valid r && certifies (setSummary q G x e) r.
Theorem set_decision q G x e r : checkSets q G x e r = true <->
  valid q = true /\ valid r = true /\ SetTyped q G x e r.
Proof.
  unfold checkSets, setSummary, SetTyped. rewrite !andb_true_iff, certified_iff,
    locals_iff, derivable_iff. setoid_rewrite over_iff. setoid_rewrite entry.
  split; [intros [[Q V] T]|intros [Q [V T]]]; repeat split; auto.
  - intros D a A M. exact (T D A a M).
  - intros D A a M. exact (T D a A M).
Qed.

(* The finite circuit representation. One and AssertOne deliver the
   actual set. All builds a tuple, as before. *)
Section Representation.
Variable q : spec.
Fixpoint setCircuit e (G : list atom) : rows :=
  match e with
  | Or a b => fun x => Both (setCircuit a G x) (setCircuit b G x)
  | Then a b => seqRows (setCircuit a G) (setCircuit b G)
  | LetIn a b => bindRows (setCircuit a G) (fun y => setCircuit b (y::G))
  | One a => fun x => takeSet (setCircuit a G x)
  | All a => collectRows gather (setCircuit a G)
  | AssertOne a => fun x => assertSet (setCircuit a G x)
  | Cases _ z s => fun x => match x with
    | Zero => setCircuit z G Zero
    | Pos => Branch (setCircuit s G Zero) (setCircuit s G Pos)
    | _ => Reject end
  | TupleCases _ z s => fun x => match x with
    | Empty => setCircuit z G Empty
    | Cons => Branch (tupleBranch (setCircuit s (Zero::G))) (tupleBranch (setCircuit s (Pos::G)))
    | _ => Reject end
  | _ => compile q e G
  end.

Lemma see_wire c f k h : (forall y, h y = see (f y) k) ->
    see (wire c f) k = see c h.
Proof. intro E. induction c; cbn [wire see]; congruence. Qed.
Lemma see_ext c k h : (forall x, k x = h x) -> see c k = see c h.
Proof. intro E. induction c; cbn [see]; congruence. Qed.
Lemma see_give p k : giveSet p k = see (deliver p) (atRow k).
Proof. destruct p as [| |s n]; try reflexivity. parts s; reflexivity. Qed.
Lemma see_offer p k : offer setReading p k = see (feedCircuit p) (atRow k).
Proof. destruct p as [| |[x|[| |]] n]; reflexivity. Qed.
Lemma see_initial c : see c (atRow (identityRows setReading)) = see c identityView.
Proof. apply see_ext, pack_row. Qed.
Lemma see_all p k : giveSet (liftEffect p) k = see (feedCircuit p) (atRow k).
Proof. destruct p as [| |[x|[| |]] n]; try reflexivity. destruct x; reflexivity. Qed.
Lemma read_four (a b c d : views) x : atRow (Four a b c d) x =
  match x with Zero => a | Pos => b | Empty => c | Cons => d end.
Proof. destruct x; reflexivity. Qed.
Theorem set_analysis e : forall G k x,
    atRow (analyzeSets q e G k) x = see (setCircuit e G x) (atRow k).
Proof.
  unfold analyzeSets. induction e; intros G k x; cbn [solveRows setCircuit]; rewrite ?pack_row;
    try reflexivity; try solve [destruct x; try reflexivity; apply see_offer].
  all: try solve [unfold addRow,consRow; cbn [compile]; destruct (nth_error G index) as [[| | |]|];
      destruct x; reflexivity].
  - rewrite IHe1,IHe2. reflexivity.
  - rewrite IHe1. symmetry. apply see_wire, IHe2.
  - rewrite IHe,see_initial. apply see_give.
  - unfold collectRows. rewrite IHe,see_initial,read_row.
    cbn [gatherRow setReading]. fold (full (setCircuit e G x)).
    rewrite full_as. apply see_all.
  - rewrite IHe,see_initial. apply see_give.
  - rewrite read_four. destruct x; rewrite ?IHe1,?IHe2; reflexivity.
  - rewrite IHe1. symmetry. apply see_wire. intro y. rewrite !pack_row. apply IHe2.
  - rewrite read_four. destruct x; rewrite ?IHe1,?IHe2; reflexivity.
Qed.
Theorem set_rules G x e r : SetTyped q G x e r <->
  forall D a, assigns G D -> matches x a ->
    precise (evalCircuit (setCircuit e D a) emit) (claimOf r).
Proof.
  unfold SetTyped. rewrite derivable_iff.
  assert (P : forall D a, public setReading (atRow (analyzeSets q e D (identityRows setReading)) a)
                       = evalCircuit (setCircuit e D a) emit).
  { intros. rewrite set_analysis, see_initial. apply full_as. }
  split; intros H D a V W; specialize (H D a V W); [rewrite <- P|rewrite <- P in H]; exact H.
Qed.
End Representation.
Print Assumptions set_decision.
Print Assumptions set_analysis.
Print Assumptions set_rules.
