(* The two readings of the same circuit, now with exact class unions.
   Projection is a proof technique. The checker computes both readings
   together, without enumerating relabellings or consumers. *)
Require Import Sizes.
Require Export AnswerSets.
From Coq Require Import Bool Arith.

Inductive totalView := Unknown | Quiet | Out (s : classes) (b : bounds).
Inductive firstView := Risk | Absent | Found (s : classes) (sure : bool).
Definition views := (totalView * firstView)%type.
Definition identityView x : views := (Out (singleton x) single, Found (singleton x) true).

Definition addOut p r :=
  match p,r with
  | Unknown,_ | _,Unknown => Unknown
  | Quiet,_ => r | _,Quiet => p
  | Out c a,Out d b => Out (union c d) (plus a b)
  end.
Definition joinOut p r :=
  match p,r with
  | Unknown,_ | _,Unknown => Unknown
  | Quiet,Quiet => Quiet
  | Quiet,Out d b => Out d (hull zero b)
  | Out c a,Quiet => Out c (hull a zero)
  | Out c a,Out d b => Out (union c d) (hull a b)
  end.
Definition addFirst a b :=
  match a with
  | Risk => Risk | Absent => b | Found _ true => a
  | Found c false => match b with
      | Risk => Risk | Absent => a | Found d t => Found (union c d) t end
  end.
Definition joinFirst a b :=
  match a,b with
  | Risk,_ | _,Risk => Risk
  | Absent,Absent => Absent
  | Found c _,Absent | Absent,Found c _ => Found c false
  | Found c s,Found d t => Found (union c d) (s && t)
  end.
Definition addViews (a b : views) : views := (addOut (fst a) (fst b), addFirst (snd a) (snd b)).
Definition joinViews (a b : views) : views := (joinOut (fst a) (fst b), joinFirst (snd a) (snd b)).
Definition scaleViews n (a : views) : views :=
  (match fst a with Out c b => Out c (times n b) | p => p end,
   match snd a with Found c t => Found c ((1 <=? lo n) && t) | h => h end).
Fixpoint see c (k : atom -> views) : views :=
  match c with
  | Read x => k x | Stop => (Quiet,Absent) | Reject => (Unknown,Risk)
  | Both a b => addViews (see a k) (see b k)
  | Branch a b => joinViews (see a k) (see b k)
  | Scale n a => scaleViews n (see a k)
  end.
Definition full c := fst (see c identityView).
Definition headView c := snd (see c identityView).
Definition totalAs g p :=
  match p with Unknown => Unproved | Quiet => Silent | Out s b => Stream (project g s) b end.
Definition firstAs g p :=
  match p with Risk => Unsafe | Absent => Miss | Found s t => Hit (project g s) t end.
Definition asTable g (k : atom -> views) := tabulate (fun x => totalAs g (fst (k x))).
Definition asDemand g (k : atom -> views) x := firstAs g (snd (k x)).
Lemma see_whole c k g : totalAs g (fst (see c k)) = evalCircuit c (asTable g k).
Proof.
  induction c; cbn [see evalCircuit addViews joinViews scaleViews fst]; try reflexivity.
  - unfold asTable. now rewrite entry.
  - rewrite <- IHc1, <- IHc2. destruct (fst (see c1 k)),(fst (see c2 k));
      cbn [addOut totalAs together]; now rewrite ?project_union.
  - rewrite <- IHc1, <- IHc2. destruct (fst (see c1 k)),(fst (see c2 k));
      cbn [joinOut totalAs either]; now rewrite ?project_union.
  - rewrite <- IHc. destruct (fst (see c k)); reflexivity.
Qed.
Lemma see_first c k g : firstAs g (snd (see c k)) = scan c (asDemand g k).
Proof.
  induction c; cbn [see scan addViews joinViews scaleViews snd]; try reflexivity.
  - rewrite <- IHc1, <- IHc2. destruct (snd (see c1 k)) as [| |s []], (snd (see c2 k));
      cbn [addFirst firstAs priority]; now rewrite ?project_union.
  - rewrite <- IHc1, <- IHc2. destruct (snd (see c1 k)),(snd (see c2 k));
      cbn [joinFirst firstAs possibilities]; now rewrite ?project_union.
  - rewrite <- IHc. destruct (snd (see c k)); reflexivity.
Qed.
Lemma total_ext a b : (forall g, totalAs g a = totalAs g b) -> a = b.
Proof.
  intro H. pose proof (H Exact) as E. destruct a,b; try reflexivity; try discriminate.
  injection E as _ B. subst. f_equal. apply project_ext. intro g. specialize (H g). now injection H.
Qed.
Lemma first_ext a b : (forall g, firstAs g a = firstAs g b) -> a = b.
Proof.
  intro H. pose proof (H Exact) as E. destruct a,b; try reflexivity; try discriminate.
  injection E as _ B. subst. f_equal. apply project_ext. intro g. specialize (H g). now injection H.
Qed.
Lemma alike_sees a b : alike a b -> forall k, see a k = see b k.
Proof.
  intros [A B] k. apply injective_projections.
  - apply total_ext. intro g. now rewrite !see_whole,A.
  - apply first_ext. intro g. now rewrite !see_first,B.
Qed.
Lemma full_as c g :
  totalAs g (full c) = evalCircuit c (tabulate (fun x => Stream (g x) single)).
Proof. unfold full. rewrite see_whole. reflexivity. Qed.
Lemma head_as c g : firstAs g (headView c) = scan c (fun x => Hit (g x) true).
Proof.
  unfold headView. rewrite see_first. apply scan_ext. intro x. destruct x; reflexivity.
Qed.

(* Only a collector needs to turn an observation back into a producer.
   Consult exactly the rows in the set, with no intermediate shape. *)
Definition deliver p :=
  match p with
  | Unknown => Reject | Quiet => Stop
  | Out s n => Scale n (pickSet Branch s Read)
  end.
Definition firstOut h :=
  match h with Risk => Unknown | Absent => Quiet
    | Found s b => Out s (if b then single else optional) end.
Definition assertOut p :=
  match p with
  | Out s b => if subcount b single then Out s single else Unknown
  | _ => Unknown end.
Definition takeSet c := deliver (firstOut (headView c)).
Definition assertSet c := deliver (assertOut (full c)).
Lemma deliver_round p : evalCircuit (deliver p) emit = totalAs Exact p.
Proof.
  destruct p as [| |s b]; try reflexivity.
  replace (evalCircuit (deliver (Out s b)) emit) with
    (scale b (Stream (project Exact s) single)) by (parts s; reflexivity).
  cbn [scale]. now rewrite Review7Checks.times_single.
Qed.
Lemma first_project g h : totalAs g (firstOut h) = frontEffect (firstAs g h).
Proof. destruct h; reflexivity. Qed.
Lemma assert_project g p : totalAs g (assertOut p) = ensure (totalAs g p).
Proof. destruct p; try reflexivity. cbn [assertOut totalAs ensure]. now destruct (subcount b single). Qed.
Lemma take_again c : headView (takeSet c) = headView c.
Proof. unfold takeSet. destruct (headView c) as [| |s []]; try reflexivity; parts s; reflexivity. Qed.
Lemma deliver_normal p : canonical (totalAs Exact p) -> normalized (deliver p).
Proof. destruct p as [| |s b]; try exact (fun H => H). parts s; cbn; tauto. Qed.
Print Assumptions alike_sees.
Print Assumptions deliver_round.
