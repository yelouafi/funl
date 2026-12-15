(* Source clients for full observations. First construct the endpoints
   of each consistent interval, then show how two such observations
   suffice even for raw tables that cannot arise from source. *)
Require Import Sizes Review7Checks Review18Checks SetCollectors SetDemands.
From Coq Require Import List Arith Lia.
Import ListNotations.

Definition admissible (p : totalView) : Prop :=
  match p with Out _ (B l (Some h)) => 0 < h /\ l <= h | _ => True end.
Definition gives e p := width e = 0 /\ forall q G x, full (setCircuit q e G x) = p.
Lemma same_union s : union s s = s.
Proof. parts s; reflexivity. Qed.
Lemma join_id p : joinOut p p = p.
Proof.
  destruct p as [| |s [l [h|]]]; try reflexivity; cbn [joinOut]; rewrite same_union;
    unfold hull; cbn; now rewrite Nat.min_id, ?Nat.max_id.
Qed.
Lemma choose_gives a b p r : gives a p -> gives b r ->
  gives (Repros.choose a b) (joinOut p r).
Proof.
  intros [A P] [B R]. split.
  - unfold Repros.choose. cbn [width]. rewrite A,B. reflexivity.
  - intros q G x.
    change (joinOut (full (setCircuit q a G Zero))
       (joinOut (full (setCircuit q b G Zero)) (full (setCircuit q b G Pos))) = joinOut p r).
    now rewrite P,!R,join_id.
Qed.
Lemma add_gives a b p r : gives a p -> gives b r -> gives (Or a b) (addOut p r).
Proof.
  intros [A P] [B R]. split.
  - cbn [width]. rewrite A,B. reflexivity.
  - intros q G x. change (addOut (full (setCircuit q a G x)) (full (setCircuit q b G x)) = addOut p r).
    now rewrite P,R.
Qed.
Definition unitFor s := realize (Found s true).
Lemma unit_gives s : gives (unitFor s) (Out s single).
Proof. split; [|intros q G x]; parts s; reflexivity. Qed.
Fixpoint copiesOfSet s n :=
  match n with O => Fail Number | S i => Or (unitFor s) (copiesOfSet s i) end.
Lemma copies_give s n : gives (copiesOfSet s (S n)) (Out s (B (S n) (Some (S n)))).
Proof.
  induction n.
  - exact (add_gives _ (Fail Number) _ Quiet (unit_gives s) (conj eq_refl (fun _ _ _ => eq_refl))).
  - pose proof (add_gives _ _ _ _ (unit_gives s) IHn) as H. cbn [addOut] in H.
    rewrite same_union in H. exact H.
Qed.
(* Even the singleton tuple has only a nonempty count at Each. This
   realizes an unbounded static maximum without an infinite execution. *)
Definition unboundedSet s := Then (Then (Lit (Tup [0])) Each) (unitFor s).
Lemma unbounded_gives s : gives (unboundedSet s) (Out s nonempty).
Proof.
  destruct (unit_gives s) as [A P]. split.
  - unfold unboundedSet. cbn [width]. rewrite A. reflexivity.
  - intros q G x.
    change (match joinOut (full (setCircuit q (unitFor s) G Zero))
                (full (setCircuit q (unitFor s) G Pos)) with
       | Out s n => Out s (times nonempty n) | y => y end = Out s nonempty).
    now rewrite !P,join_id.
Qed.
Definition realizeFull p :=
  match p with
  | Unknown => Repros.bad
  | Quiet => Fail Number
  | Out s (B l h) => Repros.choose (copiesOfSet s l)
        (match h with Some n => copiesOfSet s n | None => Or (copiesOfSet s l) (unboundedSet s) end)
  end.
Lemma fail_gives : gives (Fail Number) Quiet.
Proof. split; reflexivity. Qed.
Lemma realize_ok p : admissible p -> gives (realizeFull p) p.
Proof.
  destruct p as [| |s [l [[|h]|]]]; cbn [admissible]; intros V;
    try solve [split; reflexivity|lia].
  - destruct l as [|l].
    + exact (choose_gives _ _ _ _ fail_gives (copies_give s h)).
    + pose proof (choose_gives _ _ _ _ (copies_give s l) (copies_give s h)) as H.
      cbn [joinOut] in H. rewrite same_union in H.
      unfold hull in H. cbn [lo hi lift2] in H.
      rewrite Nat.min_l, Nat.max_r in H by lia. exact H.
  - destruct l as [|l].
    + exact (choose_gives _ _ _ _ fail_gives (add_gives _ _ _ _ fail_gives (unbounded_gives s))).
    + pose proof (choose_gives _ _ _ _ (copies_give s l)
        (add_gives _ _ _ _ (copies_give s l) (unbounded_gives s))) as H.
      cbn [addOut joinOut] in H. rewrite !same_union in H.
      unfold hull, plus in H. cbn [lo hi lift2] in H. rewrite Nat.min_l in H by lia. exact H.
Qed.
Lemma add_quiet p : addOut p Quiet = p.
Proof. destruct p; reflexivity. Qed.
Lemma full_one c : full (Scale single c) = full c.
Proof. unfold full. now rewrite (alike_sees _ _ (alike_single c)). Qed.
Definition fullClient (k : atom -> totalView) :=
  Repros.select4 (realizeFull (k Zero)) (realizeFull (k Pos))
    (realizeFull (k Empty)) (realizeFull (k Cons)).
Lemma full_branch a b : full (Branch a b) = joinOut (full a) (full b).
Proof. reflexivity. Qed.
Lemma quiet_add p : addOut Quiet p = p.
Proof. destruct p; reflexivity. Qed.
Lemma full_both a b : full (Both a b) = addOut (full a) (full b).
Proof. reflexivity. Qed.
Theorem witness_ok k : (forall x, admissible (k x)) ->
  width (fullClient k) = 0 /\ forall q G x, full (setCircuit q (fullClient k) G x) = k x.
Proof.
  intro V. assert (A : forall x, width (realizeFull (k x)) = 0) by
    (intro x; exact (proj1 (realize_ok _ (V x)))).
  assert (B : forall x q G y, full (setCircuit q (realizeFull (k x)) G y) = k x) by
    (intro x; exact (proj2 (realize_ok _ (V x)))).
  unfold fullClient,Repros.select4. split; [cbn [width]; rewrite !A; reflexivity|].
  intros q G x. destruct x;
    cbn [setCircuit compile seqRows bindRows wire nth_error tupleBranch];
    unfold seqRows,bindRows,collectRows; cbn [wire]; rewrite full_both.
  - change (addOut (full (setCircuit q (realizeFull (k Zero)) (Zero::G) Zero)) Quiet = k Zero).
    now rewrite B,add_quiet.
  - change (addOut (joinOut (full (setCircuit q (realizeFull (k Pos)) (Pos::G) Zero))
        (full (setCircuit q (realizeFull (k Pos)) (Pos::G) Pos))) Quiet = k Pos).
    now rewrite !B,join_id,add_quiet.
  - rewrite quiet_add. change (full (Scale single (setCircuit q (realizeFull (k Empty)) (Empty::G) Empty)) = k Empty).
    now rewrite full_one,B.
  - rewrite quiet_add. change (full (Scale single
      (Branch (tupleBranch (setCircuit q (realizeFull (k Cons)) (Zero::Cons::G)))
              (tupleBranch (setCircuit q (realizeFull (k Cons)) (Pos::Cons::G))))) = k Cons).
    unfold tupleBranch. now rewrite full_one,!full_branch,!B,!join_id.
Qed.

(* Two admissible readings jointly recover the result under any
   consumer, including impossible counts and non-silent zero maxima. *)
(* lows preserves class membership and the lower endpoint. highs
   preserves the upper endpoint and turns a zero maximum into silence. *)
Definition lows p :=
  match p with Out s b => Out s (B (lo b) None) | _ => p end.
Definition highs p :=
  match p with
  | Out _ (B _ (Some 0)) => Quiet
  | Out _ b => Out (Nums Low) (B 0 (hi b))
  | _ => p
  end.
Lemma recover a b : lows a = lows b -> highs a = highs b -> a = b.
Proof.
  destruct a as [| |s [l [[|u]|]]], b as [| |t [m [[|v]|]]]; cbn; congruence.
Qed.
Definition multOut n p := match p with Out s b => Out s (times n b) | _ => p end.
Record projection (f : totalView -> totalView) : Prop := {
  allowed : forall p, admissible (f p);
  idem : forall p, f p = f (f p);
  add_proj : forall p r, f (addOut p r) = f (addOut (f p) (f r));
  join_proj : forall p r, f (joinOut p r) = f (joinOut (f p) (f r));
  mult_proj : forall n p, f (multOut n p) = f (multOut n (f p))
}.
Lemma low_proj : projection lows.
Proof. constructor; intros; destruct p; try destruct r; reflexivity || exact I. Qed.
Lemma high_proj : projection highs.
Proof.
  constructor; intros; destruct p as [| |s [l [[|u]|]]];
    try destruct r as [| |t [m [[|v]|]]]; try reflexivity; try exact I; try (cbn;lia).
  all: try solve [destruct n as [i [[|h]|]]; cbn; now rewrite ?Nat.mul_0_r].
  all: cbn; now rewrite ?Nat.add_0_r.
Qed.
Fixpoint readingOf c (k : atom -> totalView) :=
  match c with
  | Reject => Unknown | Stop => Quiet | Read x => k x
  | Both a b => addOut (readingOf a k) (readingOf b k)
  | Branch a b => joinOut (readingOf a k) (readingOf b k)
  | Scale n a => multOut n (readingOf a k)
  end.
Lemma reading_fst c k : fst (see c k) = readingOf c (fun x => fst (k x)).
Proof.
  induction c; cbn [see readingOf addViews joinViews scaleViews fst]; rewrite ?IHc1,?IHc2,?IHc.
  all: try reflexivity. destruct (readingOf _ _); reflexivity.
Qed.
Lemma projection_correct f (P : projection f) c k :
  f (readingOf c k) = f (readingOf c (fun x => f (k x))).
Proof.
  induction c; cbn [readingOf]; try reflexivity.
  - apply (idem _ P).
  - rewrite (add_proj _ P),IHc1,IHc2. symmetry. apply (add_proj _ P).
  - rewrite (join_proj _ P),IHc1,IHc2. symmetry. apply (join_proj _ P).
  - rewrite (mult_proj _ P),IHc. symmetry. apply (mult_proj _ P).
Qed.
Lemma all_readings c d :
  (forall k, (forall x, admissible (k x)) -> readingOf c k = readingOf d k) ->
  forall k, readingOf c k = readingOf d k.
Proof.
  intros H k. apply recover.
  - rewrite (projection_correct _ low_proj), (projection_correct _ low_proj d).
    rewrite (H _ (fun x => allowed _ low_proj (k x))). reflexivity.
  - rewrite (projection_correct _ high_proj), (projection_correct _ high_proj d).
    rewrite (H _ (fun x => allowed _ high_proj (k x))). reflexivity.
Qed.

Lemma reading_ext c k h : (forall x, k x = h x) -> readingOf c k = readingOf c h.
Proof. intro H. induction c; cbn [readingOf]; congruence. Qed.
Lemma read_bind q G x e f :
    full (setCircuit q (Then e f) G x) =
    readingOf (setCircuit q e G x) (fun y => full (setCircuit q f G y)).
Proof.
  unfold full. cbn [setCircuit]. unfold seqRows.
  rewrite (see_wire _ _ _ (fun y => see (setCircuit q f G y) identityView))
    by reflexivity. apply reading_fst.
Qed.
Lemma reads_closed q G x e k (H : forall x, admissible (k x)) :
    full (setCircuit q (Then e (fullClient k)) G x) = readingOf (setCircuit q e G x) k.
Proof. rewrite read_bind. apply reading_ext,(proj2 (witness_ok k H)). Qed.

(* Equality of abstract interfaces iff equality under closed source clients,
   on the specified input and local assignment. The full and first
   components need not be realized by the same client. *)
Definition sourceAgreement q G x a b :=
  forall f, width f = 0 ->
  see (setCircuit q (Then a f) G x) identityView =
  see (setCircuit q (Then b f) G x) identityView.
Theorem abstract_source q G x a b :
  alike (setCircuit q a G x) (setCircuit q b G x) <-> sourceAgreement q G x a b.
Proof.
  split.
  - intros E f _. cbn [setCircuit]. unfold seqRows.
    apply alike_sees,alike_wire; auto using alike_refl.
  - intro H. apply exact_consumers. intro k. apply injective_projections.
    + rewrite !reading_fst. apply all_readings. intros h V.
      rewrite <- !reads_closed by exact V. unfold full.
      now rewrite (H _ (proj1 (witness_ok h V))).
    + rewrite <- !source_demand. unfold observeWith.
      cbn [setCircuit]. rewrite !take_again.
      exact (f_equal (@snd _ _) (H _ (client_closed _))).
Qed.
Print Assumptions witness_ok.
Print Assumptions all_readings.
Print Assumptions abstract_source.
