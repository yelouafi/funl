(* Four disjoint observations of a ground value. Only atoms index the
   consumer table. A joined input is always interpreted by its members. *)
Require Import Core Erasure Sizes Branching BranchCompatibility StreamBounds StreamInclusion.
From Coq Require Import List Bool Arith.
Import ListNotations.

Inductive atom := Zero | Pos | Empty | Cons.
Definition classify v :=
  match v with Num 0 => Zero | Num (S _) => Pos | Tup [] => Empty | Tup (_::_) => Cons end.
Definition family a := match a with Zero | Pos => Number | Empty | Cons => Tuple end.
Definition matches t a := narrower (family a) t.
Lemma classify_spec t v : matches t (classify v) <-> has t v.
Proof. unfold matches, narrower. destruct t,v as [[|n]|[|n ns]]; simpl; intuition discriminate. Qed.

Inductive category := Exact (a : atom) | Group (t : shape).
Definition coarse c := match c with Exact a => family a | Group t => t end.
Definition belongs c a :=
  match c with Exact x => a = x | Group t => matches t a end.
Definition below c d := forall a, belongs c a -> belongs d a.
Definition merge c d :=
  match c,d with
  | Exact Zero, Exact Zero | Exact Pos, Exact Pos
  | Exact Empty, Exact Empty | Exact Cons, Exact Cons => c
  | _,_ => Group (join (coarse c) (coarse d))
  end.
Lemma below_refl c : below c c.
Proof. firstorder. Qed.
Lemma below_trans c d e : below c d -> below d e -> below c e.
Proof. firstorder. Qed.
Lemma below_group c t : below c (Group t) <-> narrower (coarse c) t.
Proof.
  split.
  - intros H. destruct c as [x|[| |]],t; try reflexivity; try exact (H x eq_refl);
      first [exact (H Zero eq_refl)|exact (H Empty eq_refl)|
             exfalso; exact (Bool.diff_false_true (H Zero eq_refl))|
             exfalso; exact (Bool.diff_false_true (H Empty eq_refl))].
  - intros N a A. destruct c as [x|s]; [unfold belongs in A; subst; exact N|].
    exact (narrower_trans _ _ _ A N).
Qed.
Lemma merge_left c d : below c (merge c d).
Proof.
  destruct c as [[| | |]|[| |]],d as [[| | |]|[| |]];
    first [apply below_refl|apply below_group; reflexivity].
Qed.
Lemma merge_right c d : below d (merge c d).
Proof.
  destruct c as [[| | |]|[| |]],d as [[| | |]|[| |]];
    first [apply below_refl|apply below_group; reflexivity].
Qed.
Lemma merge_below c d e : below c e -> below d e -> below (merge c d) e.
Proof.
  destruct e as [a|t].
  - assert (H : forall c, below c (Exact a) -> c = Exact a).
    { intros [b|[| |]] A.
      - now rewrite (A b eq_refl).
      - pose proof (A Zero eq_refl). pose proof (A Pos eq_refl). simpl in *; congruence.
      - pose proof (A Empty eq_refl). pose proof (A Cons eq_refl). simpl in *; congruence.
      - pose proof (A Zero eq_refl). pose proof (A Pos eq_refl). simpl in *; congruence. }
    intros C D. rewrite (H _ C), (H _ D). destruct a; apply below_refl.
  - rewrite !below_group. replace (coarse (merge c d)) with (join (coarse c) (coarse d))
      by (destruct c as [[| | |]|[| |]],d as [[| | |]|[| |]]; reflexivity).
    apply join_below.
Qed.

Inductive effect := Unproved | Silent | Stream (c : category) (b : bounds).
Definition precise p r : Prop :=
  match r with
  | Unproved => True
  | Silent => match p with Silent => True | _ => False end
  | Stream d b =>
      match p with
      | Unproved => False
      | Silent => subcount zero b = true
      | Stream c a => below c d /\ subcount a b = true
      end
  end.
Definition claimOf (q : spec) := Stream (Group (fst q)) (snd q).
Definition certifies p (q : spec) :=
  match p with
  | Unproved => false
  | Silent => subcount zero (snd q)
  | Stream c b => fits (coarse c,b) q
  end.
Lemma certified_iff p q : certifies p q = true <-> precise p (claimOf q).
Proof.
  destruct p; simpl; try tauto; try (split; intuition discriminate).
  unfold fits. simpl. rewrite below_group, andb_true_iff. reflexivity.
Qed.
Lemma precise_refl p : precise p p.
Proof. destruct p; simpl; auto using below_refl, subcount_refl. Qed.
Lemma precise_trans p r s : precise p r -> precise r s -> precise p s.
Proof. destruct p,r,s; simpl; intuition (eauto using below_trans, subcount_trans). Qed.

(* Alternatives of a case are exclusive. Both sides of Or contribute. *)
Definition either p r :=
  match p,r with
  | Unproved,_ | _,Unproved => Unproved
  | Silent,Silent => Silent
  | Silent,Stream d b => Stream d (hull zero b)
  | Stream c a,Silent => Stream c (hull a zero)
  | Stream c a,Stream d b => Stream (merge c d) (hull a b)
  end.
Definition together p r :=
  match p,r with
  | Unproved,_ | _,Unproved => Unproved
  | Silent,_ => r | _,Silent => p
  | Stream c a,Stream d b => Stream (merge c d) (plus a b)
  end.
Lemma either_bounds p r : precise p (either p r) /\ precise r (either p r).
Proof.
  destruct p,r; simpl; auto 8 using below_refl, hull_left, hull_right, merge_left, merge_right.
Qed.
Lemma either_sup p r s : precise p s -> precise r s -> precise (either p r) s.
Proof.
  destruct p,r,s; simpl; intuition (auto using hull_sub, merge_below).
Qed.
Lemma either_iff p r s : precise (either p r) s <-> precise p s /\ precise r s.
Proof.
  destruct (either_bounds p r). split; [intro; split; eapply precise_trans; eauto|].
  intros [A B]. now apply either_sup.
Qed.

(* A data table gives extensional equality without an axiom. In particular,
   passing the right table into Then shares the work across all four inputs. *)
Record table := Table { atZero : effect; atPos : effect; atEmpty : effect; atCons : effect }.
Definition get k x :=
  match x with Zero => atZero k | Pos => atPos k | Empty => atEmpty k | Cons => atCons k end.
Coercion get : table >-> Funclass.
Definition tabulate (f : atom -> effect) := Table (f Zero) (f Pos) (f Empty) (f Cons).
Lemma entry f x : tabulate f x = f x.
Proof. destruct x; reflexivity. Qed.
Lemma table_ext (k h : table) : (forall x, k x = h x) -> k = h.
Proof.
  destruct k,h. intro H. f_equal; [apply (H Zero)|apply (H Pos)|apply (H Empty)|apply (H Cons)].
Qed.
Definition better (k h : table) := forall x, precise (k x) (h x).
Lemma better_refl k : better k k.
Proof. intro; apply precise_refl. Qed.
Definition over c (k : table) :=
  match c with
  | Exact a => k a
  | Group Number => either (k Zero) (k Pos)
  | Group Tuple => either (k Empty) (k Cons)
  | Group Any => either (either (k Zero) (k Pos)) (either (k Empty) (k Cons))
  end.
Lemma over_iff c k p : precise (over c k) p <-> forall a, belongs c a -> precise (k a) p.
Proof.
  destruct c as [x|[| |]]; cbn [over]; rewrite ?either_iff.
  { split; [now intros H a -> | intro H; apply H; reflexivity]. }
  all: split; [intros H [| | |] M; try discriminate; tauto|intro H; repeat split; apply H; reflexivity].
Qed.
Lemma over_member c (k : table) a : belongs c a -> precise (k a) (over c k).
Proof. apply (proj1 (over_iff _ _ _) (precise_refl _)). Qed.
Lemma more_over c d k h : below c d -> better k h -> precise (over c k) (over d h).
Proof.
  intros A B. apply over_iff. intros x X. eapply precise_trans; [apply B|apply over_member;auto].
Qed.

Definition emit := tabulate (fun a => Stream (Exact a) single).
Definition scale b p := match p with Stream c a => Stream c (times b a) | _ => p end.
Definition feed p k := match p with Stream c a => scale a (over c k) | _ => p end.
Definition once p := match p with Stream c b => Stream c (take1 b) | _ => p end.
Definition ensure p :=
  match p with
  | Stream c b => if subcount b single then Stream c single else Unproved
  | _ => Unproved
  end.
Definition gather p :=
  match p with
  | Silent => Stream (Exact Empty) single
  | Stream c b =>
      if subtype (coarse c) Number then
        Stream (if 1 <=? lo b then Exact Cons else Group Tuple) single
      else Unproved
  | Unproved => Unproved
  end.
(* Self is the only source of an external count. Normalize there, before
   inspecting the consumer. Silent includes Cut and cannot skip an Or arm. *)
Definition reply (q : spec) :=
  match hi (snd q) with Some 0 => Silent | _ => claimOf q end.
