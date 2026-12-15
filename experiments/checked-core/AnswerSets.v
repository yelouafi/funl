(* Nonempty subsets of four classes. Silence is already a separate
   effect. This representation has 3 + 3 + 9 inhabitants, no junk. *)
Require Import Sizes.
Require Export OrderedCore.
From Coq Require Import Bool Arith.

Inductive part := Low | High | Pair.
Inductive classes := Nums (n : part) | Tups (t : part) | Mixed (n t : part).
Definition singleton x :=
  match x with Zero => Nums Low | Pos => Nums High
             | Empty => Tups Low | Cons => Tups High end.
Definition pickPart {A} (op : A -> A -> A) p a b :=
  match p with Low => a | High => b | Pair => op a b end.
Definition pickSet {A} (op : A -> A -> A) s (k : atom -> A) :=
  let n p := pickPart op p (k Zero) (k Pos) in
  let t p := pickPart op p (k Empty) (k Cons) in
  match s with Nums p => n p | Tups p => t p | Mixed p q => op (n p) (t q) end.
Definition contains s x := pickSet orb s (fun y => if atom_eq x y then true else false).
Definition combine a b :=
  match a,b with Low,Low => Low | High,High => High | _,_ => Pair end.
Definition union a b :=
  match a,b with
  | Nums p,Nums q => Nums (combine p q)
  | Tups p,Tups q => Tups (combine p q)
  | Nums p,Tups q | Tups q,Nums p => Mixed p q
  | Nums p,Mixed q r | Mixed q r,Nums p => Mixed (combine p q) r
  | Tups p,Mixed q r | Mixed q r,Tups p => Mixed q (combine p r)
  | Mixed p q,Mixed r s => Mixed (combine p r) (combine q s)
  end.
Ltac parts s := destruct s as [[]|[]|[] []].
Lemma contains_union a b x :
  contains (union a b) x = (contains a x || contains b x).
Proof. parts a; parts b; destruct x; reflexivity. Qed.
Lemma classes_ext a b : (forall x, contains a x = contains b x) -> a = b.
Proof.
  intro H. pose proof (H Zero). pose proof (H Pos). pose proof (H Empty). pose proof (H Cons).
  parts a; parts b; solve [reflexivity|discriminate].
Qed.

(* Reinterpret every atom as an arbitrary old category. All these
   projections commute with union. Together they separate sets. *)
Definition project g s := pickSet merge s g.
Lemma project_single g x : project g (singleton x) = g x.
Proof. destruct x; reflexivity. Qed.
Lemma project_below g s d :
  below (project g s) d <-> forall x, contains s x = true -> below (g x) d.
Proof.
  assert (M : forall a b, below (merge a b) d <-> below a d /\ below b d).
  { intros a b. split; [intro H; split; eapply below_trans; [apply merge_left|exact H|apply merge_right|exact H]|].
    intros [A B]. now apply merge_below. }
  parts s; cbn [project pickSet pickPart]; rewrite ?M.
  all:
    split; [intros H x E; destruct x; try discriminate; tauto|intro H; repeat split; apply H; reflexivity].
Qed.
Lemma below_equal a b : below a b -> below b a -> a = b.
Proof.
  intros A B. destruct a as [[| | |]|[| |]], b as [[| | |]|[| |]];
    first [reflexivity | exfalso;
      first [discriminate (A Zero eq_refl)|discriminate (A Pos eq_refl)|
        discriminate (A Empty eq_refl)|discriminate (A Cons eq_refl)|
        discriminate (B Zero eq_refl)|discriminate (B Pos eq_refl)|
        discriminate (B Empty eq_refl)|discriminate (B Cons eq_refl)]].
Qed.
Lemma project_union g a b :
  project g (union a b) = merge (project g a) (project g b).
Proof.
  assert (E : forall d, below (project g (union a b)) d <->
    below (project g a) d /\ below (project g b) d).
  { intro d. rewrite !project_below. setoid_rewrite contains_union.
    setoid_rewrite orb_true_iff. firstorder. }
  apply below_equal.
  - apply E. auto using merge_left, merge_right.
  - destruct (proj1 (E _) (below_refl _)). now apply merge_below.
Qed.
Definition mark x y := Exact (if atom_eq x y then Zero else Pos).
Lemma detects x s : belongs (project (mark x) s) Zero <-> contains s x = true.
Proof.
  destruct x; parts s; cbn; split; intros; try reflexivity; discriminate.
Qed.
Lemma project_ext a b : (forall g, project g a = project g b) -> a = b.
Proof.
  intro H. apply classes_ext. intro x. apply eq_true_iff_eq.
  rewrite <- !detects, H. reflexivity.
Qed.
