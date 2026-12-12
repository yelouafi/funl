(* A compositional refinement of the termination check. Compile the body
   once, independently of the input rank, into a recurrence on bounds. *)
Require Import Core.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Definition rank v := match v with Num n => n | Tup xs => length xs end.

(* Distances are measured from the input of this invocation. A zero
   distance is useful information, but does not justify recursion. *)
Inductive gap := Exact (d : nat) | AtLeast (d : nat) | Untracked.
Definition holds root g r :=
  match g with
  | Exact d => r + d = root
  | AtLeast d => r + d <= root
  | Untracked => True
  end.
Definition tracks root g v := holds root g (rank v).
Definition strict g :=
  match g with Exact (S _) | AtLeast (S _) => true | _ => false end.
Definition down g :=
  match g with
  | Exact d => Exact (S d)
  | AtLeast d => AtLeast (S d)
  | Untracked => Untracked
  end.
Definition up g :=
  match g with
  | Exact (S d) => Exact d
  | AtLeast (S d) => AtLeast d
  | _ => Untracked
  end.
Definition merge a b :=
  match a, b with
  | Exact i, Exact j => if i =? j then Exact i else AtLeast (Nat.min i j)
  | AtLeast i, Exact j | Exact i, AtLeast j | AtLeast i, AtLeast j =>
      AtLeast (Nat.min i j)
  | _, _ => Untracked
  end.

Lemma strict_lt root g r : strict g = true -> holds root g r -> r < root.
Proof. destruct g as [[|d]|[|d]|]; simpl; intros; try discriminate; lia. Qed.
Lemma down_ok root g r : holds root g (S r) -> holds root (down g) r.
Proof. destruct g; simpl; intuition lia. Qed.
Lemma up_ok root g r : holds root g r -> holds root (up g) (S r).
Proof. destruct g as [[|d]|[|d]|]; simpl; intuition lia. Qed.
Lemma merge_ok root a b r :
  holds root a r \/ holds root b r -> holds root (merge a b) r.
Proof.
  destruct a as [i|i|], b as [j|j|]; simpl; try tauto; try lia.
  destruct (i =? j) eqn:E; simpl; [apply Nat.eqb_eq in E|]; lia.
Qed.

Definition exactly n := B n (Some n).
Definition hull a b := B (Nat.min (lo a) (lo b)) (lift2 Nat.max (hi a) (hi b)).
Definition curve := nat -> bounds.

(* No monotonicity assumption. For an inexact gap take the hull over
   every admissible rank, including zero. *)
Fixpoint through (f : curve) n :=
  match n with 0 => f 0 | S m => hull (through f m) (f (S m)) end.
Definition atGap g (f : curve) root :=
  match g with
  (* When d > root the call site is unreachable. In particular,
     truncated subtraction must not create a dependency on rank 0. *)
  | Exact d => if d <=? root then f (root - d) else zero
  | AtLeast d => if d <=? root then through f (root - d) else zero
  | Untracked => many
  end.
Definition branch g root z p :=
  match g with
  | Exact d => if root =? d then z else p
  | _ => hull z p
  end.
Definition elements g root :=
  match g with
  | Exact d => exactly (root - d)
  | AtLeast d => B 0 (Some (root - d))
  | Untracked => many
  end.

(* The output gap holds for every answer. The count rule takes the
   bounds assumed at recursive calls and returns bounds for this
   expression, indexed by the rank at function entry. *)
Record summary := Summary {
  descends : bool;
  output : gap;
  step : curve -> curve
}.
Definition atom g b := Summary true g (fun _ _ => b).
Definition combine a b op g :=
  Summary (descends a && descends b) g
    (fun f n => op n (step a f n) (step b f n)).
Definition alternatives g a b :=
  combine a b (branch g) (merge (output a) (output b)).
Definition chain a b := combine a b (fun _ => times) (output b).

Fixpoint analyze (ctx : list gap) (current : gap) (e : expr) : summary :=
  match e with
  | Input => atom current single
  | Var i => atom (nth i ctx Untracked) single
  | Lit _ | AddVar _ => atom Untracked single
  | Fail _ => atom Untracked zero
  | FilterNum => atom current optional
  | Inc | ConsVar _ => atom (up current) single
  | Each => Summary true Untracked (fun _ => elements current)
  | Or p q =>
      let a := analyze ctx current p in
      let b := analyze ctx current q in
      combine a b (fun _ => plus) (merge (output a) (output b))
  | Then p q =>
      let a := analyze ctx current p in
      chain a (analyze ctx (output a) q)
  | LetIn p q =>
      let a := analyze ctx current p in
      chain a (analyze (output a :: ctx) current q)
  | One p =>
      let a := analyze ctx current p in
      Summary (descends a) (output a) (fun f n => take1 (step a f n))
  | All p => Summary (descends (analyze ctx current p)) Untracked (fun _ _ => single)
  | AssertOne p =>
      let a := analyze ctx current p in
      Summary (descends a) (output a) (fun _ _ => single)
  | Cases _ z p =>
      alternatives current (analyze ctx current z) (analyze ctx (down current) p)
  | TupleCases _ z p =>
      alternatives current (analyze ctx current z)
        (analyze (Untracked :: ctx) (down current) p)
  (* The call's input must decrease. Its output can have any rank. *)
  | Self => Summary (strict current) Untracked (atGap current)
  end.

(* A call with a fixed parameter starts with no size fact about it. *)
Definition compileSizes (ctx : list shape) body :=
  analyze (repeat Untracked (length ctx)) (Exact 0) body.
Definition totalIn d q ctx body :=
  acceptsIn d q ctx body && descends (compileSizes ctx body).
Definition total d q body := totalIn d q [] body.

(* At rank r there are at most r recursive edges on a path.
   Only the recurrence is iterated. No object-language value is needed. *)
Fixpoint iterateCounts (a : summary) k : curve :=
  match k with
  | 0 => fun _ => many
  | S m => step a (iterateCounts a m)
  end.
Definition referenceCounts a : curve := fun r => iterateCounts a (S r) r.

(* The recurrence has a unique solution. A step at r cannot inspect
   the supplied curve at r or above. This property is syntactic, even
   for branches which would be unreachable on a particular input. *)
Lemma through_ext f h n :
  (forall i, i <= n -> f i = h i) -> through f n = through h n.
Proof.
  induction n; intro E; simpl; [apply E; lia|].
  rewrite IHn, E; [reflexivity|lia|intros; apply E; lia].
Qed.

Lemma step_local e : forall ctx g,
  descends (analyze ctx g e) = true ->
  forall f h r, (forall i, i < r -> f i = h i) ->
  step (analyze ctx g e) f r = step (analyze ctx g e) h r.
Proof.
  induction e; intros ctx g D f h r E; simpl in *; try reflexivity.
  all: try solve [now rewrite (IHe _ _ D f h r E)].
  all: try solve [apply andb_true_iff in D as [A B];
      now rewrite (IHe1 _ _ A f h r E), (IHe2 _ _ B f h r E)].
  destruct g as [[|d]|[|d]|]; try discriminate; unfold atGap;
    destruct (S d <=? r) eqn:L; try reflexivity; apply Nat.leb_le in L.
  - apply E. lia.
  - apply through_ext. intros i I. apply E. lia.
Qed.

Section Recurrence.
Variable ctx : list shape.
Variable body : expr.
Let a := compileSizes ctx body.
Hypothesis D : descends a = true.

Lemma reference_stable r : forall k, r < k -> iterateCounts a k r = referenceCounts a r.
Proof.
  induction r as [r IH] using lt_wf_ind. intros [|k] N; [lia|].
  unfold referenceCounts. cbn [iterateCounts]. apply step_local; [exact D|].
  intros i L. rewrite (IH i L k), (IH i L r) by lia. reflexivity.
Qed.

Theorem reference_equation r : referenceCounts a r = step a (referenceCounts a) r.
Proof.
  unfold referenceCounts at 1. cbn [iterateCounts]. apply step_local; [exact D|].
  intros i L. now apply reference_stable.
Qed.

End Recurrence.

(* Compute each preceding rank once under call-by-value evaluation.
   The table is a chain of functions. Looking up a rank can take linear
   time. The proof only relies on lookups in the filled part. *)
Fixpoint tabulate (a : summary) (n : nat) : curve :=
  match n with
  | 0 => fun _ => many
  | S m =>
      let prev := tabulate a m in
      let value := step a prev m in
      fun i => if i =? m then value else prev i
  end.
Definition indexCounts a : curve := fun r => step a (tabulate a r) r.
Definition inferCounts d q ctx body : option curve :=
  if totalIn d q ctx body then Some (indexCounts (compileSizes ctx body)) else None.

Section Table.
Variable ctx : list shape.
Variable body : expr.
Let a := compileSizes ctx body.
Hypothesis D : descends a = true.

Lemma tabulate_correct n : forall i, i < n -> tabulate a n i = referenceCounts a i.
Proof.
  induction n as [|n IH]; intros i L; [lia|].
  cbn [tabulate]. destruct (i =? n) eqn:E.
  - apply Nat.eqb_eq in E. subst. unfold a. rewrite (reference_equation ctx body D n).
    apply step_local; assumption.
  - apply Nat.eqb_neq in E. apply IH. lia.
Qed.

Theorem index_correct r : indexCounts a r = referenceCounts a r.
Proof.
  unfold indexCounts, a. rewrite (reference_equation ctx body D r).
  apply step_local; [exact D|apply tabulate_correct].
Qed.

Lemma index_stable r : forall k, r < k -> iterateCounts a k r = indexCounts a r.
Proof. rewrite index_correct. apply reference_stable. exact D. Qed.

Theorem index_equation r : indexCounts a r = step a (indexCounts a) r.
Proof.
  unfold indexCounts at 1. apply step_local; [exact D|].
  intros i L. rewrite index_correct. now apply tabulate_correct.
Qed.

Theorem index_unique (f : curve) :
  (forall r, f r = step a f r) -> forall r, indexCounts a r = f r.
Proof.
  intros E r. induction r as [r IH] using lt_wf_ind.
  rewrite index_equation, (E r). apply step_local; assumption.
Qed.
End Table.
Print Assumptions index_correct.
Print Assumptions index_unique.
