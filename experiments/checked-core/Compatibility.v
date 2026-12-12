(* REVIEW-4. Compare the structural check introduced in 185773f with
   its predecessor at fb82d20, holding the shared shape rules fixed. *)
Require Import Core Termination Productivity.
From Coq Require Import List Bool.
Import ListNotations.

Module Old.
Inductive origin := Smaller | NoLarger | Unknown.
Definition predecessor o :=
  match o with Unknown => Unknown | _ => Smaller end.
Definition source (ctx : list origin) current e :=
  match e with
  | Input => current
  | Var i => nth i ctx Unknown
  | _ => Unknown
  end.

Fixpoint decreasing ctx current e :=
  match e with
  | Self => match current with Smaller => true | _ => false end
  | Cases _ z p =>
      decreasing ctx current z && decreasing ctx (predecessor current) p
  | TupleCases _ z p =>
      (* Only the tail is smaller. A head can be any natural number. *)
      decreasing ctx current z && decreasing (Unknown :: ctx) (predecessor current) p
  | Or a b => decreasing ctx current a && decreasing ctx current b
  | Then a b => decreasing ctx current a && decreasing ctx (source ctx current a) b
  | LetIn a b =>
      decreasing ctx current a && decreasing (source ctx current a :: ctx) current b
  | One a | All a | AssertOne a => decreasing ctx current a
  | _ => true
  end.

Definition initial (ctx : list shape) := repeat Unknown (length ctx).
Definition totalIn d q ctx body :=
  acceptsIn d q ctx body && decreasing (initial ctx) NoLarger body.
Definition productiveIn d q ctx body :=
  acceptsIn d q ctx body && (decreasing (initial ctx) NoLarger body || guarded Before body).
End Old.

Definition refines o g :=
  match o with
  | Old.Unknown => True
  | Old.NoLarger => g <> Untracked
  | Old.Smaller => strict g = true
  end.
Definition refinesCtx c d :=
  forall i, refines (nth i c Old.Unknown) (nth i d Untracked).
Lemma down_refines o g : refines o g -> refines (Old.predecessor o) (down g).
Proof. destruct o, g; simpl; intuition congruence. Qed.
Lemma output_refines c d o g e : refinesCtx c d -> refines o g ->
  refines (Old.source c o e) (output (analyze d g e)).
Proof. intros C R. destruct e; simpl; auto. Qed.

Theorem descent_preserved e : forall c d o g, refinesCtx c d -> refines o g ->
  Old.decreasing c o e = true -> descends (analyze d g e) = true.
Proof.
  induction e; intros c d o g V R T; simpl in *; try reflexivity;
    try apply andb_true_iff in T as [A B]; try apply andb_true_iff;
    try solve [eauto using down_refines, output_refines].
  - destruct o; try discriminate. exact R.
  - split; [eauto|]. eapply IHe2; [|exact R|exact B].
    intros [|i]; simpl; auto using output_refines.
  - split; [eauto|]. eapply IHe2; [|exact (down_refines o g R)|exact B].
    intros [|i]; simpl; auto.
Qed.

Theorem root_preserved ctx body :
  Old.decreasing (Old.initial ctx) Old.NoLarger body = true ->
  descends (compileSizes ctx body) = true.
Proof.
  unfold compileSizes, Old.initial. apply descent_preserved.
  - unfold refinesCtx. generalize (length ctx). induction n; intros [|i]; simpl; auto.
  - simpl. discriminate.
Qed.
Corollary total_preserved d q ctx body :
  Old.totalIn d q ctx body = true -> totalIn d q ctx body = true.
Proof.
  unfold Old.totalIn, totalIn. rewrite !andb_true_iff.
  intros [A T]. split; auto using root_preserved.
Qed.
Corollary productive_preserved d q ctx body :
  Old.productiveIn d q ctx body = true -> productiveIn d q ctx body = true.
Proof.
  unfold Old.productiveIn, productiveIn. rewrite !andb_true_iff, !orb_true_iff.
  intros [A [D|G]]; split; auto using root_preserved.
Qed.
Print Assumptions total_preserved.
Print Assumptions productive_preserved.
