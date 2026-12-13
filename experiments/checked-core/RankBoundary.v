(* Explain the precision boundary independently of the analysis.
   Use Core.evalIn with a call policy that cuts only calls outside the
   strictly smaller numeric ranks. The original evaluator is unchanged. *)
Require Import Core Relational Batches RankedCalls.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Fixpoint opaqueTuples e :=
  match e with
  | Each | TupleCases _ _ _ => false
  | Or a b | Then a b | LetIn a b | Cases _ a b => opaqueTuples a && opaqueTuples b
  | One a | All a | AssertOne a => opaqueTuples a
  | _ => true
  end.

Fixpoint descendingRun e fuel n :=
  match fuel with
  | 0 => Cut
  | S d =>
    evalIn (fun v => match v with
      | Num k => if k <? n then descendingRun e d k else Cut
      | Tup _ => Cut
      end) [] e (Num n)
  end.

(* Keep all numbers and answer order. Erase only tuple contents.
   A Cut of this reference computation marks the precision boundary. *)
Definition tagOf v := match v with Num k => Constant k | Tup _ => PlainTuple end.
Fixpoint encode s :=
  match s with
  | Cut => Unknown
  | Done => Ended
  | Wrong => Faulted
  | Give v r => Yield (tagOf v) (encode r)
  end.

Lemma encode_append s r : encode (append s r) = choice (encode s) (encode r).
Proof. induction s; simpl; congruence. Qed.
Lemma encode_bind s k h :
  (forall v, encode (k v) = h (tagOf v)) ->
  encode (bind s k) = sequence (encode s) h.
Proof.
  intro E. induction s; simpl; auto. now rewrite encode_append, E, IHs.
Qed.
Lemma encode_collect s : encode (collect s) = gather (encode s).
Proof.
  induction s; simpl; auto. destruct v; [|reflexivity]. simpl.
  rewrite <- IHs.
  assert (C : collect s = Cut \/ collect s = Wrong \/
              exists xs, collect s = ret (Tup xs)).
  { clear. induction s; simpl; auto.
    - right. right. exists []. reflexivity.
    - destruct v; auto. destruct IHs as [E|[E|[xs E]]]; rewrite E; auto.
      right. right. exists (n::xs). reflexivity. }
  destruct C as [E|[E|[xs E]]]; now rewrite E.
Qed.

Lemma encode_eval e : opaqueTuples e = true ->
  forall f call, (forall v, encode (call v) = keyed f (tagOf v)) ->
  forall env x,
    encode (evalIn call env e x) = analyze (keyed f) e (map tagOf env) (tagOf x).
Proof.
  induction e; cbn [opaqueTuples]; intros H f call C env x; try discriminate;
    try apply andb_true_iff in H as [A B]; cbn [evalIn analyze]; try reflexivity.
  - destruct v; reflexivity.
  - destruct x; reflexivity.
  - destruct x; reflexivity.
  - rewrite encode_append. now rewrite (IHe1 A f call C), (IHe2 B f call C).
  - rewrite <- (IHe1 A f call C). apply encode_bind. intro v. now apply IHe2.
  - rewrite <- (IHe H f call C). destruct (evalIn call env e x); reflexivity.
  - rewrite encode_collect. now rewrite (IHe H f call C).
  - rewrite <- (IHe H f call C). destruct (evalIn call env e x) as [| | |v []]; reflexivity.
  - destruct x as [[|n]|]; [now apply IHe1|now apply IHe2|reflexivity].
  - apply C.
  - unfold lookup. rewrite nth_error_map. destruct (nth_error env index); reflexivity.
  - unfold addLocal. rewrite nth_error_map. destruct x,(nth_error env index) as [[]|]; reflexivity.
  - rewrite <- (IHe1 A f call C). apply encode_bind. intro v. apply (IHe2 B f call C (v::env)).
  - unfold consLocal. rewrite nth_error_map. destruct x,(nth_error env index) as [[]|]; reflexivity.
Qed.

Theorem ranked_exact e : opaqueTuples e = true ->
  forall n depth, n < depth -> ranked e n = encode (descendingRun e depth n).
Proof.
  intros H n. induction n using lt_wf_ind. intros [|d] D; [lia|].
  rewrite ranked_equation. symmetry. cbn [descendingRun]. apply encode_eval; [exact H|].
  intros [k|xs]; [|reflexivity]. cbn [keyed tagOf]. unfold below.
  destruct (Nat.ltb_spec k n); [symmetry; apply H0; lia|reflexivity].
Qed.

Fixpoint classify s :=
  match s with
  | Done => Batch 0
  | Cut => Undetermined
  | Wrong => NoBatch
  | Give _ r => bump (classify r)
  end.
Lemma measure_encode s : measure Any (encode s) = classify s.
Proof. induction s; simpl; auto. destruct v; simpl; now rewrite IHs. Qed.

(* At shape Any only a fault can cause NoBatch. At a narrower shape
   a mismatched answer could also settle the question immediately. *)
Theorem countRow_exact e n : opaqueTuples e = true ->
  countRow Any e n = classify (descendingRun e (S n) n).
Proof.
  intro H. unfold countRow. rewrite (ranked_exact _ H n (S n)) by lia. apply measure_encode.
Qed.

Fixpoint endsCut s :=
  match s with Give _ r => endsCut r | Cut => True | _ => False end.
Theorem unknown_iff_cut e n : opaqueTuples e = true ->
  (countRow Any e n = Undetermined <-> endsCut (descendingRun e (S n) n)).
Proof.
  intro H. rewrite countRow_exact by exact H.
  induction (descendingRun e (S n) n); simpl; try (intuition discriminate).
  destruct (classify t); simpl in *; intuition discriminate.
Qed.

Print Assumptions ranked_exact.
Print Assumptions countRow_exact.
Print Assumptions unknown_iff_cut.
