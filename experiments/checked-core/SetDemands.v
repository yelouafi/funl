(* REVIEW-18 exhaustively tested the original 16^4 first demands.
   For exact sets, construct a single closed source client for any
   requested four rows. This concerns static observations of the client,
   not whether every reported alternative is dynamically possible. *)
Require Import Review18Checks SetCollectors.
From Coq Require Import List.
Import ListNotations.

Definition exampleValue x :=
  match x with Zero => Num 0 | Pos => Num 1 | Empty => Tup [] | Cons => Tup [0] end.
Definition realize h :=
  match h with
  | Risk => Repros.bad
  | Absent => Fail Number
  | Found s b =>
      let e := pickSet Repros.choose s (fun x => Lit (exampleValue x)) in
      if b then e else Repros.maybe e
  end.
Definition clientFor (h : atom -> firstView) :=
  Repros.select4 (realize (h Zero)) (realize (h Pos))
    (realize (h Empty)) (realize (h Cons)).

Lemma client_closed h : width (clientFor h) = 0.
Proof.
  assert (W : forall a, width (realize a) = 0).
  { intros [| |s []]; try reflexivity; parts s; reflexivity. }
  unfold clientFor,Repros.select4. cbn [width]. rewrite !W. reflexivity.
Qed.
Theorem realizes_demands h q G x : headView (setCircuit q (clientFor h) G x) = h x.
Proof.
  unfold clientFor. destruct x.
  - destruct (h Zero) as [| |s []]; try reflexivity; parts s; reflexivity.
  - destruct (h Pos) as [| |s []]; try reflexivity; parts s; reflexivity.
  - destruct (h Empty) as [| |s []]; try reflexivity; parts s; reflexivity.
  - destruct (h Cons) as [| |s []]; try reflexivity; parts s; reflexivity.
Qed.
Print Assumptions client_closed.
Print Assumptions realizes_demands.

(* Realize a demand after any producer, including one with locals. *)
Definition observeWith (k : atom -> views) e :=
  One (Then e (clientFor (fun x => snd (k x)))).
Theorem source_demand k q G x e :
  headView (setCircuit q (observeWith k e) G x) = snd (see (setCircuit q e G x) k).
Proof.
  unfold observeWith. cbn [setCircuit]. rewrite take_again. apply first_ext. intro g.
  unfold seqRows. rewrite head_as,scan_wire,see_first. apply scan_ext. intro y.
  rewrite <- head_as,realizes_demands. reflexivity.
Qed.
Print Assumptions source_demand.
