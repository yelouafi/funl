(* A sweep over a finite set of programs need not sample the result
   contracts as well. Find a concrete claim accepted before a rewrite
   and rejected after it. This compares one fixed typing question
   (call contract, locals and input), without enumerating contexts. *)
Require Import Erasure StreamInclusion SetAnswers.
From Coq Require Import List Bool Arith.
Import ListNotations.

(* A stream's public shape and its two endpoints suffice. Separating
   the endpoints keeps both tests valid even for a raw interval [3,2].
   A silent search may be given any shape at count zero. *)
Definition claimBasis p : list spec :=
  match p with
  | Unproved => []
  | Silent => [(Number,zero); (Tuple,zero); (Any,zero)]
  | Stream c n => [(coarse c, B (lo n) None); (coarse c, B 0 (hi n))]
  end.
Definition lostClaim p r := find (fun t => negb (certifies r t)) (claimBasis p).

Lemma basis_valid p t :
    In t (claimBasis p) -> valid t = true /\ certifies p t = true.
Proof.
  destruct p as [| |c [l [u|]]]; cbn [claimBasis In]; try contradiction.
  { intros [<-|[<-|[<-|[]]]]; split; reflexivity. }
  all: intros [<-|[<-|[]]]; split; try reflexivity;
    cbn [certifies]; unfold fits,subcount; cbn [fst snd lo hi];
    rewrite ?Nat.leb_refl; destruct (coarse c); reflexivity.
Qed.

Lemma certify_wider p t u a b :
    certifies p (t,a) = true -> subtype t u = true -> subcount a b = true ->
    certifies p (u,b) = true.
Proof.
  destruct p; cbn [certifies]; unfold fits; cbn [fst snd]; try discriminate.
  - eauto using subcount_trans.
  - rewrite !andb_true_iff. intros [D E] F G. split.
    + exact (narrower_trans _ _ _ D F).
    + eauto using subcount_trans.
Qed.

Lemma combine_bounds n b :
    subcount n (B (lo b) None) = true ->
    subcount n (B 0 (hi b)) = true -> subcount n b = true.
Proof.
  unfold subcount. cbn [lo hi]. destruct (hi n); cbn;
    rewrite andb_true_r; intros -> ->; reflexivity.
Qed.
Lemma combine_tests p t b :
    certifies p (t, B (lo b) None) = true ->
    certifies p (t, B 0 (hi b)) = true -> certifies p (t,b) = true.
Proof.
  destruct p; cbn [certifies]; unfold fits; cbn [fst snd]; try discriminate.
  - apply combine_bounds.
  - rewrite !andb_true_iff. intros [A L] [_ U]. split; [exact A|now apply combine_bounds].
Qed.

Lemma basis_complete p r :
  (forall t, In t (claimBasis p) -> certifies r t = true) ->
  forall t, certifies p t = true -> certifies r t = true.
Proof.
  intros H [u b] T. destruct p as [| |c n]; try discriminate.
  - apply (certify_wider r u u zero b); [apply H; destruct u; cbn; auto|apply narrower_refl|exact T].
  - unfold certifies, fits in T; cbn [fst snd] in T. apply andb_true_iff in T as [D E].
    eapply certify_wider; [apply combine_tests|exact D|exact E]; apply H; cbn; auto.
Qed.

Theorem lostClaim_witness p r t : lostClaim p r = Some t ->
    valid t = true /\ certifies p t = true /\ certifies r t = false.
Proof.
  unfold lostClaim. intros F. apply find_some in F as [M R].
  destruct (basis_valid _ _ M) as [V P]. now apply negb_true_iff in R.
Qed.
Theorem lostClaim_none p r : lostClaim p r = None <->
    forall t, valid t = true -> certifies p t = true -> certifies r t = true.
Proof.
  split.
  - intro F. assert (H : forall t, In t (claimBasis p) -> certifies r t = true).
    { intros t M. unfold lostClaim in F. apply (find_none _ _ F) in M.
      now apply negb_false_iff. }
    intros t _. exact (basis_complete _ _ H t).
  - intro H. destruct (lostClaim p r) as [t|] eqn:F; auto.
    destruct (lostClaim_witness _ _ _ F) as [V [P R]].
    rewrite (H t V P) in R. discriminate.
Qed.

(* Argument order is before, after. A malformed call contract rejects
   every claim on both sides. *)
Definition lostApproval q G x a b :=
  if valid q then lostClaim (setSummary q G x a) (setSummary q G x b) else None.
Theorem lostApproval_witness q G x a b r :
    lostApproval q G x a b = Some r ->
    checkSets q G x a r = true /\ checkSets q G x b r = false.
Proof.
  unfold lostApproval, checkSets. destruct (valid q); try discriminate.
  intro F. destruct (lostClaim_witness _ _ _ F) as [V [A B]].
  now rewrite V,A,B.
Qed.
Theorem lostApproval_none q G x a b :
    lostApproval q G x a b = None <->
    forall r, checkSets q G x a r = true -> checkSets q G x b r = true.
Proof.
  unfold lostApproval, checkSets. destruct (valid q); [|cbn; intuition].
  rewrite lostClaim_none. cbn. split.
  - intros H r. destruct (valid r) eqn:V; [apply H,V|discriminate].
  - intros H r V. specialize (H r). now rewrite V in H.
Qed.
Print Assumptions lostClaim_witness.
Print Assumptions lostClaim_none.
Print Assumptions lostApproval_witness.
Print Assumptions lostApproval_none.
