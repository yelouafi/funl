(* A count claim is an induction invariant. For a single representative
   length compare the values there. For the last class (all remaining
   lengths) compare the slopes as well. *)
Require Export TupleTraversal.
Import ListNotations.

Definition fromHere ray n m := m = n \/ (ray = true /\ n <= m).
Definition lineCheck ray n x y :=
  (atSize x n <=? atSize y n) && (negb ray || (slope x <=? slope y)).
Lemma line_spec ray n x y :
  lineCheck ray n x y = true <->
  forall m, fromHere ray n m -> atSize x m <= atSize y m.
Proof.
  unfold lineCheck,fromHere,atSize. rewrite andb_true_iff, orb_true_iff,!Nat.leb_le.
  split.
  - intros [L U] m [->|[-> H]]; [exact L|]. simpl in U. destruct U; [discriminate|nia].
  - intro H. split; [apply H; auto|]. destruct ray; [right|now left].
    specialize (H (n + intercept y + 1) ltac:(right;split;[auto|lia])).
    destruct (le_dec (slope x) (slope y)); [auto|nia].
Qed.

(* An absent component bound and a failed check are distinct. *)
Definition describes b k :=
  match b with Bounds l u => l <= k /\ within u k | Problem _ => True end.
Definition inside r n k := describes (boundsFor r n) k.

(* The private invariant is checked by the existing verifier. Only allow
   widening it in a published mode, at every natural input size. *)
Definition refines inner outer :=
  lineCheck true 0 (minimum outer) (minimum inner) &&
  match maximum outer, maximum inner with
  | None, _ => true
  | Some s, Some t => lineCheck true 0 t s
  | Some _, None => false
  end.
Lemma inclusion inner outer n k :
  refines inner outer = true -> inside inner n k -> inside outer n k.
Proof.
  unfold refines. rewrite andb_true_iff. intros [L U] [B C].
  assert (M : fromHere true 0 n) by (right;split;auto;lia).
  split.
  - eapply Nat.le_trans; [apply (proj1 (line_spec _ _ _ _) L); exact M|exact B].
  - unfold upperAt in *. destruct (maximum outer), (maximum inner);
      cbn [within option_map] in *; try discriminate; auto.
    eapply Nat.le_trans; [exact C|apply (proj1 (line_spec _ _ _ _) U); exact M].
Qed.
Print Assumptions inclusion.

(* For an inhabited private interval, the endpoint test is also necessary.
   A proved invariant has such an inhabitant at every size, namely a run's
   actual count. This qualification excludes vacuous empty intervals. *)
Definition contained inner outer :=
  forall n k, inside inner n k -> inside outer n k.
Theorem refines_spec inner outer :
  (forall n, exists k, inside inner n k) ->
  (refines inner outer = true <-> contained inner outer).
Proof.
  intro inhabited. split; [intros R n k; apply inclusion,R|].
  intro H. unfold refines. apply andb_true_iff. split.
  - apply line_spec. intros n _. destruct (inhabited n) as [k [B C]].
    assert (K:inside inner n (atSize (minimum inner) n)).
    { split; [auto|]. destruct (upperAt inner n); cbn [within] in *; auto;lia. }
    exact (proj1 (H _ _ K)).
  - destruct (maximum outer) as [u|] eqn:U; [|reflexivity].
    assert (A:forall n k, inside inner n k -> k <= atSize u n).
    { intros n k K. pose proof (proj2 (H n k K)) as E.
      unfold upperAt in E. now rewrite U in E. }
    destruct (maximum inner) as [v|] eqn:V.
    + apply line_spec. intros n _. apply A. destruct (inhabited n) as [k [B C]].
      unfold upperAt in C. rewrite V in C. split.
      * exact (Nat.le_trans _ _ _ B C).
      * unfold upperAt. rewrite V. exact (le_n _).
    + exfalso. specialize (A 0 (atSize (minimum inner) 0 + S (atSize u 0))).
      assert (K:inside inner 0 (atSize (minimum inner) 0 + S (atSize u 0))).
      { split; [lia|]. unfold upperAt. rewrite V. exact I. }
      specialize (A K). lia.
Qed.
Print Assumptions refines_spec.

Definition zeroCheck r b :=
  match b with
  | Bounds l u => (atSize (minimum r) 0 <=? l) && upto u (upperAt r 0)
  | Problem _ => false
  end.
Lemma zero_sound r b k : zeroCheck r b = true -> describes b k -> inside r 0 k.
Proof.
  destruct b as [l u|]; [|discriminate]. unfold zeroCheck,inside,boundsFor.
  rewrite andb_true_iff,Nat.leb_le. intros [A B] [L U]. split; [lia|].
  destruct u,(upperAt r 0); simpl in *; try discriminate; auto.
  apply Nat.leb_le in B. lia.
Qed.
Lemma zero_exact r k : inside r 0 k -> zeroCheck r (exact k) = true.
Proof.
  unfold inside,boundsFor,zeroCheck,exact. intros [A B].
  rewrite andb_true_iff,Nat.leb_le. split; auto.
  destruct (upperAt r 0); simpl; auto. apply Nat.leb_le,B.
Qed.

Definition nextLine l := Line (intercept l + slope l) (slope l).
Definition stepLine b h l := Line (b + h * intercept l) (h * slope l).
Lemma at_step b h l n : atSize (stepLine b h l) n = b + h * atSize l n.
Proof. unfold atSize,stepLine; simpl. nia. Qed.
Lemma at_next l n : atSize (nextLine l) n = atSize l (S n).
Proof. unfold atSize,nextLine; simpl. nia. Qed.

(* No upper bound means no upper obligation. Even an unknown factor
   contributes zero when the recursive tail has upper bound zero. *)
Definition upperStep ray n (b h:option nat) (u:option line) :=
  match u,b,h with
  | None,_,_ => true
  | Some t,Some i,Some j => lineCheck ray n (stepLine i j t) (nextLine t)
  | Some t,Some i,None => (i =? 0) && (intercept t =? 0) && (slope t =? 0)
  | _,_,_ => false
  end.
Definition stepCheck ray n r b h :=
  match b,h with
  | Bounds bl bu,Bounds hl hu =>
      lineCheck ray n (nextLine (minimum r)) (stepLine bl hl (minimum r)) &&
      upperStep ray n bu hu (maximum r)
  | _,_ => false
  end.
Definition stepHolds r n b h :=
  atSize (minimum r) (S n) <= b + h * atSize (minimum r) n /\
  forall u, maximum r = Some u -> b + h * atSize u n <= atSize u (S n).

Lemma upper_sound ray n bu hu u b h m :
  upperStep ray n bu hu (Some u) = true ->
  within bu b -> within hu h -> fromHere ray n m ->
  b + h * atSize u m <= atSize u (S m).
Proof.
  destruct bu as [i|],hu as [j|]; try discriminate.
  - intros E B H M. apply (proj1 (line_spec _ _ _ _) E) in M.
    rewrite at_step,at_next in M. cbn [within] in *. nia.
  - cbn [upperStep within]. rewrite !andb_true_iff,!Nat.eqb_eq.
    intros [[-> A] B] L _ _. unfold atSize. rewrite A,B. nia.
Qed.
Lemma step_check_sound ray n r bs hs b h m :
  stepCheck ray n r bs hs = true ->
  describes bs b -> describes hs h -> fromHere ray n m -> stepHolds r m b h.
Proof.
  destruct bs as [bl bu|],hs as [hl hu|]; try discriminate.
  cbn [stepCheck]. rewrite andb_true_iff. intros [L U] [A B] [C D] M. split.
  - apply (proj1 (line_spec _ _ _ _) L) in M.
    rewrite at_step,at_next in M. nia.
  - intros u E. rewrite E in U. eapply upper_sound; eauto.
Qed.
Lemma step_check_exact ray n r b h :
  (forall m, fromHere ray n m -> stepHolds r m b h) ->
  stepCheck ray n r (exact b) (exact h) = true.
Proof.
  intro H. cbn [stepCheck exact]. apply andb_true_iff. split.
  - apply line_spec. intros m E. rewrite at_step,at_next. apply (H m E).
  - destruct (maximum r) as [u|] eqn:U; [|reflexivity].
    apply line_spec. intros m E. rewrite at_step,at_next. apply (proj2 (H m E)), U.
Qed.
Lemma step_consequence r n b h k :
  stepHolds r n b h -> inside r n k -> inside r (S n) (b + h * k).
Proof.
  intros [L U] [A B]. split; [nia|]. unfold upperAt in *.
  destruct (maximum r) as [u|] eqn:E; [|exact I].
  specialize (U _ eq_refl). cbn [option_map within] in *. nia.
Qed.
Print Assumptions line_spec.
Print Assumptions step_check_sound.
Print Assumptions step_check_exact.
