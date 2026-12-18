(* Enumerate all observable prefixes. At depth zero only the distinction
   between an empty and a nonempty suffix remains. Its contents are never
   inspected, so a single zero is a witness for the latter case. *)
Require Export ModeEvidence.
Import ListNotations.

Definition sample := (support * list nat)%type.
Fixpoint samples k (n:support) : list sample :=
  (n,[]) :: match k with
  | 0 => [(n,[0])]
  | S j => flat_map (fun a =>
      map (fun r => (fst r, a::snd r)) (samples j (a::n))) (choices n)
  end.

Definition represents k f (xs ys:list nat) :=
  Nat.min (S k) (length xs) = Nat.min (S k) (length ys) /\
  firstn k ys = map f (firstn k xs).

Theorem samples_cover k L n f xs : incl L n -> injection L f ->
  exists m g ys, In (m,ys) (samples k n) /\ later L n f m g /\ represents k g xs ys.
Proof.
  revert n f xs. induction k as [|k IH]; intros n f [|a xs] N F.
  - exists n,f,[]. split; [now left|]. split; [apply this_world,F|]. split; auto.
  - exists n,f,[0]. split; [right;now left|]. split; [apply this_world,F|]. split; auto.
  - exists n,f,[]. split; [now left|]. split; [apply this_world,F|]. split; auto.
  - destruct (allocate L n f a N F) as [g [A B]].
    destruct (IH (g a::n) g xs ltac:(apply incl_tl,N) (proj1 (proj2 A)))
      as [m [h [ys [I [D [Len V]]]]]].
    exists m,h,(g a::ys). split.
    + right. apply in_flat_map. exists (g a). split; auto.
      apply in_map_iff. exists (m,ys). auto.
    + split; [eapply later_trans;eauto|]. split.
      * change (S (Nat.min (S k) (length xs)) = S (Nat.min (S k) (length ys))). congruence.
      * simpl. rewrite V, (proj2 (proj2 D) a) by (left; auto). reflexivity.
Qed.

Lemma sample_bound k n m ys :
  In (m,ys) (samples k n) -> incl n m /\ length ys <= S k.
Proof.
  revert n ys. induction k as [|k IH]; intros n ys H.
  - destruct H as [E|[E|[]]]; inversion E; subst; split; auto using incl_refl.
  - destruct H as [E|H].
    + inversion E; subst. split; auto using incl_refl. simpl; lia.
    + apply in_flat_map in H as [a [_ H]]. apply in_map_iff in H as [[p xs] [E I]].
      simpl in E. inversion E; subst. destruct (IH _ _ I) as [N B].
      split; [intros x X; apply N; now right|simpl; lia].
Qed.

Lemma prefix_rep k f xs ys j : represents k f xs ys -> j <= k ->
  firstn j ys = map f (firstn j xs).
Proof.
  intros [_ R] J. apply (f_equal (firstn j)) in R.
  now rewrite firstn_map,!firstn_firstn,Nat.min_l in R by lia.
Qed.
Print Assumptions samples_cover.
