(* A certified declaration gives exactly this lookup. Move certification
   outside the request loop, leaving the review's theorem unchanged. *)
Definition cached d q :=
  match claimFor d (wayOf q) with
  | None => true
  | Some r => let n := sizeOfCall q in
      let t := runRecursive library d q in
      forallb (bound (wayOf q)) t &&
      inRange (atSize (minimum r) n) (upperAt r n) (length t)
  end.
Lemma keeps_eq d l u hint :
  diagnoseRecursive library d = (Bounds l u,hint) ->
  forall q, keeps d q = cached d q.
Proof.
  intros E q. pose proof (diagnostic_acceptance defaultRequests noHints library d) as A.
  change (ok (fst (diagnoseRecursive library d)) = ok (certifyWith noHints library d)) in A.
  rewrite E in A. unfold keeps,inferRecursive,inferWith,boundsWith,cached.
  destruct (certifyWith noHints library d); [|discriminate]. destruct (claimFor d (wayOf q)); reflexivity.
Qed.

Definition fastOutcome (c:recursive * way) : nat :=
  let '(d,w) := c in
  match diagnoseRecursive library d with
  | (Bounds _ _, _) => if forallb (cached d) (requests w) then 0 else 1
  | (Problem CountViolation, Some q) =>
      match claimFor d (wayOf q) with
      | None => 3
      | Some r => let t := runRecursive library d q in
          if forallb (bound (wayOf q)) t &&
             negb (inRange (atSize (minimum r) (sizeOfCall q)) (upperAt r (sizeOfCall q)) (length t))
          then 2 else 3
      end
  | (Problem Inconclusive, None) => 4
  | _ => 5
  end.
Definition fastTally :=
  let outcomes := map fastOutcome declarations in
  map (fun k => N.of_nat (length (filter (Nat.eqb k) outcomes))) [0;1;2;3;4;5].

Lemma cached_outcome c : outcome c = fastOutcome c.
Proof.
  destruct c as [d w]. unfold outcome,fastOutcome.
  destruct (diagnoseRecursive library d) as [[l u|e] hint] eqn:E; [|reflexivity].
  assert (A:forall xs, forallb (keeps d) xs = forallb (cached d) xs).
  { induction xs as [|q qs IH]; [reflexivity|].
    cbn [forallb]. now rewrite IH,(keeps_eq _ _ _ _ E q). }
  rewrite A. reflexivity.
Qed.
Lemma cached_tally : tally = fastTally.
Proof.
  assert (E: map outcome declarations = map fastOutcome declarations).
  { apply map_ext. exact cached_outcome. }
  unfold tally, fastTally. now rewrite E.
Qed.
Example no_accepted_promise_is_broken_and_every_witness_is_real :
  (N.of_nat (length (certified baseClauses)), N.of_nat (length (certified stepClauses)),
   N.of_nat (length declarations), tally)
  = (33, 28, 72072, [10993; 0; 57887; 0; 3192; 0])%N.
Proof. rewrite cached_tally. vm_compute. reflexivity. Qed.
Print Assumptions no_accepted_promise_is_broken_and_every_witness_is_real.
