(* A progress question about the same effects. How many answers does
   g finish producing without unfolding any recursive call? *)
Require Import Core Erasure Relational.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Inductive tally := Batch (count : nat) | NoBatch | Undetermined.
Definition bump r :=
  match r with Batch k => Batch (S k) | _ => r end.
Fixpoint measure (u : shape) a :=
  match a with
  | Ended => Batch 0
  | Unknown => Undetermined
  | Yield t r =>
      if subtype (if numeric t then Number else Tuple) u
      then bump (measure u r) else NoBatch
  | _ => NoBatch
  end.

Definition tallySpec u s r :=
  match r with
  | Batch k => complete s /\ safe u s /\ size s = k
  | NoBatch => ~ (complete s /\ safe u s)
  | Undetermined => True
  end.

Lemma measure_sound n a s u : models n a s -> tallySpec u s (measure u a).
Proof.
  intro M. induction M; simpl; try tauto.
  assert (T : subtype (if numeric t then Number else Tuple) u = true <-> has u v).
  { destruct t,u,v; simpl in *; intuition discriminate. }
  destruct (subtype _ u) eqn:E.
  - destruct (measure u r); simpl in *; intuition congruence.
  - simpl. intuition discriminate.
Qed.

Definition batchSize u g := measure u (analyze (fun _ => Paused) g [] Entry).
Theorem batch_spec u g n : tallySpec u (run 1 g (Num n)) (batchSize u g).
Proof.
  unfold batchSize. apply (measure_sound n). apply analyze_sound.
  - intros t v H. constructor.
  - constructor.
  - reflexivity.
Qed.

Theorem batch_congruent u g h : equivalent g h -> batchSize u g = batchSize u h.
Proof. intro E. unfold batchSize. now rewrite E. Qed.

(* A completed batch is invariant under EVERY interpretation of Self. *)
Lemma batch_fixed u g n m : batchSize u g = Batch m ->
  forall call, evalIn call [] g (Num n) = run 1 g (Num n).
Proof.
  intros E call. pose proof (batch_spec u g n) as H. rewrite E in H.
  symmetry. apply complete_final; [exact (proj1 H)|].
  apply eval_mono. intro x. constructor.
Qed.

(* A count of zero still yields the exact size formula, but makes no
   progress. For m > 0 the formula gives a depth for any demand. *)
Theorem repeated_size u g m : batchSize u g = Batch m ->
  forall n k, safe u (run k (Or g Self) (Num n)) /\
              size (run k (Or g Self) (Num n)) = k * m.
Proof.
  intros E n k. pose proof (batch_spec u g n) as H. rewrite E in H.
  destruct H as [C [S0 L]].
  induction k as [|k [A B]]; [simpl; auto|].
  change (safe u (append (evalIn (run k (Or g Self)) [] g (Num n))
                          (run k (Or g Self) (Num n))) /\
          size (append (evalIn (run k (Or g Self)) [] g (Num n))
                       (run k (Or g Self) (Num n))) = S k * m).
  rewrite (batch_fixed _ _ n _ E). split; [now apply append_safe|].
  assert (P : forall s t, complete s -> size (append s t) = size s + size t).
  { clear. intros s t. induction s; simpl; intuition. }
  rewrite P, L, B; auto.
Qed.

Corollary repeated_progress u g m : batchSize u g = Batch (S m) ->
  forall n k, safe u (run k (Or g Self) (Num n)) /\
              k <= size (run k (Or g Self) (Num n)).
Proof.
  intros E n k. destruct (repeated_size _ _ _ E n k) as [A B].
  split; [exact A|nia].
Qed.

Print Assumptions batch_spec.
Print Assumptions batch_congruent.
Print Assumptions repeated_size.
Print Assumptions repeated_progress.
