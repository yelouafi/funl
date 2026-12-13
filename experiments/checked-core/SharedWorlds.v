(* Enumerate the questions actually asked on a path. Reading the same
   question twice always returns the same answer, even across Or. *)
Require Import Core Relational CallPaths.
Require Export LinearKeys.
From Coq Require Import List Arith Bool.
Import ListNotations.

Definition key_dec (x y : key) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.
Definition question_dec (x y : question) : {x = y} + {x <> y}.
Proof. decide equality; [apply key_dec|decide equality; apply Nat.eq_dec]. Defined.

Definition memory := question -> option bool.
Definition blank : memory := fun _ => None.
Definition remember (m : memory) q b : memory :=
  fun j => if question_dec j q then Some b else m j.
Definition agrees (m : memory) (w : world) :=
  forall q b, m q = Some b -> w q = b.

Lemma remember_spec m w q b : m q = None ->
  (agrees (remember m q b) w <-> agrees m w /\ w q = b).
Proof.
  intro E. unfold agrees, remember. split.
  - intro H. split.
    + intros j a J. apply H. destruct (question_dec j q); congruence.
    + apply H. destruct (question_dec q q); congruence.
  - intros [H W] j a J. destruct (question_dec j q); [congruence|auto].
Qed.

(* One traversal, used both for proof search and for counting the
   leaves of a full exploration before boolean short circuiting. *)
Fixpoint explore {A : Type} (test : path -> A) (both : A -> A -> A) (m : memory) a :=
  match a with
  | Leaf p => test p
  | Ask q child =>
      match m q with
      | Some b => explore test both m (child b)
      | None => both (explore test both (remember m q true) (child true))
                     (explore test both (remember m q false) (child false))
      end
  end.
Definition allPaths test := explore test andb.
Definition leaves := explore (fun _ => 1) Nat.add blank.

Theorem allPaths_spec test a : forall m,
  allPaths test m a = true <->
  forall w, agrees m w -> test (view w a) = true.
Proof.
  unfold allPaths. induction a as [p|q f IH]; intros m; cbn [explore view].
  - split; auto. intro H. apply (H (fun j =>
      match m j with Some b => b | None => false end)).
    intros j b E. now rewrite E.
  - destruct (m q) as [b|] eqn:E.
    + rewrite IH. split; intros H w A; specialize (H w A);
        now rewrite (A q b E) in *.
    + rewrite andb_true_iff, !IH. split.
      * intros [T F] w A. destruct (w q) eqn:W.
        -- apply T. now apply remember_spec.
        -- apply F. now apply remember_spec.
      * intros H. split; intros w A; apply remember_spec in A as [A W]; auto;
          specialize (H w A); now rewrite W in H.
Qed.

Definition approved p := match observePath p with Some true => true | _ => false end.
Definition proves a := allPaths approved blank a.
Lemma proves_spec a :
  proves a = true <-> forall w, observePath (view w a) = Some true.
Proof.
  unfold proves. rewrite allPaths_spec. split.
  - intros H w. specialize (H w (fun q b E => ltac:(discriminate))).
    unfold approved in H. destruct (observePath _) as [[|]|]; congruence.
  - intros H w A. unfold approved. now rewrite H.
Qed.

(* Abstract worlds may separate two terms that coincide numerically.
   Only concrete worlds are evidence against a contract. A trial is
   independent of the syntax and may carry arbitrary numeric payloads. *)
Record trial := Trial {
  input : nat;
  implementation : value -> trace;
  conforms : legal implementation
}.
Definition fails a t :=
  match observePath (view (concrete (input t) (implementation t)) a) with
  | Some false => true
  | _ => false
  end.
Definition witness trials a := find (fails a) trials.
Definition decidePlan trials a :=
  if proves a then Some true
  else match witness trials a with Some _ => Some false | None => None end.
Definition decideWith trials e := decidePlan trials (program e).

(* A bounded family of concrete functions, constant except at one key.
   The two bounds affect only witness discovery. The input and the
   exceptional key are independent, e.g. Self can run on a predecessor. *)
Definition trialsAt n k :=
  flat_map (fun a => map (fun b =>
    Trial n (realize k a b) (realize_legal k a b)) replies) replies.
Definition trialsThrough bound :=
  let ns := seq 0 (S bound) in
  flat_map (fun n => flat_map (trialsAt n) ns) ns.
Definition defaults := trialsThrough 2.
Definition decideOpen := decideWith defaults.

Theorem decision_open trials e : decideWith trials e = Some true -> universal e.
Proof.
  unfold decideWith, decidePlan. destruct (proves _) eqn:P.
  - intros _ call L [n|xs] X; [|contradiction].
    apply proves_spec with (w:=concrete n call) in P.
    exact (proj1 (concrete_result e n call true L P) eq_refl).
  - destruct (witness _ _); discriminate.
Qed.
Theorem decision_closed trials e : decideWith trials e = Some true ->
  forall depth, legal (run depth e).
Proof.
  intros H depth. induction depth.
  - intros x X. apply cut_good.
  - exact (decision_open _ _ H _ IHdepth).
Qed.

Theorem replay trials e t : witness trials (program e) = Some t ->
  In t trials /\ legal (implementation t) /\
  ~ meets signature (evalIn (implementation t) [] e (Num (input t))).
Proof.
  intro W. apply find_some in W as [I F]. split; [exact I|].
  split; [apply conforms|]. unfold fails in F.
  destruct (observePath _) as [[|]|] eqn:E; try discriminate.
  intro M. pose proof (proj2 (concrete_result e _ _ _ (conforms t) E) M).
  discriminate.
Qed.
Theorem decision_counter trials e : decideWith trials e = Some false ->
  exists call n, legal call /\ ~ meets signature (evalIn call [] e (Num n)).
Proof.
  unfold decideWith, decidePlan. destruct (proves _); [discriminate|].
  destruct (witness _ _) as [t|] eqn:W; [|discriminate].
  intro H. exists (implementation t), (input t). exact (proj2 (replay _ _ _ W)).
Qed.
Theorem decision_exact trials e b : decideWith trials e = Some b ->
  (b = true <-> universal e).
Proof.
  destruct b.
  - intro H. split; eauto using decision_open.
  - intro H. destruct (decision_counter _ _ H) as [c [n [L F]]].
    split; [discriminate|intro U; exfalso; exact (F (U _ L (Num n) I))].
Qed.

(* Where all symbolic paths have a definite observation, the formula
   restricted to concrete worlds exactly characterizes the contract.
   This separates the encoding from the two incomplete searches above. *)
Definition resolved p := match observePath p with None => false | _ => true end.
Definition covered e := allPaths resolved blank (program e).
Lemma covered_fails e t : covered e = true ->
  (fails (program e) t = false <->
   meets signature (evalIn (implementation t) [] e (Num (input t)))).
Proof.
  intro H. pose proof (proj1 (allPaths_spec resolved (program e) blank) H
    (concrete (input t) (implementation t)) (fun q b E => ltac:(discriminate))) as C.
  unfold resolved in C. unfold fails.
  destruct (observePath _) as [b|] eqn:E; [|discriminate].
  rewrite <- (concrete_result e _ _ _ (conforms t) E). destruct b; intuition discriminate.
Qed.

Theorem encoding_exact e : covered e = true ->
  (universal e <-> forall t, fails (program e) t = false).
Proof.
  intro C. split.
  - intros U t. apply (covered_fails e t C). exact (U _ (conforms t) (Num (input t)) I).
  - intros F call L [n|xs] X; [|contradiction].
    exact (proj1 (covered_fails e (Trial n call L) C) (F _)).
Qed.

(* Verdict invariance is extensional in the ordered result under each
   world. It does not depend on the shape or order of the questions. *)
Definition samePlan a b := forall w, view w a = view w b.
Definition sameUsing read e f := forall ctx x,
  samePlan (compileWith read e ctx x) (compileWith read f ctx x).
Definition same := sameUsing lookupCall.
Lemma proves_same a b : samePlan a b -> proves a = proves b.
Proof.
  intro E. apply Bool.eq_true_iff_eq. rewrite !proves_spec.
  split; intros H w; [rewrite <- E|rewrite E]; auto.
Qed.
Lemma witness_same trials a b : samePlan a b ->
  witness trials a = witness trials b.
Proof.
  intro E. assert (F : forall t, fails a t = fails b t).
  { intro t. unfold fails. now rewrite E. }
  unfold witness. induction trials; simpl; auto. now rewrite F, IHtrials.
Qed.
Theorem decision_same trials e f : same e f -> decideWith trials e = decideWith trials f.
Proof.
  intro E. assert (P : samePlan (program e) (program f)).
  { intro w. unfold program. rewrite !view_refine. apply E. }
  unfold decideWith, decidePlan. now rewrite (proves_same _ _ P), (witness_same trials _ _ P).
Qed.

Print Assumptions allPaths_spec.
Print Assumptions decision_open.
Print Assumptions decision_closed.
Print Assumptions replay.
Print Assumptions decision_counter.
Print Assumptions decision_exact.
Print Assumptions decision_same.
Print Assumptions encoding_exact.
