(* Compute a count directly when an operator can consume counts alone.
   Option here is an internal optimization flag, never a verdict. *)
Require Import Core Erasure Sizes Termination Refinement Relational Batches RankedCalls RankBoundary Symbolic.
From Coq Require Import List Bool Arith Lia NArith.
Import ListNotations.

Definition addBinary (a b : option N) :=
  match a,b with Some i,Some j => Some (i+j)%N | _,_ => None end.
Definition headBinary (a : option N) :=
  match a with Some N0 => Some 0%N | Some _ => Some 1%N | None => None end.
Definition singleBinary (a : option N) :=
  match a with Some i => if N.eqb i 1 then Some i else None | _ => None end.
Definition atom u t := if subtype t u then Some 1%N else None.

(* The input of each row is numeric. A general continuation may need
   values and order, which this projection deliberately omits. *)
Fixpoint project u e n (f : nat -> option N) : option N :=
  match e with
  | Input | Inc | FilterNum | Lit (Num _) => atom u Number
  | Lit (Tup _) => atom u Tuple
  | Fail _ => Some 0%N
  | Or a b => addBinary (project u a n f) (project u b n f)
  | One a => headBinary (project u a n f)
  | AssertOne a => singleBinary (project u a n f)
  | Cases _ z p =>
      match n with 0 => project u z 0 f | S k => project u p k f end
  | Self => f n
  | _ => None
  end.
Fixpoint binaryHistory u e n : nat -> option N :=
  match n with
  | 0 => fun _ => None
  | S k => let prev := binaryHistory u e k in
           let next := project u e k prev in
           fun j => if j =? k then next else prev j
  end.
Definition compact u e n := project u e n (binaryHistory u e n).

Definition projects u a (v : option N) :=
  match v with Some i => measure u a = Batch (N.to_nat i) | None => True end.

Lemma measure_choice u a b i j :
  measure u a = Batch i -> measure u b = Batch j ->
  measure u (choice a b) = Batch (i+j).
Proof.
  revert i. induction a; simpl; intros i A B; try discriminate.
  - now inversion A.
  - destruct (subtype _ _) eqn:E; try discriminate.
    destruct (measure u a) eqn:M; try discriminate. inversion A; subst.
    rewrite (IHa _ eq_refl B). reflexivity.
Qed.
Lemma project_choice u a b x y :
  projects u a x -> projects u b y -> projects u (choice a b) (addBinary x y).
Proof.
  destruct x,y; simpl; auto. rewrite N2Nat.inj_add. apply measure_choice.
Qed.
Lemma project_head u a x : projects u a x -> projects u (takeFirst a) (headBinary x).
Proof.
  destruct x as [i|]; [|exact (fun _ => I)].
  destruct a; cbn [projects measure takeFirst]; intro M; try discriminate.
  - assert (i = 0%N) by (apply N2Nat.inj; now inversion M). now subst.
  - destruct (subtype _ _) eqn:T; try discriminate.
    destruct (measure u a); try discriminate. destruct i; [discriminate|].
    unfold projects. simpl. rewrite T. reflexivity.
Qed.
Lemma project_check u a x : projects u a x -> projects u (exactlyOne a) (singleBinary x).
Proof.
  destruct x as [i|]; [|exact (fun _ => I)].
  unfold singleBinary. destruct (N.eqb i 1) eqn:E; [|exact (fun _ => I)].
  apply N.eqb_eq in E. subst. unfold projects.
  destruct a as [| | | |t r]; simpl; intro M; try discriminate.
  destruct (subtype _ _) eqn:T; try discriminate.
  destruct r; simpl in M; try discriminate; [now simpl; rewrite T|].
  destruct (subtype (if numeric t0 then Number else Tuple) u), (measure u r); discriminate.
Qed.

Lemma project_row u e n f g :
  (forall k, projects u (g k) (f k)) ->
  projects u (row e n g) (project u e n f).
Proof.
  intros H. unfold row. revert n. induction e; intro n; cbn [analyze project];
    try exact I; try solve [destruct u; reflexivity | destruct u,v; reflexivity].
  - apply project_choice; auto.
  - apply project_head. auto.
  - apply project_check. auto.
  - destruct n; auto.
  - apply H.
Qed.
Lemma project_history u e n k :
  projects u (history e n k) (binaryHistory u e n k).
Proof.
  revert k. induction n; intro j; [exact I|].
  cbn [history binaryHistory]. destruct (j =? n); auto.
  now apply project_row.
Qed.
Theorem compact_projection u e n i : compact u e n = Some i ->
  countRow u e n = Batch (N.to_nat i).
Proof.
  intro E. pose proof (project_row u e n _ _ (project_history u e n)) as H.
  unfold compact in E. rewrite E in H. exact H.
Qed.

(* Keep binary numbers at the interface. Conversion to unary appears
   only in the specification. *)
Inductive report := Count (i : N) | NotBatch | Inconclusive.
Definition pack r :=
  match r with
  | Batch m => Count (N.of_nat m)
  | NoBatch => NotBatch
  | Undetermined => Inconclusive
  end.
Definition unpack r :=
  match r with
  | Count i => Batch (N.to_nat i)
  | NotBatch => NoBatch
  | Inconclusive => Undetermined
  end.
Lemma round_trip r : unpack (pack r) = r.
Proof. destruct r; simpl; auto. now rewrite Nat2N.id. Qed.

(* The ordered projection remains available where values matter.
   If tuple contents were lost, the first-call prefix may still decide. *)
Definition count u e n :=
  match compact u e n with
  | Some i => Count i
  | None =>
      match countRow u e n with
      | Undetermined => pack (measure u (encode (prefix e n)))
      | r => pack r
      end
  end.

Theorem count_preserves u e n : countRow u e n <> Undetermined ->
  unpack (count u e n) = countRow u e n.
Proof.
  intro H. unfold count. destruct (compact u e n) eqn:E.
  - symmetry. exact (compact_projection _ _ _ _ E).
  - destruct (countRow u e n); try contradiction; apply round_trip.
Qed.
Lemma encoded_prefix s t : extendsTrace s t -> models 0 (encode s) t.
Proof.
  intro H. induction H; simpl; try constructor; auto.
  destruct v; constructor.
Qed.
Theorem count_sound u e n d : n < d ->
  tallySpec u (run d e (Num n)) (unpack (count u e n)).
Proof.
  intro D. destruct (countRow u e n) eqn:E;
    try solve [rewrite count_preserves; [now apply countRow_spec|congruence]].
  unfold count. destruct (compact u e n) eqn:C.
  - pose proof (compact_projection _ _ _ _ C). congruence.
  - rewrite E, round_trip. apply (measure_sound 0). apply encoded_prefix.
    apply (more_fuel_le e 1 d). lia.
Qed.

Theorem count_total u e n i : count u e n = Count i ->
  forall d, good u (exactly (N.to_nat i)) (run d e (Num n)) /\
            (n < d -> complete (run d e (Num n))).
Proof.
  intros H d.
  assert (G : forall k, n < k -> good u (exactly (N.to_nat i)) (run k e (Num n)) /\
                                complete (run k e (Num n))).
  { intros k K. pose proof (count_sound u e n k K) as T. rewrite H in T.
    destruct T as [C [S0 M]]. split; [split; [exact S0|unfold counted, exactly; simpl; lia]|exact C]. }
  split.
  - eapply good_prefix; [apply more_fuel_le with (m := S (n+d)); lia|]. apply G. lia.
  - intro D. apply G. exact D.
Qed.

Print Assumptions compact_projection.
Print Assumptions count_preserves.
Print Assumptions count_sound.
Print Assumptions count_total.

(* Unknown counts also require a demanded call. The more precise
   ranked cut characterization still applies within opaqueTuples. *)
Lemma finished_measure u s : finished s -> measure u (encode s) <> Undetermined.
Proof.
  induction s; simpl; try contradiction; try discriminate.
  intro H. specialize (IHs H).
  destruct (subtype _ _), (measure u (encode s)); simpl; congruence.
Qed.
Theorem count_uncertainty u e n : count u e n = Inconclusive ->
  countRow u e n = Undetermined /\ ~ finished (prefix e n).
Proof.
  unfold count. destruct (compact u e n); try discriminate.
  destruct (countRow u e n); try discriminate. intro E. split; [reflexivity|].
  intro H. apply (finished_measure u _ H).
  destruct (measure u (encode (prefix e n))); try discriminate; reflexivity.
Qed.

Print Assumptions count_uncertainty.
