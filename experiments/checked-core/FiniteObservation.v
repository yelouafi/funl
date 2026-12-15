(* Finite observations of arbitrarily long words. A machine reads the
   tail first. The reachable set grows strictly until closed. *)
From Coq Require Import List Bool Arith Lia.
Import ListNotations.
Set Implicit Arguments.

(* Even two small tests can have a very large theoretical product.
   Keep its cardinality lazy. Only the proof needs the full state list. *)
Inductive budget := Spent | More (rest : unit -> budget).
Fixpoint size b := match b with Spent => 0 | More k => S (size (k tt)) end.
Fixpoint delay n := match n with 0 => Spent | S m => More (fun _ => delay m) end.
Fixpoint add a b := match a with Spent => b tt | More k => More (fun _ => add (k tt) b) end.
Fixpoint product a b :=
  match a with Spent => Spent | More k => add b (fun _ => product (k tt) b) end.
Lemma size_delay n : size (delay n) = n.
Proof. induction n; simpl; auto. Qed.
Lemma size_add a b : size (add a b) = size a + size (b tt).
Proof. induction a; simpl; auto. Qed.
Lemma size_product a b : size (product a b) = size a * size b.
Proof. induction a; simpl; auto. rewrite size_add. auto. Qed.

(* Short-circuit also under vm_compute, which evaluates function arguments. *)
Fixpoint everyItem {A : Type} (f : A -> bool) l :=
  match l with [] => true | x::r => if f x then everyItem f r else false end.
Lemma everyItem_iff {A : Type} (f : A -> bool) l :
    everyItem f l = true <-> forall x, In x l -> f x = true.
Proof.
  induction l as [|a l H]; simpl; [tauto|].
  destruct (f a) eqn:E; [rewrite H|]; split; intros X; try discriminate;
    [intros x [<-|Y]; auto|auto|specialize (X a (or_introl eq_refl)); congruence].
Qed.

Section Observation.
Variable letter : Type.
Notation word := (list letter).
Record regular (P : word -> Prop) := Machine {
  state : Type;
  equal : forall a b : state, {a = b} + {a <> b};
  limit : budget;
  start : state;
  step : letter -> state -> state;
  accept : state -> bool;
  covered : exists nodes, length nodes = size limit /\
    forall w, In (fold_right step start w) nodes;
  correct : forall w, accept (fold_right step start w) = true <-> P w
}.

Definition constant (P : Prop) (d : {P}+{~P}) : regular (fun _ => P).
Proof.
  refine (@Machine _ unit (fun a b => left _) (delay 1) tt (fun _ _ => tt)
    (fun _ => if d then true else false) _ _).
  - destruct a,b. reflexivity.
  - exists [tt]. split; [reflexivity|]. intros [|a w]; simpl; auto.
  - intro w. destruct d; intuition discriminate.
Defined.
Definition change_test P Q (m : regular P) (E : forall w, P w <-> Q w) : regular Q.
Proof.
  refine (@Machine _ _ (equal m) (limit m) (start m) (step m) (accept m) (covered m) _).
  intro w. rewrite correct. apply E.
Defined.
Lemma paired_run P Q (m : regular P) (n : regular Q) w :
  fold_right (fun i t => (step m i (fst t),step n i (snd t))) (start m,start n) w =
    (fold_right (step m) (start m) w,fold_right (step n) (start n) w).
Proof. induction w; simpl; [reflexivity|now rewrite IHw]. Qed.
Definition combine P Q R (m : regular P) (n : regular Q) (f : bool -> bool -> bool)
    (E : forall w a b, (a = true <-> P w) -> (b = true <-> Q w) ->
      (f a b = true <-> R w)) : regular R.
Proof.
  refine (@Machine _ (state m * state n)%type _
    (product (limit m) (limit n)) (start m,start n)
    (fun i t => (step m i (fst t),step n i (snd t)))
    (fun t => f (accept m (fst t)) (accept n (snd t))) _ _).
  - decide equality; apply equal.
  - destruct (covered m) as [u [U A]], (covered n) as [v [V B]].
    exists (list_prod u v). split; [now rewrite prod_length, size_product, U, V|].
    intro w. rewrite paired_run. apply in_prod; auto.
  - intro w. rewrite paired_run. apply E; apply correct.
Defined.
Definition conjunction P Q (p : regular P) (q : regular Q) :
    regular (fun w => P w /\ Q w).
Proof.
  refine (combine _ p q andb _). intros w a b A B. now rewrite andb_true_iff, A, B.
Defined.
Definition choose P Q R (p : regular P) (q : regular Q) (r : regular R) :
    regular (fun w => (P w /\ Q w) \/ (~ P w /\ R w)).
Proof.
  refine (combine _ (conjunction p q)
    (combine (fun w => ~ P w /\ R w) p r (fun a b => negb a && b) _) orb _).
  - intros w [|] b A B; simpl in *; intuition discriminate.
  - intros w a b A B. now rewrite orb_true_iff, A, B.
Defined.

Variable alphabet : list letter.
Hypothesis full : forall a, In a alphabet.
Section Decide.
Variable P : word -> Prop.
Variable m : regular P.
Definition reachable (s : state m) := exists w, fold_right (step m) (start m) w = s.
(* Test against the already deduplicated set. Parallel columns often
   agree on every bit inspected by a particular comparison. *)
Fixpoint unique (l : list (state m)) :=
  match l with
  | [] => []
  | x::xs => let rest := unique xs in
             if in_dec (equal m) x rest then rest else x::rest
  end.
Lemma unique_in s l : In s (unique l) <-> In s l.
Proof.
  induction l as [|x xs IH]; [reflexivity|]. cbn [unique].
  destruct (in_dec (equal m) x (unique xs)); simpl; rewrite <- IH; intuition congruence.
Qed.
Lemma unique_nodup l : NoDup (unique l).
Proof.
  induction l as [|x xs IH]; cbn [unique]; [constructor|].
  destruct (in_dec (equal m) x (unique xs)); auto. constructor; auto.
Qed.
Definition expand (seen : list (state m)) :=
  unique (seen ++ flat_map (fun s => map (fun a => step m a s) alphabet) seen).
Lemma expand_iff seen s : In s (expand seen) <->
  In s seen \/ exists t a, In t seen /\ step m a t = s.
Proof.
  unfold expand. rewrite unique_in, in_app_iff, in_flat_map. split.
  - intros [A|[t [H K]]]; auto. apply in_map_iff in K. firstorder.
  - intros [A|[t [a [H K]]]]; auto. right. exists t. split; auto.
    apply in_map_iff. exists a. auto.
Qed.
Lemma expand_real seen : (forall s, In s seen -> reachable s) ->
  forall s, In s (expand seen) -> reachable s.
Proof.
  intros R s H. apply expand_iff in H. destruct H as [A|[t [a [K <-]]]]; auto.
  destruct (R t K) as [w <-]. now exists (a::w).
Qed.
Fixpoint explore (n : budget) (seen : list (state m)) :=
  match n with
  | Spent => seen
  | More nextBudget =>
    let next := expand seen in
    if length next <=? length seen then seen else explore (nextBudget tt) next
  end.
Lemma explore_exact n seen : NoDup seen -> In (start m) seen ->
  (forall s, In s seen -> reachable s) ->
  size (limit m) < size n + length seen ->
  forall s, In s (explore n seen) <-> reachable s.
Proof.
  induction n as [|n IH] in seen |- *; intros D I R L s.
  - destruct (covered m) as [nodes [Z C]]. cbn [size] in L. assert (incl seen nodes).
    { intros t T. destruct (R _ T) as [w <-]. apply C. }
    pose proof (NoDup_incl_length D H). lia.
  - cbn [explore]. destruct (length (expand seen) <=? length seen) eqn:B.
    + apply Nat.leb_le in B.
      assert (incl seen (expand seen)) by (intros t T; apply expand_iff; auto).
      pose proof (NoDup_length_incl D B H) as closed.
      split; auto. intros [w <-]. induction w as [|a w IHw]; auto.
      apply closed. apply expand_iff. right. cbn. eauto.
    + apply Nat.leb_gt in B. apply (IH tt); eauto using expand_real; cbn [size] in *; try lia.
      * apply unique_nodup.
      * apply expand_iff. auto.
Qed.
(* Cheap counterexamples often appear in the first expansion. A positive
   verdict always requires the entire reachable set. *)
Definition universal :=
  if accept m (start m) then
    if everyItem (fun a => accept m (step m a (start m))) alphabet then
      forallb (accept m) (explore (limit m) [start m])
    else false
  else false.
Theorem universal_iff : universal = true <-> forall w, P w.
Proof.
  assert (E : forall s, In s (explore (limit m) [start m]) <-> reachable s).
  { apply explore_exact; simpl; auto.
    - repeat constructor. tauto.
    - intros s [<-|[]]. now exists [].
    - lia. }
  unfold universal. split.
  - destruct (accept m (start m)), (everyItem (fun a => accept m (step m a (start m))) alphabet); try discriminate.
    rewrite forallb_forall. intros A w. apply (correct m). apply A. apply E. now exists w.
  - intro A. pose proof (proj2 (correct m []) (A [])) as Z. cbn in Z. assert (F : everyItem (fun a => accept m (step m a (start m))) alphabet = true).
    { rewrite everyItem_iff. intros a _. exact (proj2 (correct m [a]) (A [a])). }
    rewrite Z, F.
    rewrite forallb_forall. intros s I. apply E in I. destruct I as [w <-]. apply (correct m). auto.
Qed.
End Decide.
End Observation.
