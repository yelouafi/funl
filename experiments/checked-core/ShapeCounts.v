(* An exact analysis for the fragment whose control flow depends on
   answer kinds and multiplicities. Reuse Core.expr and Core.evalIn.
   The checker cannot inspect values, traces, or the syntax of a child
   after receiving its summary. *)
Require Import Core.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Inductive kind := Numeric | Tupled.
Definition kindOf v := match v with Num _ => Numeric | Tup _ => Tupled end.
Record counts := Counts { numbers : nat; tuples : nat }.
Definition cardinal c := numbers c + tuples c.
Definition emptyCounts := Counts 0 0.
Definition unitCounts t :=
  match t with Numeric => Counts 1 0 | Tupled => Counts 0 1 end.
Definition addCounts a b :=
  Counts (numbers a + numbers b) (tuples a + tuples b).

(* Some (Counts 0 0) is ordinary failure. None is absence of a
   completed, fault-free result. A subsequent filter cannot hide an
   earlier fault. *)
Definition result := option counts.
Definition noneGiven : result := Some emptyCounts.
Definition giveOne t : result := Some (unitCounts t).
Definition combineCounts (p q : result) : result :=
  match p, q with Some a, Some b => Some (addCounts a b) | _, _ => None end.

(* A continuation has two rows, one per kind. Zero uses of a row
   impose no obligation on it. Positive uses multiply both counts. *)
Definition copies n (p : result) : result :=
  match p with
  | Some c => Some (Counts (n * numbers c) (n * tuples c))
  | None => if n =? 0 then noneGiven else None
  end.
Definition applyRows (p : result) (k : kind -> result) : result :=
  match p with
  | Some c => combineCounts (copies (numbers c) (k Numeric))
                            (copies (tuples c) (k Tupled))
  | None => None
  end.

Lemma combine_zero_left p : combineCounts noneGiven p = p.
Proof. destruct p as [[n t]|]; reflexivity. Qed.
Lemma combine_zero_right p : combineCounts p noneGiven = p.
Proof. destruct p as [[n t]|]; [unfold combineCounts, addCounts, noneGiven; simpl;
  now rewrite !Nat.add_0_r|reflexivity]. Qed.
Lemma combine_assoc p q r :
  combineCounts (combineCounts p q) r = combineCounts p (combineCounts q r).
Proof.
  destruct p, q, r; try reflexivity.
  unfold combineCounts, addCounts; simpl. now rewrite !Nat.add_assoc.
Qed.
Lemma combine_swap p q :
  combineCounts p q = combineCounts q p.
Proof.
  destruct p, q; try reflexivity. unfold combineCounts, addCounts; simpl.
  now rewrite (Nat.add_comm (numbers c)), (Nat.add_comm (tuples c)).
Qed.
Lemma copies_zero p : copies 0 p = noneGiven.
Proof. destruct p; reflexivity. Qed.
Lemma copies_one p : copies 1 p = p.
Proof. destruct p as [[n t]|]; [unfold copies; simpl; now rewrite !Nat.add_0_r|reflexivity]. Qed.
Lemma copies_add m n p :
  copies (m+n) p = combineCounts (copies m p) (copies n p).
Proof.
  destruct p; [unfold copies, combineCounts, addCounts; simpl;
    now rewrite !Nat.mul_add_distr_r|destruct m,n; reflexivity].
Qed.
Lemma apply_unit t k : applyRows (giveOne t) k = k t.
Proof.
  destruct t; unfold applyRows, giveOne; simpl; rewrite copies_zero, copies_one;
    auto using combine_zero_left, combine_zero_right.
Qed.
Lemma apply_empty k : applyRows noneGiven k = noneGiven.
Proof. unfold applyRows, noneGiven; simpl. rewrite !copies_zero. reflexivity. Qed.
Lemma apply_add p q k :
  applyRows (combineCounts p q) k = combineCounts (applyRows p k) (applyRows q k).
Proof.
  destruct p as [a|], q as [b|]; try reflexivity.
  - cbn [applyRows combineCounts addCounts numbers tuples]. rewrite !copies_add.
    rewrite !combine_assoc. f_equal. rewrite <- !combine_assoc. f_equal.
    apply combine_swap.
  - destruct (applyRows (Some a) k); reflexivity.
Qed.

(* The abstraction on concrete observations. No part of the static
   analysis below calls observe or the evaluator. *)
Fixpoint observe s : result :=
  match s with
  | Done => noneGiven
  | Wrong | Cut => None
  | Give v t => combineCounts (giveOne (kindOf v)) (observe t)
  end.

Lemma observe_append s t :
  observe (append s t) = combineCounts (observe s) (observe t).
Proof.
  induction s; cbn [append observe]; try reflexivity.
  - now rewrite combine_zero_left.
  - now rewrite IHs, combine_assoc.
Qed.
Lemma observe_bind s f k :
  (forall x, observe (f x) = k (kindOf x)) ->
  observe (bind s f) = applyRows (observe s) k.
Proof.
  intro F. induction s; cbn [bind observe]; try reflexivity.
  - now rewrite apply_empty.
  - now rewrite observe_append, F, IHs, apply_add, apply_unit.
Qed.

Definition allowed t c :=
  match t with
  | Number => tuples c =? 0
  | Tuple => numbers c =? 0
  | Any => true
  end.

Lemma observe_complete s : complete s -> exists c, observe s = Some c.
Proof.
  induction s; cbn [complete observe]; try contradiction; [intro; eexists; reflexivity|].
  intro C. destruct (IHs C) as [c E]. rewrite E. eexists; reflexivity.
Qed.

Lemma observe_spec s : forall c, observe s = Some c ->
  complete s /\ size s = cardinal c /\ (forall t, safe t s <-> allowed t c = true).
Proof.
  induction s; intros c E; cbn [observe] in E; try discriminate.
  - inversion E; subst. split; [exact I|]. split; [reflexivity|].
    destruct t; simpl; tauto.
  - destruct (observe s) as [b|] eqn:B; try discriminate.
    inversion E; subst. destruct (IHs b eq_refl) as [C [N H]].
    split; [exact C|]. split.
    + destruct v; unfold cardinal, addCounts in *; simpl in *; lia.
    + intro t. simpl. rewrite H. destruct t,v; simpl; intuition discriminate.
Qed.

Definition assertSingle (p : result) :=
  match p with
  | Some c => if cardinal c =? 1 then Some c else None
  | None => None
  end.
Definition collectNumbers (p : result) :=
  match p with
  | Some c => if allowed Number c then giveOne Tupled else None
  | None => None
  end.

Lemma observe_check s : observe (check s) = assertSingle (observe s).
Proof.
  destruct s as [| | |v [| | |w s]]; try reflexivity.
  - destruct v; reflexivity.
  - destruct (observe (Give v (Give w s))) as [c|] eqn:E; [|reflexivity].
    destruct (observe_spec _ _ E) as [_ [N _]].
    unfold assertSingle. rewrite <- N. reflexivity.
Qed.

Lemma collect_form s :
  collect s = Wrong \/ collect s = Cut \/ exists xs, collect s = ret (Tup xs).
Proof.
  induction s as [| | |[n|xs] s IH]; simpl; try solve [auto|right; right; eexists; reflexivity].
  destruct IH as [E|[E|[ys E]]]; rewrite E; try solve [auto|right; right; eexists; reflexivity].
Qed.
Lemma observe_collect s : observe (collect s) = collectNumbers (observe s).
Proof.
  induction s as [| | |v s IH]; try reflexivity.
  cbn [observe]. destruct v.
  - assert (E : collectNumbers (combineCounts (giveOne Numeric) (observe s)) =
                collectNumbers (observe s)) by (destruct (observe s); reflexivity).
    cbn [kindOf]. rewrite E, <- IH. cbn [collect].
    destruct (collect_form s) as [A|[A|[ys A]]]; rewrite A; reflexivity.
  - destruct (observe s); reflexivity.
Qed.

(* Keep fragment membership separate from a fault in a supported
   expression. The public verdict below distinguishes the two. *)
Fixpoint supported e :=
  match e with
  | Input | Lit _ | Fail _ | FilterNum | Inc | Var _ | AddVar _ | ConsVar _ => true
  | Or a b | Then a b | LetIn a b => supported a && supported b
  | All a | AssertOne a => supported a
  | Each | One _ | Cases _ _ _ | TupleCases _ _ _ | Self => false
  end.

Fixpoint profile e (ctx : list kind) t : result :=
  let here a := profile a ctx t in
  match e with
  | Input => giveOne t
  | Lit v => giveOne (kindOf v)
  | Fail _ => noneGiven
  | FilterNum => match t with Numeric => giveOne Numeric | Tupled => noneGiven end
  | Inc => match t with Numeric => giveOne Numeric | Tupled => None end
  | Or a b => combineCounts (here a) (here b)
  | Then a b => applyRows (here a) (profile b ctx)
  | LetIn a b => applyRows (here a) (fun u => profile b (u :: ctx) t)
  | Var i => match nth_error ctx i with Some u => giveOne u | None => None end
  | AddVar i => match t, nth_error ctx i with
                | Numeric, Some Numeric => giveOne Numeric | _, _ => None end
  | ConsVar i => match t, nth_error ctx i with
                 | Tupled, Some Numeric => giveOne Tupled | _, _ => None end
  | All a => collectNumbers (here a)
  | AssertOne a => assertSingle (here a)
  | _ => None
  end.

Theorem profile_exact e : supported e = true ->
  forall call env x,
    observe (evalIn call env e x) = profile e (map kindOf env) (kindOf x).
Proof.
  induction e; intros H call env x; cbn [supported] in H; try discriminate;
    cbn [evalIn profile]; try reflexivity; try apply andb_true_iff in H as [A B].
  - destruct x; reflexivity.
  - destruct v; reflexivity.
  - destruct x; reflexivity.
  - destruct x; reflexivity.
  - now rewrite observe_append, IHe1, IHe2.
  - rewrite <- (IHe1 A call env x). apply observe_bind. intro y. now apply IHe2.
  - now rewrite observe_collect, IHe.
  - now rewrite observe_check, IHe.
  - unfold lookup. rewrite nth_error_map. destruct (nth_error env index) as [[|]|]; reflexivity.
  - unfold addLocal. rewrite nth_error_map.
    destruct x, (nth_error env index) as [[|]|]; reflexivity.
  - rewrite <- (IHe1 A call env x). apply observe_bind. intro y.
    exact (IHe2 B call (y::env) x).
  - unfold consLocal. rewrite nth_error_map.
    destruct x, (nth_error env index) as [[|]|]; reflexivity.
Qed.

Definition satisfies (q : spec) (p : result) :=
  match p with
  | Some c => allowed (fst q) c &&
              subcount (B (cardinal c) (Some (cardinal c))) (snd q)
  | None => false
  end.

Lemma exact_bound b n :
  subcount (B n (Some n)) b = true <-> lo b <= n /\ capped (hi b) n.
Proof.
  unfold subcount; simpl. rewrite andb_true_iff, Nat.leb_le.
  destruct (hi b); simpl; [rewrite Nat.leb_le|]; tauto.
Qed.

Lemma satisfies_spec q s : satisfies q (observe s) = true <->
  complete s /\ meets q s.
Proof.
  destruct (observe s) as [c|] eqn:E.
  - destruct (observe_spec _ _ E) as [C [N S]].
    unfold satisfies, meets, good, counted. rewrite andb_true_iff, exact_bound, S, N.
    tauto.
  - split; [discriminate|]. intros [C _]. destruct (observe_complete _ C) as [c H].
    congruence.
Qed.

(* Test the two possible input kinds separately. Summing the two rows
   for Any would count two different invocations as one search. *)
Definition checkKinds d (test : kind -> bool) :=
  match d with
  | Number => test Numeric
  | Tuple => test Tupled
  | Any => test Numeric && test Tupled
  end.
Definition verdict d q ctx e : option bool :=
  if supported e then
    Some (checkKinds d (fun t => satisfies q (profile e ctx t)))
  else None.

Lemma kinds_spec d test : checkKinds d test = true <->
  forall x, has d x -> test (kindOf x) = true.
Proof.
  destruct d; simpl.
  - split; [intros H [|]; simpl; tauto|intro H; exact (H (Num 0) I)].
  - split; [intros H [|]; simpl; tauto|intro H; exact (H (Tup []) I)].
  - rewrite andb_true_iff. split; [intros H [|]; simpl; tauto|].
    intro H. split; [exact (H (Num 0) I)|exact (H (Tup []) I)].
Qed.

(* At positive unfolding depth this fragment always exhausts or
   faults. At depth zero the evaluator returns Cut for every body. *)
Theorem verdict_exact d q fixed e n :
  verdict d q (map kindOf fixed) e = Some true <->
  supported e = true /\
  forall x, has d x -> complete (runIn fixed (S n) e x) /\ meets q (runIn fixed (S n) e x).
Proof.
  unfold verdict. destruct (supported e) eqn:E.
  - split.
    + intro H. injection H as H. pose proof (proj1 (kinds_spec _ _) H) as K.
      split; [reflexivity|].
      intros x X. apply satisfies_spec. cbn [runIn]. rewrite profile_exact by exact E. exact (K x X).
    + intros [_ H]. f_equal. apply kinds_spec. intros x X.
      rewrite <- (profile_exact _ E (runIn fixed n e) fixed x).
      apply satisfies_spec. apply (H x X).
  - split; [discriminate|intros [F _]; discriminate].
Qed.

Corollary verdict_sound d q fixed e :
  verdict d q (map kindOf fixed) e = Some true ->
  forall x n, has d x -> meets q (runIn fixed n e x).
Proof.
  intros V x [|n] X; [apply cut_good|].
  exact (proj2 (proj2 (proj1 (verdict_exact _ _ _ _ n) V) x X)).
Qed.

Print Assumptions profile_exact.
Print Assumptions verdict_exact.
Print Assumptions verdict_sound.
