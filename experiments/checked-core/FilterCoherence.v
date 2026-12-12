(* What information does distribution over choice force us to keep? *)
Require Import Core Sizes ShapeCounts.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

Definition nnt := Or (Lit (Num 1)) (Or (Lit (Num 2)) (Lit (Tup []))).
Definition ntt := Or (Lit (Num 1)) (Or (Lit (Tup [])) (Lit (Tup []))).
Definition filtered e := Then e FilterNum.

(* Use only the laws on literal trees. The remainder of the language,
   the choice of abstract domain, and how rejection is encoded inside
   it are immaterial. A successful count query returns an interval. *)
Inductive literals : expr -> Prop :=
  | leaf : forall v, literals (Lit v)
  | fork : forall a b, literals a -> literals b -> literals (Or a b).

Definition exactLeaves (query : expr -> option bounds) :=
  (forall n, query (Lit (Num n)) = Some single) /\
  (forall xs, query (Lit (Tup xs)) = Some zero).
Definition additive (query : expr -> option bounds) :=
  forall a b i j, literals a -> literals b ->
  query a = Some i -> query b = Some j -> query (Or a b) = Some (plus i j).

(* Neither rejection nor widening on mixed inputs can preserve both
   exact leaves and distribution with ordinary addition on choice. *)
Theorem forced_counts query : exactLeaves query -> additive query ->
  query nnt = Some (exactly 2) /\ query ntt = Some single.
Proof.
  intros [N T] A. unfold nnt, ntt.
  split.
  - exact (A _ _ _ _ (leaf _) (fork _ _ (leaf _) (leaf _)) (N 1)
            (A _ _ _ _ (leaf _) (leaf _) (N 2) (T []))).
  - exact (A _ _ _ _ (leaf _) (fork _ _ (leaf _) (leaf _)) (N 1)
            (A _ _ _ _ (leaf _) (leaf _) (T []) (T []))).
Qed.

Theorem must_distinguish {A : Type} (summary : expr -> A)
    (filterCount : A -> option bounds) :
  let query := fun e => filterCount (summary e) in
  exactLeaves query -> additive query -> summary nnt <> summary ntt.
Proof.
  intros query L D E. destruct (forced_counts query L D) as [X Y].
  unfold query in X,Y. rewrite E,Y in X. discriminate.
Qed.

(* Even a different implementation must collide if it reports one
   sound shape and the exact total on these two completed searches. *)
Definition tightOn (summary : expr -> option spec) e :=
  let s := run 1 e (Num 0) in
  exists t, safe t s /\ summary e = Some (t, exactly (size s)).

Theorem no_tight_shape_filter (summary : expr -> option spec) :
  tightOn summary nnt -> tightOn summary ntt ->
  ~ exists f : option spec -> option bounds,
    exactLeaves (fun e => f (summary e)) /\
    additive (fun e => f (summary e)).
Proof.
  intros [u [A X]] [v [B Y]] [f [L D]].
  apply (must_distinguish summary f L D).
  rewrite X, Y. destruct u,v; simpl in A,B; intuition.
Qed.

(* Relate the query-level condition to a law of whole programs.
   The analysis may be partial. When both sides return intervals, choice
   adds them. Distribution is required only for FilterNum on literal trees. *)
Corollary no_distributive_report (summary : expr -> option spec)
    (report : expr -> option bounds) (f : option spec -> option bounds) :
  tightOn summary nnt -> tightOn summary ntt ->
  (forall e, report (filtered e) = f (summary e)) ->
  exactLeaves (fun e => report (filtered e)) ->
  (forall a b i j, report a = Some i -> report b = Some j ->
                   report (Or a b) = Some (plus i j)) ->
  ~ (forall a b, literals a -> literals b ->
      report (filtered (Or a b)) = report (Or (filtered a) (filtered b))).
Proof.
  intros X Y F [N T] P D. apply (no_tight_shape_filter summary X Y).
  exists f. split.
  - split; intro; rewrite <- F; auto.
  - intros a b i j A B. rewrite <- !F, (D a b A B). apply P.
Qed.

(* Core's existing public shape and total count collide even before
   filtering. The result is independent of the recursive signature. *)
Definition coarse d q ctx t e := inferIn d q ctx e t.
Lemma collision d q ctx t :
  coarse d q ctx t nnt = Some (Any, exactly 3) /\
  coarse d q ctx t ntt = Some (Any, exactly 3).
Proof. split; reflexivity. Qed.

Theorem no_coarse_filter d q ctx t :
  ~ exists f : option spec -> option bounds,
    exactLeaves (fun e => f (coarse d q ctx t e)) /\
    additive (fun e => f (coarse d q ctx t e)).
Proof.
  intros [f [L D]]. apply (must_distinguish (coarse d q ctx t) f L D).
  reflexivity.
Qed.

(* The corresponding evaluator law includes order, duplicates, faults
   and cuts. Only distribution over the producer is claimed. *)
Lemma append_group s t u : append (append s t) u = append s (append t u).
Proof. induction s; simpl; congruence. Qed.
Lemma bind_choice s t k : bind (append s t) k = append (bind s k) (bind t k).
Proof. induction s; simpl; try reflexivity. now rewrite IHs, append_group. Qed.
Theorem eval_distributes a b c call env x :
  evalIn call env (Then (Or a b) c) x =
  evalIn call env (Or (Then a c) (Then b c)) x.
Proof. apply bind_choice. Qed.

(* The richer analysis has exactly the two properties that cannot
   coexist at the coarse interface. FilterNum projects the numeric row. *)
Definition numericPart (p : result) : result :=
  match p with Some c => Some (Counts (numbers c) 0) | None => None end.
Lemma filter_projection e ctx t :
  profile (filtered e) ctx t = numericPart (profile e ctx t).
Proof.
  cbn [filtered profile]. destruct (profile e ctx t) as [[n m]|]; [|reflexivity].
  unfold applyRows, giveOne, combineCounts, copies, noneGiven, addCounts, numericPart.
  simpl. now rewrite !Nat.mul_0_r, Nat.mul_1_r, Nat.add_0_r.
Qed.

Definition filterReport ctx t e : option bounds :=
  if supported e then
    match profile (filtered e) ctx t with
    | Some c => Some (exactly (cardinal c))
    | None => None
    end
  else None.

Lemma literal_supported e : literals e -> supported e = true.
Proof. induction 1; simpl; [reflexivity|now rewrite IHliterals1, IHliterals2]. Qed.
Theorem restored ctx t :
  exactLeaves (filterReport ctx t) /\ additive (filterReport ctx t).
Proof.
  split; [split; reflexivity|]. intros a b i j A B.
  unfold filterReport. cbn [supported].
  rewrite (literal_supported _ A), (literal_supported _ B), !filter_projection. cbn [profile].
  destruct (profile a ctx t) as [[n m]|], (profile b ctx t) as [[u v]|];
    intros X Y; try discriminate.
  inversion X; inversion Y; subst.
  unfold numericPart, combineCounts, addCounts, plus, exactly, cardinal; simpl.
  now rewrite !Nat.add_0_r.
Qed.

(* Every input kind and every local environment are included, so these
   equations can be used underneath a binder or on either side of Then.
   No equality of Coq functions or extensionality axiom is needed. *)
Definition sameProfile a b :=
  supported a = supported b /\
  forall ctx t, profile a ctx t = profile b ctx t.

(* Generalize the two witnesses. On any tree of literals, the two
   laws force the numeric count. The exact total fixes the rest. *)
Lemma forced_profile query : exactLeaves query -> additive query ->
  forall e, literals e -> exists c,
    query e = Some (exactly (numbers c)) /\
    size (run 1 e (Num 0)) = cardinal c /\
    forall ctx t, profile e ctx t = Some c.
Proof.
  intros [N T] A e L.
  assert (P : exists c, query e = Some (exactly (numbers c)) /\
                      forall ctx t, profile e ctx t = Some c).
  { induction L as [v|a b X [p [F P]] Y [q [G Q]]].
    - exists (unitCounts (kindOf v)). split; [destruct v; auto|reflexivity].
    - exists (addCounts p q). split.
      + exact (A _ _ _ _ X Y F G).
      + intros. cbn [profile]. now rewrite P,Q. }
  destruct P as [c [F P]]. exists c. split; [exact F|]. split; [|exact P].
  assert (O : observe (run 1 e (Num 0)) = Some c).
  { unfold run. cbn [runIn]. rewrite profile_exact by now apply literal_supported. apply P. }
  exact (proj1 (proj2 (observe_spec _ _ O))).
Qed.

Theorem minimum_information {A : Type} (summary : expr -> A)
    (totalCount : A -> nat) (filterCount : A -> option bounds) :
  let query := fun e => filterCount (summary e) in
  exactLeaves query -> additive query ->
  (forall e, literals e -> totalCount (summary e) = size (run 1 e (Num 0))) ->
  forall a b, literals a -> literals b -> summary a = summary b -> sameProfile a b.
Proof.
  intros query L D T a b X Y E.
  destruct (forced_profile query L D a X) as [[i j] [F [M P]]].
  destruct (forced_profile query L D b Y) as [[k l] [G [N Q]]].
  unfold query in F,G. rewrite E,G in F. inversion F.
  rewrite <- (T a X), E, (T b Y), N in M. unfold cardinal in M. simpl in M.
  split; [now rewrite (literal_supported _ X), (literal_supported _ Y)|].
  intros ctx t. rewrite P,Q. f_equal. f_equal; lia.
Qed.

Lemma same_verdict a b : sameProfile a b ->
  forall d q ctx, verdict d q ctx a = verdict d q ctx b.
Proof.
  intros [S H] d q ctx. unfold verdict. rewrite S.
  destruct d; cbn [checkKinds]; now rewrite !H.
Qed.

Lemma same_rows p f g :
  (forall t, f t = g t) -> applyRows p f = applyRows p g.
Proof. intro H. destruct p; cbn [applyRows]; [now rewrite !H|reflexivity]. Qed.

Lemma same_or a b c d : sameProfile a b -> sameProfile c d ->
  sameProfile (Or a c) (Or b d).
Proof.
  intros [S F] [T G]. split; cbn [supported]; [now rewrite S,T|].
  intros ctx t. cbn [profile]. now rewrite F,G.
Qed.
Lemma same_then a b c d : sameProfile a b -> sameProfile c d ->
  sameProfile (Then a c) (Then b d).
Proof.
  intros [S F] [T G]. split; cbn [supported]; [now rewrite S,T|].
  intros ctx t. cbn [profile]. rewrite F. apply same_rows. apply G.
Qed.
Lemma same_let a b c d : sameProfile a b -> sameProfile c d ->
  sameProfile (LetIn a c) (LetIn b d).
Proof.
  intros [S F] [T G]. split; cbn [supported]; [now rewrite S,T|].
  intros ctx t. cbn [profile]. rewrite F. apply same_rows. intro u. apply G.
Qed.
Lemma same_all a b : sameProfile a b -> sameProfile (All a) (All b).
Proof. intros [S F]. split; [exact S|intros ctx t; cbn [profile]; now rewrite F]. Qed.
Lemma same_assert a b : sameProfile a b -> sameProfile (AssertOne a) (AssertOne b).
Proof. intros [S F]. split; [exact S|intros ctx t; cbn [profile]; now rewrite F]. Qed.

(* The proof uses linearity of sequencing. It never inspects a, b or c. *)
Theorem profile_distributes a b c :
  sameProfile (Then (Or a b) c) (Or (Then a c) (Then b c)).
Proof.
  split.
  - cbn [supported]. destruct (supported a), (supported b), (supported c); reflexivity.
  - intros. apply apply_add.
Qed.
Corollary verdict_distributes d q ctx a b c :
  verdict d q ctx (Then (Or a b) c) = verdict d q ctx (Or (Then a c) (Then b c)).
Proof. apply same_verdict, profile_distributes. Qed.

(* Every concrete kind has a witness. Therefore equality of evaluator
   observations already suffices to prove profile equality on this fragment. *)
Definition witness t := match t with Numeric => Num 0 | Tupled => Tup [] end.
Lemma witness_kind t : kindOf (witness t) = t.
Proof. destruct t; reflexivity. Qed.
Lemma witness_env ctx : map kindOf (map witness ctx) = ctx.
Proof. induction ctx; simpl; [reflexivity|now rewrite witness_kind, IHctx]. Qed.
Theorem semantic_coherence a b : supported a = true -> supported b = true ->
  (forall env x, runIn env 1 a x = runIn env 1 b x) -> sameProfile a b.
Proof.
  intros A B H. split; [congruence|]. intros ctx t.
  specialize (H (map witness ctx) (witness t)). cbn [runIn] in H.
  apply (f_equal observe) in H. now rewrite (profile_exact a A), (profile_exact b B),
    witness_env, witness_kind in H.
Qed.

(* The count equations are checked as abstract equalities. *)
Lemma apply_identity p : applyRows p giveOne = p.
Proof.
  destruct p as [[n m]|]; [|reflexivity].
  unfold applyRows, giveOne, combineCounts, copies, addCounts. simpl.
  now rewrite !Nat.mul_0_r, !Nat.mul_1_r, Nat.add_0_r.
Qed.
Theorem then_left_unit e : sameProfile (Then Input e) e.
Proof. split; [reflexivity|intros; apply apply_unit]. Qed.
Theorem then_right_unit e : sameProfile (Then e Input) e.
Proof.
  split; [cbn [supported]; apply andb_true_r|].
  intros ctx t. change (applyRows (profile e ctx t) giveOne = profile e ctx t). apply apply_identity.
Qed.
Theorem let_return e : sameProfile (LetIn e (Var 0)) e.
Proof.
  split; [cbn [supported]; apply andb_true_r|].
  intros ctx t. change (applyRows (profile e ctx t) giveOne = profile e ctx t). apply apply_identity.
Qed.
Theorem or_left_unit t e : sameProfile (Or (Fail t) e) e.
Proof. split; [reflexivity|intros; apply combine_zero_left]. Qed.
Theorem or_right_unit t e : sameProfile (Or e (Fail t)) e.
Proof. split; [cbn [supported]; apply andb_true_r|intros; apply combine_zero_right]. Qed.
Theorem or_group a b c : sameProfile (Or (Or a b) c) (Or a (Or b c)).
Proof. split; [cbn [supported]; now rewrite andb_assoc|intros; apply combine_assoc]. Qed.

(* An alternative proof route: lift a trace equation through exactness. *)
Lemma bind_group s k h : bind (bind s k) h = bind s (fun v => bind (k v) h).
Proof. induction s; simpl; try reflexivity. now rewrite bind_choice, IHs. Qed.
Theorem then_group a b c :
  supported a = true -> supported b = true -> supported c = true ->
  sameProfile (Then (Then a b) c) (Then a (Then b c)).
Proof.
  intros A B C. apply semantic_coherence; try solve [cbn [supported]; now rewrite A,B,C].
  intros env x. cbn [runIn evalIn]. apply bind_group.
Qed.

(* A boundary of this representation. Counting by kind forgets order.
   One needs to know which kind came first. *)
Definition numFirst := Or (Lit (Num 1)) (Lit (Tup [])).
Definition tupleFirst := Or (Lit (Tup [])) (Lit (Num 1)).
Theorem order_lost ctx t :
  profile numFirst ctx t = profile tupleFirst ctx t /\
  ~ exists firstCounts : result -> result, forall e,
    supported e = true ->
    firstCounts (profile e ctx t) =
      observe (evalIn (fun _ => Cut) (map witness ctx) (One e) (witness t)).
Proof.
  split; [reflexivity|]. intros [F H].
  pose proof (H numFirst eq_refl) as N. pose proof (H tupleFirst eq_refl) as T.
  change (F (Some (Counts 1 1)) = Some (Counts 1 0)) in N.
  change (F (Some (Counts 1 1)) = Some (Counts 0 1)) in T. congruence.
Qed.

Print Assumptions no_tight_shape_filter.
Print Assumptions no_distributive_report.
Print Assumptions no_coarse_filter.
Print Assumptions eval_distributes.
Print Assumptions restored.
Print Assumptions minimum_information.
Print Assumptions verdict_distributes.
Print Assumptions semantic_coherence.
Print Assumptions then_group.
Print Assumptions order_lost.
