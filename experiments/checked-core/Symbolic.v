(* A finite quotient for all numeric inputs up to the first demanded
   call. At budget d, values below d are exact. Values at least d have
   enough successors to survive any d predecessor inspections. *)
Require Import Core Erasure Termination.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Definition near d (i j : nat) := i = j \/ (d <= i /\ d <= j).
Inductive alike d : value -> value -> Prop :=
  | numbers i j : near d i j -> alike d (Num i) (Num j)
  | tuples xs ys : Forall2 (near d) xs ys -> alike d (Tup xs) (Tup ys).
Inductive same d : trace -> trace -> Prop :=
  | sameDone : same d Done Done
  | sameCut : same d Cut Cut
  | sameWrong : same d Wrong Wrong
  | sameGive v w s t : alike d v w -> same d s t -> same d (Give v s) (Give w t).
Local Hint Constructors alike same : core.

Lemma weaken_list {A} (P Q : A -> A -> Prop) xs ys :
  (forall x y, P x y -> Q x y) -> Forall2 P xs ys -> Forall2 Q xs ys.
Proof. intros W H. induction H; auto. Qed.
Lemma weaker d k x y : k <= d -> alike d x y -> alike k x y.
Proof.
  intros L H. destruct H; constructor; [|eapply weaken_list; [|eassumption]];
    unfold near in *; intros; lia.
Qed.
Lemma same_weaker d k s t : k <= d -> same d s t -> same k s t.
Proof. intros L H. induction H; eauto using weaker. Qed.
Lemma alike_refl d x : alike d x x.
Proof.
  destruct x; constructor; [now left|].
  induction xs; constructor; auto. now left.
Qed.
Lemma same_ret d x y : alike d x y -> same d (ret x) (ret y).
Proof. unfold ret; auto. Qed.
Lemma same_append d s t p q :
  same d s t -> same d p q -> same d (append s p) (append t q).
Proof. intros H P. induction H; simpl; auto. Qed.
Lemma same_bind d k s t f g :
  same d s t -> (forall v w, alike d v w -> same k (f v) (g w)) ->
  same k (bind s f) (bind t g).
Proof. intros H P. induction H; simpl; auto using same_append. Qed.
Lemma same_first d s t : same d s t -> same d (first s) (first t).
Proof. intro H. destruct H; simpl; auto using same_ret. Qed.
Lemma same_check d s t : same d s t -> same d (check s) (check t).
Proof. intro H. destruct H; simpl; auto. destruct H0; auto using same_ret. Qed.
Lemma same_collect d s t : same d s t -> same d (collect s) (collect t).
Proof.
  intro H. induction H; simpl; auto using same_ret, alike_refl.
  destruct H; auto. inversion IHsame; subst; simpl; auto.
  match goal with A : alike _ _ _ |- _ => inversion A; subst end; auto.
  apply same_ret. constructor. now constructor.
Qed.
Lemma same_items d xs ys : Forall2 (near d) xs ys -> same d (items xs) (items ys).
Proof. intro H. induction H; simpl; auto. Qed.
Lemma same_slot d xs ys i : Forall2 (alike d) xs ys ->
  match nth_error xs i, nth_error ys i with
  | Some x,Some y => alike d x y
  | None,None => True
  | _,_ => False
  end.
Proof. intro H. revert i. induction H; intros [|i]; simpl; auto; apply IHForall2. Qed.

(* Sequencing and binding spend the two budgets in succession.
   Choice and case arms start from the same budget. *)
Fixpoint budget e :=
  match e with
  | Then a b | LetIn a b => budget a + budget b
  | Or a b | TupleCases _ a b => Nat.max (budget a) (budget b)
  | Cases _ a b => S (Nat.max (budget a) (budget b))
  | One a | All a | AssertOne a => budget a
  | _ => 0
  end.

Definition stop (_ : value) := Cut.

Lemma same_cases d i j : near (S d) i j ->
  match i,j with
  | 0,0 => True
  | S k,S l => near d k l
  | _,_ => False
  end.
Proof. destruct i,j; unfold near; lia. Qed.

Theorem symbolic e : forall d k env env' v w, budget e + k <= d ->
  Forall2 (alike d) env env' -> alike d v w ->
  same k (evalIn stop env e v) (evalIn stop env' e w).
Proof.
  induction e; intros d k env env' x y D V X; cbn [budget] in D; cbn [evalIn].
  all: assert (L : k <= d) by lia.
  all: assert (W : forall j, j <= d -> Forall2 (alike j) env env')
    by (intros; eapply weaken_list; [|exact V]; eauto using weaker).
  - apply same_ret. eapply weaker; eauto.
  - apply same_ret. apply alike_refl.
  - constructor.
  - destruct X; auto. apply same_ret. constructor. unfold near in *; lia.
  - destruct X; auto. apply same_ret. constructor. unfold near in *; lia.
  - destruct X; auto. eapply same_weaker; [exact L|now apply same_items].
  - apply same_append; [apply (IHe1 d)|apply (IHe2 d)]; auto; lia.
  - apply (same_bind (budget e2+k)).
    + apply (IHe1 d); auto; lia.
    + intros v w H. apply (IHe2 (budget e2+k)); auto; apply W; lia.
  - apply same_first. eapply IHe; eauto.
  - apply same_collect. eapply IHe; eauto.
  - apply same_check. eapply IHe; eauto.
  - destruct X as [i j H|]; [|constructor].
    destruct d as [|d]; [lia|]. apply same_cases in H.
    destruct i,j; try contradiction.
    + apply (IHe1 d); [lia|apply W; lia|apply alike_refl].
    + apply (IHe2 d); [lia|apply W; lia|now constructor].
  - constructor.
  - unfold lookup. pose proof (same_slot _ _ _ index V) as S0.
    destruct (nth_error env index), (nth_error env' index); try contradiction; auto.
    apply same_ret. eapply weaker; eauto.
  - unfold addLocal. pose proof (same_slot _ _ _ index V) as S0.
    destruct (nth_error env index), (nth_error env' index); try contradiction;
      [destruct X,S0|destruct X]; auto.
    apply same_ret. constructor. unfold near in *; lia.
  - apply (same_bind (budget e2+k)).
    + apply (IHe1 d); auto; lia.
    + intros v w H. apply (IHe2 (budget e2+k)); [lia|constructor; auto; apply W; lia|].
      eapply weaker; [|exact X]. lia.
  - destruct X as [|xs ys H]; [constructor|].
    destruct H; [apply (IHe1 d); auto using alike_refl; lia|].
    apply (IHe2 d); [lia|constructor; auto|auto].
  - unfold consLocal. pose proof (same_slot _ _ _ index V) as S0.
    destruct (nth_error env index), (nth_error env' index); try contradiction;
      [destruct X,S0|destruct X]; auto.
    apply same_ret. apply (weaker d); auto.
Qed.

Definition prefix e n := evalIn stop [] e (Num n).
Definition representativeInput e n := Nat.min n (budget e).

Theorem representatives e n :
  same 0 (prefix e (representativeInput e n)) (prefix e n).
Proof.
  apply (symbolic e (budget e)); [lia|constructor|].
  constructor. unfold near, representativeInput. lia.
Qed.

Lemma terminal_same d s t : same d s t -> (finished s <-> finished t).
Proof. intro H. induction H; simpl; tauto. Qed.
Lemma shape_same d v w u : alike d v w -> (has u v <-> has u w).
Proof. intro H. destruct H,u; simpl; tauto. Qed.
Lemma same_contract d s t q : same d s t ->
  (complete s /\ meets q s <-> complete t /\ meets q t).
Proof.
  intro H. assert (P : size s = size t /\ (complete s <-> complete t) /\
    (safe (fst q) s <-> safe (fst q) t)).
  { induction H; simpl; try tauto. destruct IHsame as [E [C S0]].
    rewrite E, (shape_same _ _ _ (fst q) H). tauto. }
  unfold meets, good, counted. destruct P as [E [C S0]]. rewrite E, C, S0. tauto.
Qed.

(* Any work behind a consumer that discards the recursive tail does
   not count as a demanded call. This includes One on a known prefix. *)
Definition independent e := forall n, finished (prefix e n).
Fixpoint callFree e :=
  match e with
  | Self => false
  | Or a b | Then a b | LetIn a b | Cases _ a b | TupleCases _ a b =>
      callFree a && callFree b
  | One a | All a | AssertOne a => callFree a
  | _ => true
  end.

Lemma free_finished e : callFree e = true ->
  forall env x, finished (evalIn stop env e x).
Proof.
  induction e; cbn [callFree]; intros H env x; try discriminate;
    try apply andb_true_iff in H as [A B]; cbn [evalIn];
    try solve [exact I | destruct x; auto using items_finished; exact I |
       auto using append_finished, first_finished, check_finished, collect_finished].
  - eapply (bind_finished (fun _ => True)); auto.
    induction (evalIn stop env e1 x); simpl; auto.
  - destruct x as [[|n]|xs]; auto; exact I.
  - unfold lookup. destruct (nth_error env index); exact I.
  - unfold addLocal. destruct x, (nth_error env index) as [[]|]; exact I.
  - eapply (bind_finished (fun _ => True)); auto.
    induction (evalIn stop env e1 x); simpl; auto.
  - destruct x as [|[|h xs]]; auto; exact I.
  - unfold consLocal. destruct x, (nth_error env index) as [[]|]; exact I.
Qed.
Corollary free_independent e : callFree e = true -> independent e.
Proof. intros H n. apply free_finished. exact H. Qed.

Print Assumptions symbolic.
Print Assumptions representatives.
Print Assumptions free_independent.
