(* A first-order, ordered search calculus. Coq 8.16.1, standard library only. *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Inductive value := Num (n : nat) | Tup (xs : list nat).
Inductive shape := Number | Tuple | Any.
Definition has (t : shape) (v : value) : Prop :=
  match t, v with
  | Number, Num _ | Tuple, Tup _ | Any, _ => True
  | _, _ => False
  end.

(* An observation can stop at a recursive call before search is exhausted.
   Wrong is observable even if subsequent work would fail. *)
Inductive trace := Done | Cut | Wrong | Give (v : value) (rest : trace).
Definition ret v := Give v Done.

Fixpoint append (s t : trace) : trace :=
  match s with
  | Done => t
  | Give v r => Give v (append r t)
  | other => other
  end.
Fixpoint bind (s : trace) (k : value -> trace) : trace :=
  match s with
  | Give v r => append (k v) (bind r k)
  | other => other
  end.
Definition first s := match s with Give v _ => ret v | other => other end.
Definition check s :=
  match s with
  | Give v Done => ret v
  | Cut | Give _ Cut => Cut
  | _ => Wrong
  end.
Fixpoint items (xs : list nat) : trace :=
  match xs with [] => Done | x :: rest => Give (Num x) (items rest) end.

(* Collect demands the entire search, in order, including duplicates. *)
Fixpoint collect s :=
  match s with
  | Done => ret (Tup [])
  | Give (Num n) r =>
      match collect r with
      | Give (Tup ns) _ => ret (Tup (n :: ns))
      | Cut => Cut
      | _ => Wrong
      end
  | Cut => Cut
  | _ => Wrong
  end.

Record bounds := B { lo : nat; hi : option nat }.
Definition zero := B 0 (Some 0).
Definition single := B 1 (Some 1).
Definition optional := B 0 (Some 1).
Definition many := B 0 None.
Definition lift2 (f : nat -> nat -> nat) a b :=
  match a, b with Some x, Some y => Some (f x y) | _, _ => None end.
Definition plus a b := B (lo a + lo b) (lift2 Nat.add (hi a) (hi b)).
(* No inputs or no outputs per input force zero, even when the other
   operand is unbounded. *)
Definition upperProduct a b :=
  match a, b with
  | Some n, Some m => Some (n * m)
  | Some 0, None | None, Some 0 => Some 0
  | _, _ => None
  end.
Definition times a b := B (lo a * lo b) (upperProduct (hi a) (hi b)).
Definition take1 a :=
  B (Nat.min 1 (lo a)) (match hi a with Some 0 => Some 0 | _ => Some 1 end).

Fixpoint safe t s : Prop :=
  match s with
  | Wrong => False
  | Give v r => has t v /\ safe t r
  | _ => True
  end.
Fixpoint size s := match s with Give _ r => S (size r) | _ => 0 end.
Fixpoint complete s : Prop :=
  match s with Done => True | Give _ r => complete r | _ => False end.
Definition capped h n := match h with Some m => n <= m | None => True end.
(* Shared by both analyses. Shape checking uses has as the predicate
   on answers. Size checking uses a relation to the invocation's rank. *)
Fixpoint answers (P : value -> Prop) s : Prop :=
  match s with Give v r => P v /\ answers P r | _ => True end.

Definition counted b s :=
  (complete s -> lo b <= size s) /\ capped (hi b) (size s).

Definition good t b s := safe t s /\ counted b s.

Lemma ret_good t v : has t v -> good t single (ret v).
Proof. unfold good, counted, ret; simpl; intuition. Qed.
Lemma cut_good t b : good t b Cut.
Proof. unfold good, counted; simpl; destruct (hi b); simpl; intuition. Qed.

Lemma append_size s t :
  (complete (append s t) -> complete s /\ complete t /\ size (append s t) = size s + size t)
  /\ size (append s t) <= size s + size t.
Proof. induction s; simpl; intuition lia. Qed.
Lemma append_count a b s t :
  counted a s -> counted b t -> counted (plus a b) (append s t).
Proof.
  intros [L U] [M V]. destruct (append_size s t) as [C P].
  unfold counted, plus. simpl. split.
  - intro F. destruct (C F) as [X [Y E]]. specialize (L X). specialize (M Y). lia.
  - destruct (hi a), (hi b); simpl in *; auto; lia.
Qed.

Lemma bind_count (P : value -> Prop) a b s k :
  answers P s -> counted a s ->
  (forall v, P v -> counted b (k v)) -> counted (times a b) (bind s k).
Proof.
  intros A [L U] K.
  assert (H : (complete (bind s k) -> complete s /\ size s * lo b <= size (bind s k)) /\
    (forall m, hi b = Some m -> size (bind s k) <= size s * m)).
  { clear L U. induction s; simpl in *; try solve [intuition lia].
    destruct A as [V R]. destruct (K v V) as [G J].
    destruct (IHs R) as [D E]. destruct (append_size (k v) (bind s k)) as [Y Z].
    split.
    - intro C. destruct (Y C) as [C1 [C2 EQ]].
      destruct (D C2). specialize (G C1). split; [assumption|lia].
    - intros m M. specialize (E m M). rewrite M in J. simpl in J. lia. }
  destruct H as [G J]. unfold counted, times; simpl. split.
  - intro C. destruct (G C) as [D E]. specialize (L D). nia.
  - destruct (hi a) as [n|], (hi b) as [m|]; simpl in *; try exact I.
    + specialize (J m eq_refl). destruct n; simpl in *; nia.
    + destruct n; [|exact I]. simpl in U. destruct s; simpl in *; intuition lia.
    + destruct m; [|exact I]. specialize (J 0 eq_refl). simpl. nia.
Qed.

Lemma first_count b s : counted b s -> counted (take1 b) (first s).
Proof.
  destruct s; unfold counted, take1; destruct (lo b), (hi b) as [[|m]|]; simpl; intuition lia.
Qed.

Lemma append_safe t s r :
  safe t s -> safe t r -> safe t (append s r).
Proof. induction s; simpl; intuition. Qed.

Lemma plus_good t a b s r :
  good t a s -> good t b r -> good t (plus a b) (append s r).
Proof.
  intros [P C] [Q D]. split; [now apply append_safe|now apply append_count].
Qed.

Lemma times_good_on (P : value -> Prop) t u a b s k :
  good t a s -> answers P s ->
  (forall v, has t v -> P v -> good u b (k v)) ->
  good u (times a b) (bind s k).
Proof.
  intros [S C] A K. split.
  - clear C. induction s; simpl in *; try tauto.
    destruct S as [V R], A as [F G]. apply append_safe; [exact (proj1 (K v V F))|auto].
  - eapply (bind_count (fun v => has t v /\ P v)); [|exact C|].
    + clear C. induction s; simpl in *; intuition.
    + intros v [H Y]. exact (proj2 (K v H Y)).
Qed.

Lemma times_good t u a b s k :
  good t a s -> (forall v, has t v -> good u b (k v)) ->
  good u (times a b) (bind s k).
Proof.
  intros G K. eapply (times_good_on (fun _ => True)); [exact G| |auto].
  clear G. induction s; simpl; auto.
Qed.

Lemma first_good t b s : good t b s -> good t (take1 b) (first s).
Proof.
  intros [H C]. split; [destruct s; simpl in *; intuition|now apply first_count].
Qed.

Lemma check_good t s : good t single s -> good t single (check s).
Proof.
  destruct s; unfold good, counted, single; simpl; try solve [intuition lia].
  destruct s; simpl; intuition lia.
Qed.

Lemma items_good xs : good Number many (items xs).
Proof. induction xs; unfold good, counted, many in *; simpl in *; intuition. Qed.

Lemma collect_result s : safe Number s ->
  collect s = Cut \/ exists ns, collect s = ret (Tup ns).
Proof.
  induction s; simpl; intro H.
  - right. exists []; reflexivity.
  - left. reflexivity.
  - contradiction.
  - destruct H as [V R]. destruct v; try contradiction.
    destruct (IHs R) as [C | [ns C]]; rewrite C.
    + left. reflexivity.
    + right. exists (n :: ns). reflexivity.
Qed.

Lemma collect_good s : safe Number s -> good Tuple single (collect s).
Proof.
  intro H. destruct (collect_result s H) as [E | [ns E]]; rewrite E.
  - apply cut_good.
  - apply ret_good. exact I.
Qed.

(* Subsumption is inclusion of both value sets and count intervals. *)
Definition subtype a b :=
  match a, b with
  | _, Any | Number, Number | Tuple, Tuple => true
  | _, _ => false
  end.
Definition join t u :=
  match t, u with
  | Number, Number => Number
  | Tuple, Tuple => Tuple
  | _, _ => Any
  end.
Definition subcount a b :=
  (lo b <=? lo a) &&
  match hi a, hi b with
  | _, None => true
  | Some x, Some y => x <=? y
  | None, Some _ => false
  end.
Definition spec := (shape * bounds)%type.
Definition fits (p q : spec) := subtype (fst p) (fst q) && subcount (snd p) (snd q).
Lemma sub_has t u v : subtype t u = true -> has t v -> has u v.
Proof. destruct t,u,v; simpl; intuition discriminate. Qed.
Lemma widen t u a b s :
  fits (t,a) (u,b) = true -> good t a s -> good u b s.
Proof.
  unfold fits, subcount; simpl. rewrite !Bool.andb_true_iff, Nat.leb_le.
  intros [T [L U]] [H [G J]]. unfold good. split.
  - clear G J. induction s; simpl in *; try tauto.
    split; [apply (sub_has _ _ _ T)|]; intuition.
  - split; [intro C; specialize (G C); lia|].
    destruct (hi a), (hi b); simpl in *; try discriminate; try exact I.
    apply Nat.leb_le in U. lia.
Qed.

(* An expression consumes one value and produces zero or more values.
   Cases sends zero to the first arm and the predecessor to the second.
   TupleCases sends [] to the first arm. In the second arm the
   input is the tail and local 0 is the numeric head.
   The signatures on Fail, Cases and TupleCases are static annotations. *)
Inductive expr :=
  | Input | Lit (v : value) | Fail (t : shape)
  | FilterNum | Inc | Each
  | Or (a b : expr) | Then (a b : expr)
  | One (a : expr) | All (a : expr) | AssertOne (a : expr)
  | Cases (q : spec) (z p : expr)
  | Self
  | Var (index : nat) | AddVar (index : nat)
  | LetIn (rhs body : expr)
  | TupleCases (q : spec) (empty nonempty : expr)
  | ConsVar (index : nat).

(* Index 0 names the nearest binder. A binding belongs to one answer
   and one lexical scope. Self starts a fresh invocation. *)
Definition lookup (env : list value) i :=
  match nth_error env i with Some v => ret v | None => Wrong end.
Definition addLocal (env : list value) i x :=
  match x, nth_error env i with
  | Num n, Some (Num m) => ret (Num (n + m))
  | _, _ => Wrong
  end.

Definition consLocal (env : list value) i x :=
  match x, nth_error env i with
  | Tup xs, Some (Num n) => ret (Tup (n :: xs))
  | _, _ => Wrong
  end.

Fixpoint evalIn (call : value -> trace) (env : list value) e x : trace :=
  match e with
  | Input => ret x
  | Lit v => ret v
  | Fail _ => Done
  | FilterNum => match x with Num _ => ret x | _ => Done end
  | Inc => match x with Num n => ret (Num (S n)) | _ => Wrong end
  | Each => match x with Tup xs => items xs | _ => Wrong end
  | Or a b => append (evalIn call env a x) (evalIn call env b x)
  | Then a b => bind (evalIn call env a x) (evalIn call env b)
  | One a => first (evalIn call env a x)
  | All a => collect (evalIn call env a x)
  | AssertOne a => check (evalIn call env a x)
  | Cases _ z p =>
      match x with
      | Num 0 => evalIn call env z x
      | Num (S n) => evalIn call env p (Num n)
      | _ => Wrong
      end
  | Self => call x
  | Var i => lookup env i
  | AddVar i => addLocal env i x
  | LetIn a b => bind (evalIn call env a x) (fun v => evalIn call (v :: env) b x)
  | TupleCases _ z p =>
      match x with
      | Tup [] => evalIn call env z x
      | Tup (h :: tail) => evalIn call (Num h :: env) p (Tup tail)
      | Num _ => Wrong
      end
  | ConsVar i => consLocal env i x
  end.
Definition eval call := evalIn call [].

(* Fuel bounds recursive unfolding depth only. Self starts again with
   the same fixed arguments, never with the caller's local bindings. *)
Fixpoint runIn (fixed : list value) fuel body : value -> trace :=
  match fuel with
  | 0 => fun _ => Cut
  | S n => evalIn (runIn fixed n body) fixed body
  end.
Definition run := runIn [].

Section Checker.
Variable domain : shape.
Variable declared : spec.

(* One set of shape and interval rules for both traversals. Each child
   receives its own lexical context and input shape. The indexed traversal
   additionally intersects its result with a rank-dependent bound. *)
Definition child := list shape -> shape -> option spec.
Definition noChild : child := fun _ _ => None.
Definition inferNode (ctx : list shape) e t (leftChild rightChild : child) : option spec :=
  match e with
  | Input => Some (t, single)
  | Lit v => Some (match v with Num _ => Number | Tup _ => Tuple end, single)
  | Fail u => Some (u, zero)
  | FilterNum =>
      Some (Number, match t with Number => single | Tuple => zero | Any => optional end)
  | Inc => if subtype t Number then Some (Number, single) else None
  | Each => if subtype t Tuple then Some (Number, many) else None
  | Or a b =>
      match leftChild ctx t, rightChild ctx t with
      | Some (u,c), Some (v,d) =>
          Some (join u v, plus c d)
      | _, _ => None
      end
  | Then a b =>
      match leftChild ctx t with
      | Some (u,c) =>
          match rightChild ctx u with
          | Some (v,d) => Some (v, times c d)
          | None => None
          end
      | None => None
      end
  | One a =>
      match leftChild ctx t with
      | Some (u,c) => Some (u, take1 c)
      | None => None
      end
  | All a =>
      match leftChild ctx t with
      | Some (Number,_) => Some (Tuple,single)
      | _ => None
      end
  | AssertOne a =>
      match leftChild ctx t with
      | Some (u,c) => if subcount c single then Some (u,single) else None
      | None => None
      end
  | Cases q z p =>
      match leftChild ctx Number, rightChild ctx Number with
      | Some a, Some b =>
          if subtype t Number && fits a q && fits b q then Some q else None
      | _, _ => None
      end
  | Self => if subtype t domain then Some declared else None
  | Var i =>
      match nth_error ctx i with Some u => Some (u,single) | None => None end
  | AddVar i =>
      match t, nth_error ctx i with
      | Number, Some Number => Some (Number,single)
      | _, _ => None
      end
  | LetIn a b =>
      match leftChild ctx t with
      | Some (u,c) =>
          match rightChild (u :: ctx) t with
          | Some (v,d) => Some (v, times c d)
          | None => None
          end
      | None => None
      end
  | TupleCases q z p =>
      match leftChild ctx Tuple, rightChild (Number :: ctx) Tuple with
      | Some a, Some b =>
          if subtype t Tuple && fits a q && fits b q then Some q else None
      | _, _ => None
      end
  | ConsVar i =>
      match t, nth_error ctx i with
      | Tuple, Some Number => Some (Tuple,single)
      | _, _ => None
      end
  end.

Fixpoint inferIn (ctx : list shape) e t : option spec :=
  match e with
  | Or a b | Then a b | LetIn a b | Cases _ a b | TupleCases _ a b =>
      inferNode ctx e t (fun c => inferIn c a) (fun c => inferIn c b)
  | One a | All a | AssertOne a =>
      inferNode ctx e t (fun c => inferIn c a) noChild
  | _ => inferNode ctx e t noChild noChild
  end.

Definition infer := inferIn [].
Definition valid (q : spec) :=
  match hi (snd q) with Some h => lo (snd q) <=? h | None => true end.
Fixpoint wellFormed e :=
  match e with
  | Cases q z p | TupleCases q z p => valid q && wellFormed z && wellFormed p
  | Or a b | Then a b | LetIn a b => wellFormed a && wellFormed b
  | One a | All a | AssertOne a => wellFormed a
  | _ => true
  end.
Definition acceptsIn ctx body :=
  valid declared && wellFormed body &&
  match inferIn ctx body domain with Some p => fits p declared | None => false end.
Definition accepts := acceptsIn [].
Definition meets (q : spec) s := good (fst q) (snd q) s.

Lemma widen_shape t u b s :
  subtype t u = true -> good t b s -> good u b s.
Proof.
  intro H. apply widen. unfold fits, subcount. simpl. rewrite H.
  destruct (hi b); simpl; rewrite !Nat.leb_refl; reflexivity.
Qed.

Lemma lookup_has ctx env : Forall2 has ctx env ->
  forall i u, nth_error ctx i = Some u ->
  exists v, nth_error env i = Some v /\ has u v.
Proof.
  induction 1; intros [|i] u E; simpl in *; try discriminate.
  - inversion E; subst. eauto.
  - eauto.
Qed.

Lemma infer_sound call
  (calls : forall x, has domain x -> meets declared (call x)) :
  forall e ctx env t u c x, Forall2 has ctx env ->
    inferIn ctx e t = Some (u,c) -> has t x -> good u c (evalIn call env e x).
Proof.
  induction e; intros ctx env t0 u c x Valid I H; simpl in *.
  - inversion I; subst. apply ret_good; exact H.
  - inversion I; subst. apply ret_good. destruct v; exact Logic.I.
  - inversion I; subst. unfold good, counted, zero; simpl; intuition.
  - inversion I; subst. destruct t0,x; unfold good, counted, optional, single, zero; simpl in *; intuition.
  - destruct t0,x; inversion I; subst; simpl in *; try contradiction.
    apply ret_good. exact Logic.I.
  - destruct t0,x; inversion I; subst; simpl in *; try contradiction.
    apply items_good.
  - destruct (inferIn ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn ctx e2 t0) as [[w b]|] eqn:D; try discriminate.
    inversion I; subst. apply plus_good.
    + apply (widen_shape v); [destruct v,w; reflexivity|eapply IHe1; eauto].
    + apply (widen_shape w); [destruct v,w; reflexivity|eapply IHe2; eauto].
  - destruct (inferIn ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn ctx e2 v) as [[w b]|] eqn:D; inversion I; subst.
    eapply times_good; [eapply IHe1; eauto|]. intros y Y. eapply IHe2; eauto.
  - destruct (inferIn ctx e t0) as [[v a]|] eqn:A; inversion I; subst.
    apply first_good. eapply IHe; eauto.
  - destruct (inferIn ctx e t0) as [[[| |] a]|] eqn:A; inversion I; subst.
    apply collect_good. exact (proj1 (IHe _ _ _ _ _ _ Valid A H)).
  - destruct (inferIn ctx e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single) eqn:S; inversion I; subst.
    apply check_good. apply (widen u u a single); [|eapply IHe; eauto].
    unfold fits; simpl. rewrite S. destruct u; reflexivity.
  - destruct (inferIn ctx e1 Number) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn ctx e2 Number) as [[w b]|] eqn:D; try discriminate.
    destruct (subtype t0 Number && fits (v,a) q && fits (w,b) q)%bool eqn:B0;
      inversion I; subst.
    rewrite !Bool.andb_true_iff in B0. destruct B0 as [[T F] G].
    pose proof (sub_has _ _ _ T H) as N.
    destruct x as [[|n]|]; try contradiction.
    + eapply widen; [exact F|]. eapply IHe1; eauto.
    + eapply widen; [exact G|]. eapply IHe2; [exact Valid|exact D|exact Logic.I].
  - destruct (subtype t0 domain) eqn:T; try discriminate.
    injection I as E. specialize (calls x (sub_has _ _ _ T H)).
    rewrite E in calls. exact calls.
  - destruct (nth_error ctx index) as [w|] eqn:E; inversion I; subst.
    destruct (lookup_has _ _ Valid index _ E) as [y [Y T]].
    unfold lookup. rewrite Y. apply ret_good. exact T.
  - destruct t0; try discriminate.
    destruct (nth_error ctx index) as [[| |]|] eqn:E; inversion I; subst.
    destruct (lookup_has _ _ Valid index _ E) as [y [Y T]].
    unfold addLocal. rewrite Y. destruct x,y; try contradiction.
    apply ret_good. exact Logic.I.
  - destruct (inferIn ctx e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn (v :: ctx) e2 t0) as [[w b]|] eqn:D; inversion I; subst.
    eapply times_good; [eapply IHe1; eauto|]. intros y Y.
    eapply IHe2; [|exact D|exact H]. constructor; assumption.
  - destruct (inferIn ctx e1 Tuple) as [[v a]|] eqn:A; try discriminate.
    destruct (inferIn (Number :: ctx) e2 Tuple) as [[w b]|] eqn:D; try discriminate.
    destruct (subtype t0 Tuple && fits (v,a) q && fits (w,b) q) eqn:B0;
      inversion I; subst.
    rewrite !andb_true_iff in B0. destruct B0 as [[T F] G].
    pose proof (sub_has _ _ _ T H) as N.
    destruct x as [|[|h tail]]; try contradiction.
    + eapply widen; [exact F|]. eapply IHe1; eauto.
    + eapply widen; [exact G|]. eapply IHe2; [|exact D|exact Logic.I].
      constructor; [exact Logic.I|exact Valid].
  - destruct t0; try discriminate.
    destruct (nth_error ctx index) as [[| |]|] eqn:E; inversion I; subst.
    destruct (lookup_has _ _ Valid index _ E) as [y [Y T]].
    unfold consLocal. rewrite Y. destruct x,y; try contradiction.
    apply ret_good. exact Logic.I.
Qed.

Theorem soundIn ctx fixed body : Forall2 has ctx fixed -> acceptsIn ctx body = true ->
  forall fuel x, has domain x -> meets declared (runIn fixed fuel body x).
Proof.
  intros V A. induction fuel; intros x H; simpl.
  - apply cut_good.
  - unfold acceptsIn in A. apply andb_true_iff in A as [_ A].
    destruct (inferIn ctx body domain) as [[u c]|] eqn:E; try discriminate.
    unfold meets. apply (widen u (fst declared) c (snd declared)).
    + destruct declared; exact A.
    + eapply infer_sound; eauto.
Qed.

Theorem sound body : accepts body = true ->
  forall fuel x, has domain x -> meets declared (run fuel body x).
Proof. apply (soundIn [] [] body). constructor. Qed.
End Checker.
Print Assumptions sound.

(* Increasing fuel only fills a Cut. In particular it cannot erase a
   Wrong, retract an answer or change an exhausted result. *)
Inductive extendsTrace : trace -> trace -> Prop :=
  | fill t : extendsTrace Cut t
  | exhausted : extendsTrace Done Done
  | fault : extendsTrace Wrong Wrong
  | more v s t : extendsTrace s t -> extendsTrace (Give v s) (Give v t).
Local Hint Constructors extendsTrace : core.

Lemma stable s : extendsTrace s s.
Proof. induction s; auto. Qed.

Lemma append_mono s t r q :
  extendsTrace s t -> extendsTrace r q -> extendsTrace (append s r) (append t q).
Proof. intros H K. induction H; simpl; auto. Qed.

Lemma bind_mono s t k h :
  extendsTrace s t -> (forall v, extendsTrace (k v) (h v)) ->
  extendsTrace (bind s k) (bind t h).
Proof. intros H K. induction H; simpl; auto using append_mono. Qed.

Lemma check_mono s t :
  extendsTrace s t -> extendsTrace (check s) (check t).
Proof.
  intro H. destruct H; simpl; auto.
  destruct H; simpl; auto using stable.
Qed.

Lemma collect_mono s t :
  extendsTrace s t -> extendsTrace (collect s) (collect t).
Proof.
  intro H. induction H; simpl; auto using stable.
  destruct v; auto. inversion IHextendsTrace; subst; simpl; auto.
  destruct v; auto using stable.
Qed.

Lemma eval_mono e f g : (forall x, extendsTrace (f x) (g x)) ->
  forall env x, extendsTrace (evalIn f env e x) (evalIn g env e x).
Proof.
  intro H. induction e; intros env x; simpl; auto using stable, append_mono,
    bind_mono, check_mono, collect_mono.
  - specialize (IHe env x). inversion IHe; subst; simpl; auto using stable.
  - destruct x as [[|n]|]; auto.
  - destruct x as [|[|h tail]]; auto.
Qed.

Theorem more_fuelIn fixed body n x :
  extendsTrace (runIn fixed n body x) (runIn fixed (S n) body x).
Proof.
  revert x. induction n; intro x; simpl; auto.
  apply eval_mono. exact IHn.
Qed.

Theorem more_fuel body n x :
  extendsTrace (run n body x) (run (S n) body x).
Proof. apply more_fuelIn. Qed.
Print Assumptions more_fuel.

Module Examples.

(* A filter rejects a tuple. Turning it into a checked call on Any
   needs a proof that the filter yields exactly one answer. *)
Example filter_ok : accepts Any (Number, optional) FilterNum = true.
Proof. reflexivity. Qed.
Example assertion_ok : accepts Number (Number, single) (AssertOne FilterNum) = true.
Proof. reflexivity. Qed.
Example fallback_ok :
  accepts Any (Number, single) (One (Or FilterNum (Lit (Num 0)))) = true.
Proof. reflexivity. Qed.
Example fallback_run :
  run 1 (One (Or FilterNum (Lit (Num 0)))) (Tup []) = ret (Num 0).
Proof. reflexivity. Qed.

Definition buried := Then (AssertOne FilterNum) (Fail Number).
Example buried_rejected : accepts Any (Number, zero) buried = false.
Proof. reflexivity. Qed.
Example buried_run : run 1 buried (Tup []) = Wrong.
Proof. reflexivity. Qed.
Example invalid_operand : run 1 (Then Inc (Fail Number)) (Tup []) = Wrong.
Proof. reflexivity. Qed.

(* A lack of precision. We check even the arm that One never demands. *)
Definition unused := One (Or (Lit (Num 3)) buried).
Example unused_safe x : run 1 unused x = ret (Num 3).
Proof. reflexivity. Qed.
Example unused_rejected : accepts Any (Number, single) unused = false.
Proof. reflexivity. Qed.

(* Arbitrary tuple length, ordered enumeration and duplicate answers. *)
Definition incrementAll := All (Then Each Inc).
Example map_ok : accepts Tuple (Tuple, single) incrementAll = true.
Proof. reflexivity. Qed.
Example map_exact xs : run 1 incrementAll (Tup xs) = ret (Tup (map S xs)).
Proof.
  change (collect (bind (items xs) (eval (fun _ => Cut) Inc)) = ret (Tup (map S xs))).
  induction xs; [reflexivity|]. simpl in *. rewrite IHxs. reflexivity.
Qed.
Example duplicates :
  run 1 (All (Then Each (Or Input Input))) (Tup [3;7]) = ret (Tup [3;3;7;7]).
Proof. reflexivity. Qed.

(* The checker assumes the declared contract at Self, then verifies its
   preservation through the body. No decreasing argument is required. *)
Definition countUp := Cases (Number,single) (Lit (Num 0)) (Then Self Inc).
Example count_ok : accepts Number (Number,single) countUp = true.
Proof. reflexivity. Qed.
Example count_exact n : run (S n) countUp (Num n) = ret (Num n).
Proof.
  induction n; [reflexivity|].
  change (bind (run (S n) countUp (Num n)) (eval (run (S n) countUp) Inc) = ret (Num (S n))).
  rewrite IHn. reflexivity.
Qed.

Example loop_ok : accepts Number (Number,single) Self = true.
Proof. reflexivity. Qed.
Example loop_cut n x : run n Self x = Cut.
Proof. induction n; simpl; auto. Qed.

(* A productive infinite search needs an unbounded upper count. *)
Definition repeatInput := Or Input Self.
Example repeat_ok : accepts Number (Number,many) repeatInput = true.
Proof. reflexivity. Qed.
Example repeat_rejected : accepts Number (Number,single) repeatInput = false.
Proof. reflexivity. Qed.
Example repeat_prefix x : run 2 repeatInput x = Give x (Give x Cut).
Proof. reflexivity. Qed.
End Examples.
