(* Ordered effects for an open body. The parameter [calls] is shared
   by every subexpression, including the continuation of each answer. *)
Require Import Core Erasure.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

(* Entry and Constant certify identities. PlainNum can coincide with
   either, but carries no such proof. *)
Inductive tag := Entry | Constant (k : nat) | PlainNum | PlainTuple.
Definition numeric t := match t with PlainTuple => false | _ => true end.
Definition tracks (n : nat) t v :=
  match t, v with
  | Entry, Num m => m = n
  | Constant k, Num m => m = k
  | PlainNum, Num _ | PlainTuple, Tup _ => True
  | _, _ => False
  end.

(* Unknown means that information runs out here. A consumer such as
   One can still use the prefix. Paused models an actual Cut. *)
Inductive effect :=
  | Ended | Paused | Faulted | Unknown
  | Yield (t : tag) (tail : effect).
Definition unitEffect t := Yield t Ended.
Fixpoint choice a b :=
  match a with
  | Ended => b
  | Yield t r => Yield t (choice r b)
  | _ => a
  end.
Fixpoint sequence a (k : tag -> effect) :=
  match a with
  | Yield t r => choice (k t) (sequence r k)
  | _ => a
  end.
Definition takeFirst a :=
  match a with Yield t _ => unitEffect t | _ => a end.
Definition exactlyOne a :=
  match a with
  | Yield t Ended => unitEffect t
  | Paused | Yield _ Paused => Paused
  | Unknown | Yield _ Unknown => Unknown
  | _ => Faulted
  end.
Fixpoint gather a :=
  match a with
  | Ended => unitEffect PlainTuple
  | Yield t r => if numeric t then gather r else Faulted
  | _ => a
  end.

(* Lift arithmetic on exact numbers. A numeric tag without a known
   magnitude still determines the kind, but cannot guide a size split. *)
Definition successor t :=
  match t with Constant k => Constant (S k) | _ => PlainNum end.
Definition sumTag t u :=
  match t,u with Constant k,Constant j => Constant (k+j) | _,_ => PlainNum end.

Fixpoint analyze (calls : tag -> effect) (e : expr) (ctx : list tag) (t : tag) :=
  match e with
  | Input => unitEffect t
  | Lit (Num m) => unitEffect (Constant m)
  | Lit (Tup _) => unitEffect PlainTuple
  | Fail _ => Ended
  | FilterNum => if numeric t then unitEffect t else Ended
  | Inc => if numeric t then unitEffect (successor t) else Faulted
  | Each | TupleCases _ _ _ => Unknown
  | Cases _ z p =>
      match t with
      | Constant 0 => analyze calls z ctx t
      | Constant (S k) => analyze calls p ctx (Constant k)
      | PlainTuple => Faulted
      | Entry | PlainNum => Unknown
      end
  | Or a b => choice (analyze calls a ctx t) (analyze calls b ctx t)
  | Then a b => sequence (analyze calls a ctx t) (analyze calls b ctx)
  | One a => takeFirst (analyze calls a ctx t)
  | All a => gather (analyze calls a ctx t)
  | AssertOne a => exactlyOne (analyze calls a ctx t)
  | Self => calls t
  | Var i => match nth_error ctx i with Some u => unitEffect u | None => Faulted end
  | AddVar i =>
      match nth_error ctx i with
      | Some u => if numeric t && numeric u then unitEffect (sumTag t u) else Faulted
      | None => Faulted
      end
  | LetIn a b => sequence (analyze calls a ctx t) (fun u => analyze calls b (u :: ctx) t)
  | ConsVar i =>
      match nth_error ctx i with
      | Some u => if negb (numeric t) && numeric u then unitEffect PlainTuple else Faulted
      | None => Faulted
      end
  end.

Inductive models n : effect -> trace -> Prop :=
  | mEnd : models n Ended Done
  | mPause : models n Paused Cut
  | mFault : models n Faulted Wrong
  | mUnknown s : models n Unknown s
  | mYield t r v s : tracks n t v -> models n r s -> models n (Yield t r) (Give v s).
Local Hint Constructors models : core.

Lemma choice_models n a s b r :
  models n a s -> models n b r -> models n (choice a b) (append s r).
Proof. intros A B. induction A; simpl; auto. Qed.
Lemma sequence_models n a s k h :
  models n a s -> (forall t v, tracks n t v -> models n (k t) (h v)) ->
  models n (sequence a k) (bind s h).
Proof. intros A K. induction A; simpl; auto using choice_models. Qed.
Lemma first_models n a s :
  models n a s -> models n (takeFirst a) (first s).
Proof. intro A. destruct A; simpl; unfold unitEffect, ret; auto. Qed.
Lemma exactly_models n a s :
  models n a s -> models n (exactlyOne a) (check s).
Proof. intro A. destruct A; simpl; auto. destruct A; unfold unitEffect, ret; auto. Qed.

Lemma gather_range a :
  gather a = unitEffect PlainTuple \/ gather a = Paused \/
  gather a = Faulted \/ gather a = Unknown.
Proof. induction a; simpl; auto. destruct (numeric t); auto. Qed.
Lemma gather_models n a s :
  models n a s -> models n (gather a) (collect s).
Proof.
  intro A. induction A; simpl; try solve [auto].
  - unfold unitEffect, ret. constructor; constructor.
  - destruct v as [m|xs].
    + assert (N : numeric t = true) by (destruct t; simpl in *; tauto).
      rewrite N. destruct (gather_range r) as [E|[E|[E|E]]]; rewrite E in *;
        inversion IHA; subst; simpl; auto.
      destruct v; [contradiction|]. unfold unitEffect, ret; auto.
    + destruct t; simpl in *; auto; contradiction.
Qed.

Lemma slot n ctx env i : Forall2 (tracks n) ctx env ->
  match nth_error ctx i, nth_error env i with
  | Some t, Some v => tracks n t v
  | None, None => True
  | _, _ => False
  end.
Proof.
  intro H. revert i. induction H; intros [|i]; simpl; auto; apply IHForall2.
Qed.

Definition consistent n calls call :=
  forall t v, tracks n t v -> models n (calls t) (call v).

Theorem analyze_sound n calls call : consistent n calls call ->
  forall e ctx env t v, Forall2 (tracks n) ctx env -> tracks n t v ->
  models n (analyze calls e ctx t) (evalIn call env e v).
Proof.
  intro C. induction e; intros ctx env t0 x V X; cbn [analyze evalIn];
    try solve [auto using choice_models, sequence_models, first_models,
      exactly_models, gather_models].
  - now apply mYield.
  - destruct v; apply mYield; constructor.
  - destruct t0, x; simpl in *; try contradiction; auto; now apply mYield.
  - destruct t0, x; simpl in *; try contradiction; subst; auto; apply mYield; constructor.
  - destruct t0,x; cbn [tracks] in X; try contradiction; subst; auto.
    destruct k; simpl; [apply IHe1 | apply IHe2]; auto; reflexivity.
  - unfold lookup. pose proof (slot _ _ _ index V) as S.
    destruct (nth_error ctx index), (nth_error env index); auto; try contradiction.
    now apply mYield.
  - unfold addLocal. pose proof (slot _ _ _ index V) as S.
    destruct (nth_error ctx index) as [u|], (nth_error env index) as [y|];
      try contradiction; [|destruct x; constructor].
    destruct t0,x,u,y; simpl in *; try contradiction; subst; auto; apply mYield; constructor.
  - unfold consLocal. pose proof (slot _ _ _ index V) as S.
    destruct (nth_error ctx index) as [u|], (nth_error env index) as [y|];
      try contradiction; [|destruct x; constructor].
    destruct t0,x,u,y; simpl in *; try contradiction; subst; auto; apply mYield; constructor.
Qed.

(* The experiment fixes one interface. A call on a number can yield
   at most one answer of either kind, and need not finish. *)
Definition signature := (Any, optional).
Definition legal (call : value -> trace) :=
  forall x, has Number x -> meets signature (call x).
Definition universal e :=
  forall call, legal call -> forall x, has Number x ->
    meets signature (evalIn call [] e x).

(* Six observations per key. Even after an answer, observing the end
   matters for AssertOne and for reaching the right arm of Or. *)
Inductive reply := Empty | Waiting | NumberDone | NumberCut | TupleDone | TupleCut.
Definition replies := [Empty; Waiting; NumberDone; NumberCut; TupleDone; TupleCut].
Definition observation r :=
  match r with
  | Empty => Ended | Waiting => Paused
  | NumberDone => unitEffect PlainNum | NumberCut => Yield PlainNum Paused
  | TupleDone => unitEffect PlainTuple | TupleCut => Yield PlainTuple Paused
  end.
Definition representative r :=
  match r with
  | Empty => Done | Waiting => Cut
  | NumberDone => ret (Num 0) | NumberCut => Give (Num 0) Cut
  | TupleDone => ret (Tup []) | TupleCut => Give (Tup []) Cut
  end.

Lemma cover n s : meets signature s -> exists r, models n (observation r) s.
Proof.
  destruct s as [| | |[m|xs] [| | |v rest]]; intro H;
    try solve [unfold meets, signature, good, counted, optional in H; simpl in H; intuition lia].
  - exists Empty. constructor.
  - exists Waiting. constructor.
  - exists NumberDone. apply mYield; constructor.
  - exists NumberCut. apply mYield; constructor.
  - exists TupleDone. apply mYield; constructor.
  - exists TupleCut. apply mYield; constructor.
Qed.

Lemma representative_legal r : meets signature (representative r).
Proof. destruct r; unfold meets, signature, good, counted, optional; simpl; intuition lia. Qed.
Lemma representative_models n r : models n (observation r) (representative r).
Proof. destruct r; repeat constructor. Qed.

(* A precision parameter, independent of the expression. Track the
   initial input and one chosen literal. Other keys remain unknown. *)
Section TwoKeys.
Variable anchor : nat.
Definition table entry literal t :=
  match t with
  | Entry => observation entry
  | Constant k => if k =? anchor then observation literal else Unknown
  | PlainNum | PlainTuple => Unknown
  end.
Lemma covers_table n call : legal call ->
  exists a b, consistent n (table a b) call.
Proof.
  intro L. destruct (cover n _ (L (Num n) I)) as [a A].
  destruct (cover n _ (L (Num anchor) I)) as [b B].
  exists a,b. intros t v H. destruct t,v; simpl in *; try contradiction; subst; auto.
  destruct (k =? anchor) eqn:E; [apply Nat.eqb_eq in E; now subst|constructor].
Qed.

(* Entry may coincide with the chosen literal. Every row, even one
   assigning them different replies, occurs at input S anchor. *)
Definition realize a b v :=
  match v with
  | Num k => if k =? anchor then representative b else representative a
  | Tup _ => representative a
  end.
Lemma realize_legal a b : legal (realize a b).
Proof.
  intros [k|xs] H; [|contradiction]. unfold realize.
  destruct (k =? anchor); apply representative_legal.
Qed.
Lemma realize_table a b : consistent (S anchor) (table a b) (realize a b).
Proof.
  intros t v H. destruct t,v; cbn [tracks] in H; try contradiction; subst;
    try solve [constructor].
  - unfold table, realize. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_l anchor)).
    apply representative_models.
  - unfold table, realize. destruct (k =? anchor); auto using representative_models.
Qed.
Definition within a :=
  match a with
  | Unknown | Yield _ Unknown => None
  | Ended | Paused | Yield _ Ended | Yield _ Paused => Some true
  | _ => Some false
  end.
Lemma within_spec n a s b :
  models n a s -> within a = Some b -> (b = true <-> meets signature s).
Proof.
  intros H. destruct H; try discriminate; try destruct H0;
    intro E; inversion E; subst; unfold meets, signature, good, counted, optional;
    simpl; intuition (try discriminate; lia).
Qed.

(* A concrete violation takes priority over an inconclusive row. *)
Definition combine (x y : option bool) :=
  match x,y with
  | Some false,_ | _,Some false => Some false
  | Some true,Some true => Some true
  | _,_ => None
  end.
Definition everyReply (f : reply -> option bool) :=
  fold_right (fun r acc => combine (f r) acc) (Some true) replies.

Lemma combine_true x y : combine x y = Some true <-> x = Some true /\ y = Some true.
Proof. destruct x as [[|]|],y as [[|]|]; intuition discriminate. Qed.
Lemma combine_false x y : combine x y = Some false <-> x = Some false \/ y = Some false.
Proof. destruct x as [[|]|],y as [[|]|]; intuition discriminate. Qed.
Lemma every_true f : everyReply f = Some true <-> forall r, f r = Some true.
Proof.
  unfold everyReply, replies. cbn [fold_right]. rewrite !combine_true.
  split; [intros H r; destruct r; tauto|auto 8].
Qed.
Lemma every_false f : everyReply f = Some false <-> exists r, f r = Some false.
Proof.
  unfold everyReply, replies. cbn [fold_right]. rewrite !combine_false.
  split; [intros H; repeat destruct H as [H|H]; eauto; discriminate|].
  intros [r E]. destruct r; tauto.
Qed.

Definition openCheck e :=
  everyReply (fun a => everyReply (fun b => within (analyze (table a b) e [] Entry))).

Theorem open_sound e : openCheck e = Some true -> universal e.
Proof.
  unfold openCheck. rewrite every_true. intros H call L [n|xs] X; [|contradiction].
  destruct (covers_table n _ L) as [a [b C]].
  pose proof (proj1 (every_true _) (H a) b) as E.
  exact (proj1 (within_spec _ _ _ _
    (analyze_sound _ _ _ C e [] [] Entry (Num n) (Forall2_nil _) eq_refl) E) eq_refl).
Qed.

Theorem open_counterexample e : openCheck e = Some false ->
  exists a b, legal (realize a b) /\ ~ meets signature (evalIn (realize a b) [] e (Num (S anchor))).
Proof.
  unfold openCheck. rewrite every_false. intros [a H]. apply every_false in H as [b E].
  exists a,b. split; [apply realize_legal|]. intro M.
  pose proof (proj2 (within_spec _ _ _ _
    (analyze_sound _ _ _ (realize_table a b) e [] [] Entry (Num (S anchor))
      (Forall2_nil _) eq_refl) E) M). discriminate.
Qed.

Theorem open_exact e b : openCheck e = Some b -> (b = true <-> universal e).
Proof.
  destruct b.
  - intro H. split; auto using open_sound.
  - intro H. destruct (open_counterexample _ H) as [a [b [L M]]].
    split; [discriminate|intro U; exfalso; exact (M (U _ L (Num (S anchor)) I))].
Qed.

(* Closing the recursion gives partial correctness at every depth. *)
Theorem closed_safe e : openCheck e = Some true -> forall depth, legal (run depth e).
Proof.
  intro H. induction depth.
  - intros x X. apply cut_good.
  - exact (open_sound _ H _ IHdepth).
Qed.

End TwoKeys.

(* Laws of the effect operations, including Unknown. Both projections
   below respect these equations without a fragment side condition. *)
Lemma choice_right a : choice a Ended = a.
Proof. induction a; simpl; congruence. Qed.
Lemma choice_assoc a b c : choice (choice a b) c = choice a (choice b c).
Proof. induction a; simpl; congruence. Qed.
Lemma sequence_unit a : sequence a unitEffect = a.
Proof. induction a; simpl; congruence. Qed.
Lemma sequence_choice a b k :
  sequence (choice a b) k = choice (sequence a k) (sequence b k).
Proof. induction a; simpl; auto. now rewrite IHa, choice_assoc. Qed.
Lemma sequence_assoc a k h :
  sequence (sequence a k) h = sequence a (fun t => sequence (k t) h).
Proof. induction a; simpl; auto. now rewrite sequence_choice, IHa. Qed.

Definition equivalent e f := forall calls ctx t, analyze calls e ctx t = analyze calls f ctx t.
Theorem distributes a b c : equivalent (Then (Or a b) c) (Or (Then a c) (Then b c)).
Proof. intros calls ctx t. apply sequence_choice. Qed.
Theorem units e t :
  equivalent (Then Input e) e /\ equivalent (Then e Input) e /\
  equivalent (Or e (Fail t)) e /\ equivalent (Or (Fail t) e) e.
Proof.
  unfold equivalent. simpl. repeat split; intros; auto using choice_right, sequence_unit.
Qed.

Lemma every_ext f g : (forall r, f r = g r) -> everyReply f = everyReply g.
Proof.
  intro H. unfold everyReply. induction replies; simpl; auto. now rewrite H, IHl.
Qed.
Theorem open_congruent k e f : equivalent e f -> openCheck k e = openCheck k f.
Proof.
  intro E. unfold openCheck. apply every_ext. intro a. apply every_ext. intro b.
  now rewrite E.
Qed.

(* Changing the selected key can gain or lose a decision. It cannot
   turn a definite acceptance into a definite rejection. *)
Theorem key_agreement k j e b c :
  openCheck k e = Some b -> openCheck j e = Some c -> b = c.
Proof.
  intros K J. pose proof (open_exact _ _ _ K). pose proof (open_exact _ _ _ J).
  destruct b,c; intuition discriminate.
Qed.

Print Assumptions key_agreement.
Print Assumptions analyze_sound.
Print Assumptions open_exact.
Print Assumptions open_counterexample.
Print Assumptions closed_safe.
Print Assumptions open_congruent.
Print Assumptions distributes.
Print Assumptions units.
