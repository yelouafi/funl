(* Ordered search under one symbolic implementation of Self.
   The input and numbers returned by calls can themselves be call keys. *)
Require Import Core Relational.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Inductive key :=
  | Initial | Literal (n : nat)
  | Next (x : key) | Previous (x : key) | Sum (x y : key)
  | PayloadAt (position : nat) (argument : key).
Definition Payload := PayloadAt 0.
Inductive item := Scalar (k : key) | OpaqueTuple.

Definition increment k :=
  match k with Literal n => Literal (S n) | _ => Next k end.
Definition addition k j :=
  match k,j with
  | Literal n, Literal m => Literal (n+m)
  | Literal 0, _ => j
  | _, Literal 0 => k
  | _, _ => Sum k j
  end.

(* A path retains order, duplicates and the reason observation stopped.
   Hole is lack of information. Pause is an actual unfolding cutoff. *)
Inductive path := End | Pause | Fault | Hole | Emit (v : item) (tail : path).
Definition singleton v := Emit v End.
Fixpoint concatPath p q :=
  match p with
  | End => q
  | Emit v t => Emit v (concatPath t q)
  | _ => p
  end.
Fixpoint bindPath p (k : item -> path) :=
  match p with
  | Emit v t => concatPath (k v) (bindPath t k)
  | _ => p
  end.
Definition firstPath p := match p with Emit v _ => singleton v | _ => p end.
Definition checkPath p :=
  match p with
  | Emit v End => singleton v
  | Pause | Emit _ Pause => Pause
  | Hole | Emit _ Hole => Hole
  | _ => Fault
  end.
Fixpoint collectPath p :=
  match p with
  | End => singleton OpaqueTuple
  | Emit (Scalar _) r => collectPath r
  | Emit OpaqueTuple _ => Fault
  | _ => p
  end.

(* One world fixes all answers, including tests on unknown numbers.
   Separate bits allow six replies without assuming that an answer
   implies exhaustion. An unanswered call never needs the kind bit. *)
Inductive test := Zero | AnswersAt (i : nat) | TupleAt (i : nat) | Pauses.
Definition Answers := AnswersAt 0.
Definition IsTuple := TupleAt 0.

(* Positions distinguish successive answers from one application.
   Repeated applications share each position and the end marker. *)
Fixpoint suffix i s :=
  match i with
  | 0 => s
  | S j => match s with Give _ t => suffix j t | _ => s end
  end.
Fixpoint endsCut s :=
  match s with Give _ r => endsCut r | Cut => true | _ => false end.
Definition question := (test * key)%type.
Definition world := question -> bool.
Inductive plan := Leaf (p : path) | Ask (q : question) (child : bool -> plan).
Fixpoint view (w : world) a :=
  match a with
  | Leaf p => p
  | Ask q f => view w (f (w q))
  end.
Fixpoint follow a (f : path -> plan) :=
  match a with
  | Leaf p => f p
  | Ask q g => Ask q (fun b => follow (g b) f)
  end.
Lemma view_follow w a f : view w (follow a f) = view w (f (view w a)).
Proof. induction a; simpl; auto. Qed.
Definition liftPath f a := follow a (fun p => Leaf (f p)).
(* A cutoff, a fault or a hole blocks the rest of an ordered choice. *)
Fixpoint exhausted p :=
  match p with End => true | Emit _ t => exhausted t | _ => false end.
Definition alternatives a b :=
  follow a (fun p => if exhausted p then liftPath (concatPath p) b else Leaf p).
Fixpoint continuePath p (k : item -> plan) :=
  match p with
  | Emit v t => alternatives (k v) (continuePath t k)
  | _ => Leaf p
  end.
Definition pipe a k := follow a (fun p => continuePath p k).

Lemma view_lift w f a : view w (liftPath f a) = f (view w a).
Proof. unfold liftPath. now rewrite view_follow. Qed.
Lemma view_alt w a b :
  view w (alternatives a b) = concatPath (view w a) (view w b).
Proof.
  unfold alternatives. rewrite view_follow.
  destruct (exhausted (view w a)) eqn:E; [apply view_lift|].
  cbn [view]. revert E. induction (view w a); simpl; try discriminate; auto.
  intro H. now rewrite (IHp H) at 1.
Qed.
Lemma view_pipe w a k :
  view w (pipe a k) = bindPath (view w a) (fun v => view w (k v)).
Proof.
  unfold pipe. rewrite view_follow. induction (view w a); try reflexivity.
  cbn [continuePath bindPath]. now rewrite view_alt, IHp.
Qed.

Definition readCall k :=
  Ask (Pauses,k) (fun paused =>
    let t := if paused then Pause else End in
    Ask (Answers,k) (fun yes =>
      if yes then Ask (IsTuple,k) (fun tup =>
        Leaf (Emit (if tup then OpaqueTuple else Scalar (Payload k)) t))
      else Leaf t)).

(* Successor and constant tests reduce without consulting the world.
   The zero arm retains its key, including any earlier observations. *)
Definition splitKey k (z : plan) (p : key -> plan) :=
  match k with
  | Literal 0 => z
  | Literal (S n) => p (Literal n)
  | Next j => p j
  | _ => Ask (Zero,k) (fun b => if b then z else p (Previous k))
  end.

(* Rebuild a number from its zero/successor decomposition before
   indexing Self. Thus a zero seen through a test and a literal zero
   agree, as do a positive key and its reconstructed successor. *)
Definition lookupCall k :=
  splitKey k (readCall (Literal 0)) (fun j => readCall (increment j)).

Section Compiler.
Variable read : key -> plan.
Fixpoint compileWith (e : expr) (env : list item) (x : item) : plan :=
  match e with
  | Input => Leaf (singleton x)
  | Lit (Num n) => Leaf (singleton (Scalar (Literal n)))
  | Lit (Tup _) => Leaf (singleton OpaqueTuple)
  | Fail _ => Leaf End
  | FilterNum => Leaf (match x with Scalar _ => singleton x | _ => End end)
  | Inc => Leaf (match x with Scalar k => singleton (Scalar (increment k)) | _ => Fault end)
  | Each | TupleCases _ _ _ => Leaf (match x with Scalar _ => Fault | _ => Hole end)
  | Or a b => alternatives (compileWith a env x) (compileWith b env x)
  | Then a b => pipe (compileWith a env x) (compileWith b env)
  | One a => liftPath firstPath (compileWith a env x)
  | All a => liftPath collectPath (compileWith a env x)
  | AssertOne a => liftPath checkPath (compileWith a env x)
  | Cases _ z p =>
      match x with
      | Scalar k => splitKey k (compileWith z env x) (fun j => compileWith p env (Scalar j))
      | OpaqueTuple => Leaf Fault
      end
  | Self => match x with Scalar k => read k | _ => Leaf Hole end
  | Var i => Leaf (match nth_error env i with Some v => singleton v | _ => Fault end)
  | AddVar i =>
      Leaf (match x,nth_error env i with
            | Scalar k,Some (Scalar j) => singleton (Scalar (addition k j))
            | _,_ => Fault end)
  | LetIn a b => pipe (compileWith a env x) (fun v => compileWith b (v::env) x)
  | ConsVar i =>
      Leaf (match x,nth_error env i with
            | OpaqueTuple,Some (Scalar _) => singleton OpaqueTuple
            | _,_ => Fault end)
  end.

End Compiler.
Definition compile := compileWith lookupCall.

(* Interpret keys under a concrete input and a single concrete call.
   Payload is observed only for a call that gave a number. *)
Section Interpretation.
Variable n : nat.
Variable call : value -> trace.
Fixpoint denote k :=
  match k with
  | Initial => n
  | Literal j => j
  | Next j => S (denote j)
  | Previous j => Nat.pred (denote j)
  | Sum i j => denote i + denote j
  | PayloadAt i j =>
      match suffix i (call (Num (denote j))) with Give (Num m) _ => m | _ => 0 end
  end.
Definition concrete : world := fun '(t,k) =>
  let m := denote k in
  match t with
  | Zero => m =? 0
  | AnswersAt i => match suffix i (call (Num m)) with Give _ _ => true | _ => false end
  | TupleAt i => match suffix i (call (Num m)) with Give (Tup _) _ => true | _ => false end
  | Pauses => endsCut (call (Num m))
  end.
Lemma increment_ok k : denote (increment k) = S (denote k).
Proof. destruct k; reflexivity. Qed.
Lemma addition_ok k j : denote (addition k j) = denote k + denote j.
Proof. destruct k,j; simpl; repeat match goal with
  | |- context [match ?a with 0 => _ | S _ => _ end] => destruct a
  end; simpl; lia. Qed.

Definition represents v x :=
  match v,x with
  | Scalar k,Num m => denote k = m
  | OpaqueTuple,Tup _ => True
  | _,_ => False
  end.
Inductive describes : path -> trace -> Prop :=
  | dEnd : describes End Done
  | dPause : describes Pause Cut
  | dFault : describes Fault Wrong
  | dHole s : describes Hole s
  | dEmit x v a s : represents x v -> describes a s -> describes (Emit x a) (Give v s).
Local Hint Constructors describes : core.
Lemma concat_ok a s b t :
  describes a s -> describes b t -> describes (concatPath a b) (append s t).
Proof. intros A B. induction A; simpl; auto. Qed.
Lemma bind_ok a s k h :
  describes a s -> (forall x v, represents x v -> describes (k x) (h v)) ->
  describes (bindPath a k) (bind s h).
Proof. intros A K. induction A; simpl; auto using concat_ok. Qed.
Lemma first_ok a s : describes a s -> describes (firstPath a) (first s).
Proof. intros A. destruct A; simpl; unfold singleton, ret; auto. Qed.
Lemma check_ok a s : describes a s -> describes (checkPath a) (check s).
Proof. intros A. destruct A; simpl; auto. destruct A; unfold singleton, ret; auto. Qed.
Lemma collect_range a :
  collectPath a = singleton OpaqueTuple \/ collectPath a = Pause \/
  collectPath a = Fault \/ collectPath a = Hole.
Proof. induction a; simpl; auto. destruct v; auto. Qed.
Lemma collect_ok a s : describes a s -> describes (collectPath a) (collect s).
Proof.
  intro A. induction A; simpl; try solve [auto].
  - apply dEmit; constructor.
  - destruct x,v; simpl in *; try contradiction; auto.
    destruct (collect_range a) as [E|[E|[E|E]]]; rewrite E in *;
      inversion IHA; subst; simpl; auto.
    destruct v; [contradiction|]. apply dEmit; constructor.
Qed.

Lemma read_ok k : meets signature (call (Num (denote k))) ->
  describes (view concrete (readCall k)) (call (Num (denote k))).
Proof.
  cbn [readCall view concrete Answers suffix].
  destruct (call (Num (denote k))) as [| | |[m|xs] [| | |v r]] eqn:C;
    unfold meets, signature, good, counted, optional; simpl; intros H;
    try solve [intuition lia]; try exact dEnd; try exact dPause;
    rewrite C; cbn; apply dEmit; try constructor; simpl; now rewrite C.
Qed.

Lemma slot_ok ctx env i : Forall2 represents ctx env ->
  match nth_error ctx i, nth_error env i with
  | Some t, Some v => represents t v
  | None, None => True
  | _, _ => False
  end.
Proof. intro H. revert i. induction H; intros [|i]; simpl; auto; apply IHForall2. Qed.

Lemma split_ok k z p s h :
  (denote k = 0 -> describes (view concrete z) s) ->
  (forall j, describes (view concrete (p j)) (h (denote j))) ->
  describes (view concrete (splitKey k z p))
    (match denote k with 0 => s | S m => h m end).
Proof.
  intros Z P.
  assert (A : describes (view concrete
    (Ask (Zero,k) (fun b => if b then z else p (Previous k))))
    (match denote k with 0 => s | S m => h m end)).
  { specialize (P (Previous k)). cbn [view concrete].
    change (denote (Previous k)) with (Nat.pred (denote k)) in P.
    destruct (denote k); auto. }
  destruct k as [|[|m]|k|k|i j|i k]; try exact A.
  - exact (P (Literal m)).
  - exact (P k).
Qed.

Lemma lookup_ok k (L : legal call) :
  describes (view concrete (lookupCall k)) (call (Num (denote k))).
Proof.
  replace (call (Num (denote k))) with
    (match denote k with 0 => call (Num 0) | S m => call (Num (S m)) end)
    by now destruct (denote k).
  unfold lookupCall. apply (split_ok k _ _ _ (fun m => call (Num (S m)))).
  - intros _. apply (read_ok (Literal 0)). apply L. exact I.
  - intro j. rewrite <- increment_ok. apply read_ok. apply L. exact I.
Qed.

Theorem compileWith_sound (read : key -> plan)
  (L : forall k, describes (view concrete (read k)) (call (Num (denote k)))) : forall e ctx env t x,
  Forall2 represents ctx env -> represents t x ->
  describes (view concrete (compileWith read e ctx t)) (evalIn call env e x).
Proof.
  induction e; try rename t into annotation; intros ctx env t x V X; cbn [compileWith evalIn];
    try rewrite view_alt; try rewrite view_pipe; try rewrite view_lift;
    try solve [auto using concat_ok, bind_ok, first_ok, check_ok, collect_ok].
  - now apply dEmit.
  - destruct v; apply dEmit; constructor.
  - destruct t,x; simpl in *; try contradiction; auto; now apply dEmit.
  - destruct t,x; simpl in *; try contradiction; subst; auto.
    apply dEmit; [apply increment_ok|constructor].
  - destruct t,x; simpl in *; try contradiction; auto.
  - destruct t,x; simpl in X; try contradiction; subst; auto.
    apply split_ok; intros; [apply IHe1|apply IHe2]; auto; reflexivity.
  - destruct t,x; simpl in X; try contradiction; subst; auto.
  - unfold lookup. pose proof (slot_ok _ _ index V) as H.
    destruct (nth_error ctx index),(nth_error env index); auto; try contradiction.
    now apply dEmit.
  - unfold addLocal. pose proof (slot_ok _ _ index V) as H.
    destruct (nth_error ctx index) as [u|],(nth_error env index) as [v|];
      try contradiction; [|destruct t,x; constructor].
    destruct t,x,u,v; simpl in *; try contradiction; subst; auto.
    apply dEmit; [apply addition_ok|constructor].
  - destruct t,x; simpl in *; try contradiction; auto.
  - unfold consLocal. pose proof (slot_ok _ _ index V) as H.
    destruct (nth_error ctx index) as [u|],(nth_error env index) as [v|];
      try contradiction; [|destruct t,x; constructor].
    destruct t,x,u,v; simpl in *; try contradiction; subst; auto; apply dEmit; constructor.
Qed.
Theorem compile_sound (L : legal call) : forall e ctx env t x,
  Forall2 represents ctx env -> represents t x ->
  describes (view concrete (compile e ctx t)) (evalIn call env e x).
Proof. apply compileWith_sound. intro k. now apply lookup_ok. Qed.
End Interpretation.

Fixpoint forget p :=
  match p with
  | End => Ended | Pause => Paused | Hole => Unknown | Fault => Faulted
  | Emit v r => Yield (match v with Scalar _ => PlainNum | _ => PlainTuple end) (forget r)
  end.
Lemma forget_models n call p s : describes n call p s -> models n (forget p) s.
Proof.
  intro D. induction D; simpl; try constructor; auto.
  destruct x,v; simpl in *; tauto.
Qed.
Definition rawProgram e := compile e [] (Scalar Initial).
Definition observePath p := within (forget p).
Theorem raw_concrete_result e n call b : legal call ->
  observePath (view (concrete n call) (rawProgram e)) = Some b ->
  (b = true <-> meets signature (evalIn call [] e (Num n))).
Proof.
  intro L. apply (within_spec n).
  apply (forget_models n call). apply compile_sound; auto; constructor.
Qed.
Print Assumptions compile_sound.
Print Assumptions raw_concrete_result.
