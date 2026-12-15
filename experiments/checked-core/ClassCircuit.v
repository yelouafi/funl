(* A consumer has four unknown effects. No operator in the discipline
   multiplies two of their counts. At a collector the argument is run at
   emit, so only a constant scale survives in the surrounding circuit. *)
Require Import CheckedCore.
From Coq Require Import List Arith Lia.
Import ListNotations.

Inductive circuit :=
| Read (x : atom)
| Stop
| Reject
| Both (a b : circuit)
| Branch (a b : circuit)
| Scale (n : bounds) (a : circuit).

Fixpoint evalCircuit c (k : table) :=
  match c with
  | Read x => k x
  | Stop => Silent
  | Reject => Unproved
  | Both a b => together (evalCircuit a k) (evalCircuit b k)
  | Branch a b => either (evalCircuit a k) (evalCircuit b k)
  | Scale n a => scale n (evalCircuit a k)
  end.

Definition rows := atom -> circuit.
Definition interpret (m : rows) k := tabulate (fun x => evalCircuit (m x) k).
Lemma read_row m k x : interpret m k x = evalCircuit (m x) k.
Proof. apply entry. Qed.

(* Substitution is sequencing. No original expression is needed. *)
Fixpoint wire c (f : rows) :=
  match c with
  | Read x => f x
  | Stop => Stop
  | Reject => Reject
  | Both a b => Both (wire a f) (wire b f)
  | Branch a b => Branch (wire a f) (wire b f)
  | Scale n a => Scale n (wire a f)
  end.
Lemma wire_correct c f k : evalCircuit (wire c f) k = evalCircuit c (interpret f k).
Proof.
  induction c; cbn [evalCircuit wire]; rewrite ?IHc1, ?IHc2, ?IHc, ?read_row; reflexivity.
Qed.

Definition feedCircuit p :=
  match p with
  | Unproved => Reject
  | Silent => Stop
  | Stream c n => Scale n
      (match c with
       | Exact x => Read x
       | Group Number => Branch (Read Zero) (Read Pos)
       | Group Tuple => Branch (Read Empty) (Read Cons)
       | Group Any => Branch (Branch (Read Zero) (Read Pos)) (Branch (Read Empty) (Read Cons))
       end)
  end.
Lemma feed_correct p k : evalCircuit (feedCircuit p) k = feed p k.
Proof. destruct p as [| |[a|[| |]] b]; reflexivity. Qed.

Definition seqRows (a b : rows) : rows := fun x => wire (a x) b.
Definition bindRows (a : rows) (b : atom -> rows) : rows :=
  fun x => wire (a x) (fun y => b y x).
Definition collectRows op (a : rows) : rows := fun x => feedCircuit (op (interpret a emit x)).
Definition numOnly c : rows := fun x => match x with Zero | Pos => c | _ => Reject end.
Definition tupleBranch (a : rows) := Branch (a Empty) (a Cons).

Section Compile.
Variable q : spec.
Fixpoint compile e (G : list atom) : rows :=
  match e with
  | Input => Read
  | Lit v => fun _ => Read (classify v)
  | Fail _ => fun _ => Stop
  | FilterNum => fun x => match x with Zero | Pos => Read x | _ => Stop end
  | Inc => numOnly (Read Pos)
  | Each => fun x => match x with
    | Empty => Stop | Cons => Scale nonempty (Branch (Read Zero) (Read Pos)) | _ => Reject end
  | Or a b => fun x => Both (compile a G x) (compile b G x)
  | Then a b => seqRows (compile a G) (compile b G)
  | One a => collectRows once (compile a G)
  | All a => collectRows gather (compile a G)
  | AssertOne a => collectRows ensure (compile a G)
  | Cases _ z s => fun x => match x with
    | Zero => compile z G Zero | Pos => Branch (compile s G Zero) (compile s G Pos)
    | _ => Reject end
  | Self => numOnly (feedCircuit (reply q))
  | Var i => fun _ => match nth_error G i with Some y => Read y | None => Reject end
  | AddVar i => fun x => match nth_error G i with
    | Some Zero => numOnly (Read x) x | Some Pos => numOnly (Read Pos) x | _ => Reject end
  | LetIn a b => bindRows (compile a G) (fun y => compile b (y::G))
  | TupleCases _ z s => fun x => match x with
    | Empty => compile z G Empty
    | Cons => Branch (tupleBranch (compile s (Zero::G))) (tupleBranch (compile s (Pos::G)))
    | _ => Reject end
  | ConsVar i => fun x => match nth_error G i, x with
    | Some Zero, Empty | Some Zero, Cons | Some Pos, Empty | Some Pos, Cons => Read Cons
    | _,_ => Reject end
  end.

Theorem compile_correct e : forall G k, interpret (compile e G) k = infer q e G k.
Proof.
  induction e; intros G k; apply table_ext; intro x; rewrite read_row, ?infer_let;
    cbn [infer compile]; rewrite ?entry, ?all_entry.
  all: try (destruct (nth_error G index) as [[| | |]|]; destruct x; reflexivity).
  all: try (destruct x; reflexivity).
  - cbn [evalCircuit]. rewrite <- !read_row, IHe1, IHe2. reflexivity.
  - unfold seqRows. rewrite wire_correct, <- read_row, IHe1, IHe2. reflexivity.
  - unfold collectRows. now rewrite feed_correct, IHe.
  - unfold collectRows. now rewrite feed_correct, IHe.
  - unfold collectRows. now rewrite feed_correct, IHe.
  - destruct x; cbn [evalCircuit]; rewrite <- ?read_row, ?IHe1, ?IHe2; reflexivity.
  - destruct x; cbn [numOnly]; rewrite ?feed_correct; reflexivity.
  - unfold bindRows. rewrite wire_correct, <- read_row, IHe1.
    assert (E : interpret (fun y => compile e2 (y::G) x) k =
                tabulate (fun y => infer q e2 (y::G) k x)).
    { apply table_ext. intro y. rewrite read_row, entry, <- (IHe2 (y::G)), read_row. reflexivity. }
    now rewrite E.
  - destruct x; cbn [evalCircuit tupleBranch]; rewrite <- ?read_row, ?IHe1, ?IHe2; reflexivity.
Qed.
End Compile.

(* The index functions above are convenient for proofs. Store all four
   fields as data, including at every path through the local variables. *)
Record four (A : Type) := Four { zRow : A; pRow : A; eRow : A; cRow : A }.
Arguments Four {A}.
Definition pack {A} (f : atom -> A) := Four (f Zero) (f Pos) (f Empty) (f Cons).
Definition atRow {A} (m : four A) x :=
  match x with
  | Zero => zRow _ m | Pos => pRow _ m | Empty => eRow _ m | Cons => cRow _ m end.
Lemma pack_row {A} (f : atom -> A) x : atRow (pack f) x = f x.
Proof. destruct x; reflexivity. Qed.

Fixpoint width e :=
  match e with
  | Var i | AddVar i | ConsVar i => S i
  | Or a b | Then a b | Cases _ a b => max (width a) (width b)
  | LetIn a b | TupleCases _ a b => max (width a) (pred (width b))
  | One a | All a | AssertOne a => width a
  | _ => 0
  end.

Definition agree n (G H : list atom) := forall i, i < n -> nth_error G i = nth_error H i.
Lemma agree_cons G H n a : agree (pred n) G H -> agree n (a::G) (a::H).
Proof. intros E [|i] L; [reflexivity|apply E; lia]. Qed.
Lemma compile_width q e : forall G H, agree (width e) G H ->
  forall x, compile q e G x = compile q e H x.
Proof.
  induction e; intros G H E x; cbn [width] in E; cbn [compile]; try reflexivity;
    try solve [rewrite (E index ltac:(lia)); reflexivity].
  all: try (assert (A : forall y, compile q e1 G y = compile q e1 H y)
              by (apply IHe1; intros i L; apply E; lia)).
  all: try (assert (D : forall y, compile q e2 G y = compile q e2 H y)
              by (apply IHe2; intros i L; apply E; lia)).
  all: try (assert (F : forall a y, compile q e2 (a::G) y = compile q e2 (a::H) y)
              by (intro a; apply IHe2; apply agree_cons; intros i L; apply E; lia)).
  - now rewrite A, D.
  - unfold seqRows. rewrite A. induction (compile q e1 H x); cbn [wire]; congruence.
  - unfold collectRows. now rewrite !read_row, (IHe _ _ E).
  - unfold collectRows. now rewrite !read_row, (IHe _ _ E).
  - unfold collectRows. now rewrite !read_row, (IHe _ _ E).
  - destruct x; now rewrite ?A, ?D.
  - unfold bindRows. rewrite A. induction (compile q e1 H x); cbn [wire]; congruence.
  - destruct x; unfold tupleBranch; now rewrite ?A, ?F.
Qed.

Inductive interface :=
| Leaf (m : four circuit)
| Node (m : four circuit) (next : four interface).
Definition root m := match m with Leaf r | Node r _ => r end.
Definition descend m a := match m with Leaf _ => m | Node _ n => atRow n a end.
Fixpoint selectRows m (G : list atom) :=
  match G with [] => atRow (root m) | a::G' => selectRows (descend m a) G' end.
Fixpoint materialize n (f : list atom -> rows) :=
  match n with
  | 0 => Leaf (pack (f []))
  | S n' => Node (pack (f [])) (pack (fun a => materialize n' (fun G => f (a::G))))
  end.
Definition interfaceOf q e := materialize (width e) (compile q e).

Lemma materialized n f G x :
  selectRows (materialize n f) G x = f (firstn n G) x.
Proof.
  revert f G. induction n; intros f G.
  - induction G; cbn [selectRows materialize descend root]; auto using pack_row.
  - destruct G; cbn [selectRows materialize descend root firstn]; rewrite pack_row.
    + reflexivity.
    + rewrite IHn. reflexivity.
Qed.
Lemma prefix_agree n G : agree n (firstn n G) G.
Proof.
  revert G. induction n; intros G i L; [lia|].
  destruct G as [|a G]; [reflexivity|]. destruct i; [reflexivity|apply (IHn G i); lia].
Qed.
Theorem interface_correct q e G k :
  interpret (selectRows (interfaceOf q e) G) k = infer q e G k.
Proof.
  rewrite <- compile_correct. apply table_ext. intro x. rewrite !read_row.
  unfold interfaceOf. rewrite materialized, (compile_width q e _ _ (prefix_agree _ _)).
  reflexivity.
Qed.
Print Assumptions interface_correct.
