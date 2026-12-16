(* A principal, two-observation judgment. Uncertified rows are data:
   the left of an ordered choice can make the right irrelevant to One.
   Only the public claim is weakened. No circuit or inference function
   occurs in the rules. Both choices of class lattice use these rules. *)
Require Export OrderedCore.
From Coq Require Import List Bool.
Import ListNotations.
Set Implicit Arguments.
Record reading (A : Type) := Reading {
  emptyRow : A;
  badRow : A;
  identityRows : four A;
  appendRows : A -> A -> A;
  joinRows : A -> A -> A;
  repeatRow : bounds -> A -> A;
  takeRow : A -> four A -> A;
  gatherRow : A -> four A -> A;
  assertRow : A -> four A -> A;
  public : A -> effect
}.
Section Judgment.
Context {A : Type} (R : reading A) (q : spec).
Definition offer p (k : four A) :=
  match p with
  | Unproved => badRow R
  | Silent => emptyRow R
  | Stream c n =>
    let nums := joinRows R (atRow k Zero) (atRow k Pos) in
    let tups := joinRows R (atRow k Empty) (atRow k Cons) in
    repeatRow R n (match c with Exact x => atRow k x | Group Number => nums
                    | Group Tuple => tups | Group Any => joinRows R nums tups end)
  end.
Definition numericRow x a := match x with Zero | Pos => a | _ => badRow R end.
Definition addRow G i x (k : four A) :=
  match nth_error G i with
  | Some Zero => numericRow x (atRow k x)
  | Some Pos => numericRow x (atRow k Pos)
  | _ => badRow R end.
Definition consRow G i x (k : four A) :=
  match nth_error G i,x with
  | Some Zero,Empty | Some Pos,Empty | Some Zero,Cons | Some Pos,Cons => atRow k Cons
  | _,_ => badRow R end.

Inductive Judge : list atom -> atom -> expr -> four A -> A -> Prop :=
| JInput G x k : Judge G x Input k (atRow k x)
| JLit G x v k : Judge G x (Lit v) k (atRow k (classify v))
| JFail G x t k : Judge G x (Fail t) k (emptyRow R)
| JFilter G x k : Judge G x FilterNum k
    (match x with Zero | Pos => atRow k x | _ => emptyRow R end)
| JInc G x k : Judge G x Inc k (numericRow x (atRow k Pos))
| JEach G x k : Judge G x Each k
    (match x with Empty => emptyRow R | Cons => offer (Stream (Group Number) nonempty) k
           | _ => badRow R end)
| JOr G x a b k l r : Judge G x a k l -> Judge G x b k r ->
    Judge G x (Or a b) k (appendRows R l r)
| JThen G x a b k h p :
    Judge G x a h p -> (forall y, Judge G y b k (atRow h y)) ->
    Judge G x (Then a b) k p
| JOne G x a k p : Judge G x a (identityRows R) p ->
    Judge G x (One a) k (takeRow R p k)
| JAll G x a k p : Judge G x a (identityRows R) p ->
    Judge G x (All a) k (gatherRow R p k)
| JAssert G x a k p : Judge G x a (identityRows R) p ->
    Judge G x (AssertOne a) k (assertRow R p k)
| JZero G t z s k p : Judge G Zero z k p -> Judge G Zero (Cases t z s) k p
| JPos G t z s k p r : Judge G Zero s k p -> Judge G Pos s k r ->
    Judge G Pos (Cases t z s) k (joinRows R p r)
| JNotNum G x t z s k : matches Tuple x -> Judge G x (Cases t z s) k (badRow R)
| JCall G x k : Judge G x Self k (numericRow x (offer (reply q) k))
| JVar G x i k : Judge G x (Var i) k
    (match nth_error G i with Some y => atRow k y | None => badRow R end)
| JAdd G x i k : Judge G x (AddVar i) k (addRow G i x k)
| JLet G x a b k h p :
    Judge G x a h p -> (forall y, Judge (y::G) x b k (atRow h y)) ->
    Judge G x (LetIn a b) k p
| JNil G t z s k p : Judge G Empty z k p -> Judge G Empty (TupleCases t z s) k p
| JCons G t z s k a b c d :
    Judge (Zero::G) Empty s k a -> Judge (Zero::G) Cons s k b ->
    Judge (Pos::G) Empty s k c -> Judge (Pos::G) Cons s k d ->
    Judge G Cons (TupleCases t z s) k (joinRows R (joinRows R a b) (joinRows R c d))
| JNotTuple G x t z s k : matches Number x -> Judge G x (TupleCases t z s) k (badRow R)
| JPrepend G x i k : Judge G x (ConsVar i) k (consRow G i x k).

Definition Derivable G x e r :=
  forall D a, assigns G D -> matches x a ->
    exists p, Judge D a e (identityRows R) p /\ precise (public R p) (claimOf r).

Lemma four_equal (k h : four A) : (forall x, atRow k x = atRow h x) -> k = h.
Proof. destruct k,h. intro H. f_equal; [apply (H Zero)|apply (H Pos)|apply (H Empty)|apply (H Cons)]. Qed.

(* A row exists even when it conveys no guarantee. For Then and LetIn
   four derivations of the body determine the producer's consumer.
   This finite construction requires no choice principle. *)
Lemma package_rows (P : atom -> A -> Prop) :
  (forall x, exists p, P x p) -> exists h, forall x, P x (atRow h x).
Proof.
  intro H. destruct (H Zero) as [a U], (H Pos) as [b V],
    (H Empty) as [c W], (H Cons) as [d X].
  exists (Four a b c d). intros []; assumption.
Qed.

Lemma row_exists e : forall G x k, exists p, Judge G x e k p.
Proof.
  induction e; intros G x k;
    try solve [eexists; constructor].
  - destruct (IHe1 G x k), (IHe2 G x k). eexists. eapply JOr; eauto.
  - destruct (package_rows (fun y => Judge G y e2 k) (fun y => IHe2 G y k)) as [h D].
    destruct (IHe1 G x h). eexists. eapply JThen; eauto.
  - destruct (IHe G x (identityRows R)). eexists. apply JOne; eauto.
  - destruct (IHe G x (identityRows R)). eexists. apply JAll; eauto.
  - destruct (IHe G x (identityRows R)). eexists. apply JAssert; eauto.
  - destruct x.
    + destruct (IHe1 G Zero k). eexists. apply JZero; eauto.
    + destruct (IHe2 G Zero k), (IHe2 G Pos k). eexists. apply JPos; eauto.
    + eexists. apply JNotNum. reflexivity.
    + eexists. apply JNotNum. reflexivity.
  - destruct (package_rows (fun y => Judge (y::G) x e2 k) (fun y => IHe2 (y::G) x k)) as [h D].
    destruct (IHe1 G x h). eexists. eapply JLet; eauto.
  - destruct x.
    + eexists. apply JNotTuple. reflexivity.
    + eexists. apply JNotTuple. reflexivity.
    + destruct (IHe1 G Empty k). eexists. apply JNil; eauto.
    + destruct (IHe2 (Zero::G) Empty k), (IHe2 (Zero::G) Cons k),
        (IHe2 (Pos::G) Empty k), (IHe2 (Pos::G) Cons k). eexists. apply JCons; eauto.
Qed.

(* Compare two derivations. In the two binding cases the consumer
   tables first have to agree at each of their four entries. *)
Lemma row_unique G x e k p : Judge G x e k p ->
  forall z, Judge G x e k z -> p = z.
Proof.
  intro D. induction D; intros other J; inversion J; subst;
    try reflexivity; try discriminate;
    try solve [eauto|f_equal; eauto | f_equal; f_equal; eauto].
  all: assert (E : h = h0) by (apply four_equal; intro y; apply H0; auto); subst; eauto.
Qed.

Theorem intrinsic_principal G x e k : exists! p, Judge G x e k p.
Proof.
  destruct (row_exists e G x k) as [p D]. exists p. split; [exact D|apply row_unique,D].
Qed.

(* Shared proof search. Compute each intermediate consumer table once. *)
Fixpoint solveRows e (G : list atom) (k : four A) : four A :=
  match e with
  | Input => k
  | Lit v => pack (fun _ => atRow k (classify v))
  | Fail _ => pack (fun _ => emptyRow R)
  | FilterNum => Four (atRow k Zero) (atRow k Pos) (emptyRow R) (emptyRow R)
  | Inc => pack (fun x => numericRow x (atRow k Pos))
  | Each => Four (badRow R) (badRow R) (emptyRow R) (offer (Stream (Group Number) nonempty) k)
  | Or a b =>
      let l := solveRows a G k in let r := solveRows b G k in
      pack (fun x => appendRows R (atRow l x) (atRow r x))
  | Then a b => solveRows a G (solveRows b G k)
  | LetIn a b =>
      let bodies := pack (fun y => solveRows b (y::G) k) in
      pack (fun x => atRow (solveRows a G (pack (fun y => atRow (atRow bodies y) x))) x)
  | One a => let t := solveRows a G (identityRows R) in pack (fun x => takeRow R (atRow t x) k)
  | All a => let t := solveRows a G (identityRows R) in pack (fun x => gatherRow R (atRow t x) k)
  | AssertOne a => let t := solveRows a G (identityRows R) in pack (fun x => assertRow R (atRow t x) k)
  | Cases _ z s =>
      let t := solveRows s G k in
      Four (atRow (solveRows z G k) Zero) (joinRows R (atRow t Zero) (atRow t Pos))
        (badRow R) (badRow R)
  | Self => pack (fun x => numericRow x (offer (reply q) k))
  | Var i => pack (fun _ => match nth_error G i with Some y => atRow k y | None => badRow R end)
  | AddVar i => pack (fun x => addRow G i x k)
  | TupleCases _ z s =>
      let tail m := joinRows R (atRow m Empty) (atRow m Cons) in
      Four (badRow R) (badRow R) (atRow (solveRows z G k) Empty)
        (joinRows R (tail (solveRows s (Zero::G) k)) (tail (solveRows s (Pos::G) k)))
  | ConsVar i => pack (fun x => consRow G i x k)
  end.

Lemma solved e : forall G x k, Judge G x e k (atRow (solveRows e G k) x).
Proof.
  induction e; intros G x k; cbn [solveRows]; rewrite ?pack_row.
  - apply JInput.
  - apply JLit.
  - apply JFail.
  - destruct x; apply JFilter.
  - apply JInc.
  - destruct x; apply JEach.
  - apply JOr; [apply IHe1|apply IHe2].
  - eapply JThen; [apply IHe1|intro; apply IHe2].
  - apply JOne, IHe.
  - apply JAll, IHe.
  - apply JAssert, IHe.
  - destruct x; [apply JZero|apply JPos|apply JNotNum|apply JNotNum];
      first [apply IHe1|apply IHe2|reflexivity].
  - apply JCall.
  - apply JVar.
  - apply JAdd.
  - eapply JLet; [apply IHe1|]. intro y. rewrite !pack_row. apply IHe2.
  - destruct x; [apply JNotTuple|apply JNotTuple|apply JNil|apply JCons];
      first [apply IHe1|apply IHe2|reflexivity].
  - apply JPrepend.
Qed.
Lemma principal_row G x e k p : Judge G x e k p -> atRow (solveRows e G k) x = p.
Proof. intro D. eapply row_unique; [apply solved|exact D]. Qed.
Theorem judge_exact G x e k p : Judge G x e k p <-> atRow (solveRows e G k) x = p.
Proof. split; [apply principal_row|intros <-; apply solved]. Qed.
Theorem derivable_iff G x e r : Derivable G x e r <->
  forall D a, assigns G D -> matches x a ->
    precise (public R (atRow (solveRows e D (identityRows R)) a)) (claimOf r).
Proof.
  split; intros H D a V W; specialize (H D a V W).
  - destruct H as [p [J T]]. now rewrite (principal_row J).
  - eexists. split; [apply solved|exact H].
Qed.
End Judgment.
Print Assumptions intrinsic_principal.
Print Assumptions judge_exact.
