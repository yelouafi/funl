(* Proof search. Compute four results at once. In Then, b's result table
   is the intermediate consumer, shared across all uses in a. *)
Require Import Core Erasure StreamInclusion Classes ClassOrder ClassTyping.
From Coq Require Import List Bool.
Import ListNotations.

Definition allRows p := Table p p p p.
Definition numRows p := Table p p Unproved Unproved.
Definition tupRows p := Table Unproved Unproved p p.
Definition numCase (k : table) := either (k Zero) (k Pos).
Definition tupCase (k : table) := either (k Empty) (k Cons).
Lemma all_entry p x : allRows p x = p.
Proof. destruct x; reflexivity. Qed.

(* LetIn keeps x and varies the bound answer y. Compute each body
   table once, then read the column for x from those four tables. *)
Definition columns (body : atom -> table) :=
  let z := body Zero in let p := body Pos in
  let e := body Empty in let c := body Cons in
  fun x => Table (z x) (p x) (e x) (c x).

Section Search.
Variable q : spec.
Fixpoint infer e (G : list atom) (k : table) : table :=
  match e with
  | Input => k
  | Lit v => allRows (k (classify v))
  | Fail _ => allRows Silent
  | FilterNum => Table (k Zero) (k Pos) Silent Silent
  | Inc => numRows (k Pos)
  | Each => Table Unproved Unproved Silent (scale nonempty (numCase k))
  | Or a b =>
      let l := infer a G k in let r := infer b G k in
      tabulate (fun x => together (l x) (r x))
  | Then a b => infer a G (infer b G k)
  | LetIn a b =>
      let column := columns (fun y => infer b (y::G) k) in
      tabulate (fun x => infer a G (column x) x)
  | One a =>
      let p := infer a G emit in tabulate (fun x => feed (once (p x)) k)
  | All a =>
      let p := infer a G emit in tabulate (fun x => feed (gather (p x)) k)
  | AssertOne a =>
      let p := infer a G emit in tabulate (fun x => feed (ensure (p x)) k)
  | Cases _ z s => Table (infer z G k Zero) (numCase (infer s G k)) Unproved Unproved
  | Self => numRows (feed (reply q) k)
  | Var i => allRows (match nth_error G i with Some y => k y | None => Unproved end)
  | AddVar i =>
      match nth_error G i with
      | Some Zero => Table (k Zero) (k Pos) Unproved Unproved
      | Some Pos => numRows (k Pos)
      | _ => allRows Unproved
      end
  | TupleCases _ z s =>
      Table Unproved Unproved (infer z G k Empty)
        (either (tupCase (infer s (Zero::G) k)) (tupCase (infer s (Pos::G) k)))
  | ConsVar i =>
      match nth_error G i with
      | Some Zero | Some Pos => tupRows (k Cons)
      | _ => allRows Unproved
      end
  end.

Lemma infer_let a b G k :
  infer (LetIn a b) G k =
  tabulate (fun x => infer a G (tabulate (fun y => infer b (y::G) k x)) x).
Proof. reflexivity. Qed.

Lemma num_iff k p : precise (numCase k) p <->
  forall y, matches Number y -> precise (k y) p.
Proof. apply (over_iff (Group Number)). Qed.
Lemma tup_iff k p : precise (tupCase k) p <->
  forall y, matches Tuple y -> precise (k y) p.
Proof. apply (over_iff (Group Tuple)). Qed.

Local Ltac read_row := cbn [get numRows tupRows allRows atZero atPos atEmpty atCons].

Theorem synthesis e : forall G x k, Derive q G x e k (infer e G k x).
Proof.
  induction e; intros G x k; rewrite ?infer_let; cbn [infer]; rewrite ?entry, ?all_entry.
  - apply DInput.
  - apply DLit.
  - apply DFail.
  - destruct x; read_row; [apply DKeep|apply DKeep|apply DDrop|apply DDrop]; reflexivity.
  - destruct x; read_row; [apply DInc|apply DInc|constructor|constructor]; reflexivity.
  - destruct x; read_row; [constructor|constructor|apply DEmpty|apply DEach].
  - apply DOr; auto.
  - eapply DThen; [apply IHe1|intro y;apply IHe2].
  - apply DOne; auto.
  - apply DAll; auto.
  - apply DAssert; auto.
  - destruct x; read_row; [apply DZero;exact (IHe1 G Zero k)| |constructor|constructor].
    apply DPos. intros y Y. eapply DSub; [apply IHe2|].
    apply (over_member (Group Number)); exact Y.
  - destruct x; read_row; [apply DSelf|apply DSelf|constructor|constructor]; reflexivity.
  - destruct (nth_error G index) as [y|] eqn:E; [now apply DVar|constructor].
  - destruct (nth_error G index) as [[| | |]|] eqn:E; destruct x; read_row;
      first [apply DForget|refine (DAdd q G _ index _ k E _ _); reflexivity].
  - eapply DLet; [apply IHe1|]. intro y. rewrite entry. apply IHe2.
  - destruct x; read_row; [constructor|constructor|apply DNil;exact (IHe1 G Empty k)|].
    apply DCons. intros h y N T. eapply DSub; [apply IHe2|].
    eapply precise_trans; [apply (over_member (Group Tuple));exact T|].
    destruct h; try discriminate; [apply either_bounds|apply either_bounds].
  - destruct (nth_error G index) as [[| | |]|] eqn:E; destruct x; read_row;
      first [apply DForget|refine (DPrepend q G _ index _ k E _ _); reflexivity].
Qed.

Theorem most_precise G x e k p (D : Derive q G x e k p) :
  forall h, better h k -> precise (infer e G h x) p.
Proof.
  induction D; intros f K; rewrite ?infer_let; cbn [infer]; rewrite ?entry, ?all_entry.
  - exact I.
  - eapply precise_trans; eauto.
  - apply K.
  - apply K.
  - exact I.
  - destruct x; try discriminate; apply K.
  - destruct x; try discriminate; exact I.
  - destruct x; try discriminate; apply K.
  - exact I.
  - apply more_scale; [apply subcount_refl|apply (more_over (Group Number) (Group Number) f k); auto using below_refl].
  - apply more_together; auto.
  - apply IHD. intro y. auto.
  - apply more_feed; auto. apply more_once. apply IHD, better_refl.
  - apply more_feed; auto. apply more_gather. apply IHD, better_refl.
  - apply more_feed; auto. apply more_ensure. apply IHD, better_refl.
  - apply IHD; auto.
  - change (precise (numCase (infer s G f)) p). apply num_iff. auto.
  - destruct x; try discriminate; apply more_feed; auto using precise_refl.
  - rewrite H. apply K.
  - rewrite H. destruct x,y; try discriminate; apply K.
  - apply IHD. intro y. rewrite entry. auto.
  - apply IHD; auto.
  - change (precise (either (tupCase (infer s (Zero::G) f)) (tupCase (infer s (Pos::G) f))) p).
    apply either_sup; apply tup_iff; intros; apply H0; auto; reflexivity.
  - rewrite H. destruct x,y; try discriminate; apply K.
Qed.
Theorem principal G x e k p : Derive q G x e k p <-> precise (infer e G k x) p.
Proof.
  split.
  - intro D. apply (most_precise _ _ _ _ _ D), better_refl.
  - intro P. eapply DSub; [apply synthesis|exact P].
Qed.
End Search.

(* The public interface quantifies over all matching rows. Joining them
   computes the least common guarantee, including for open terms. *)
Definition alternatives t (f : atom -> effect) :=
  match t with
  | Number => either (f Zero) (f Pos)
  | Tuple => either (f Empty) (f Cons)
  | Any => either (either (f Zero) (f Pos)) (either (f Empty) (f Cons))
  end.
Lemma alternatives_over t f : alternatives t f = over (Group t) (tabulate f).
Proof. destruct t; reflexivity. Qed.
Fixpoint overLocals (G : list shape) (f : list atom -> effect) : effect :=
  match G with
  | [] => f []
  | t::ts => alternatives t (fun a => overLocals ts (fun D => f (a::D)))
  end.
Lemma locals_iff G f p : precise (overLocals G f) p <-> forall D, assigns G D -> precise (f D) p.
Proof.
  revert f. induction G as [|t G IH]; intro f; cbn [overLocals].
  - split; [intros H D A; inversion A; auto|intro H; apply H; constructor].
  - rewrite alternatives_over, over_iff. split.
    + intros H D A. inversion A; subst. specialize (H _ H2). rewrite entry, IH in H. auto.
    + intros H a A. rewrite entry, IH. intros D B. apply H. now constructor.
Qed.
Definition summaryOf q G x e :=
  overLocals G (fun D => over (Group x) (infer q e D emit)).
Theorem public_principal q G x e claim :
  Typed q G x e claim <-> precise (summaryOf q G x e) (claimOf claim).
Proof.
  unfold summaryOf. rewrite locals_iff. split.
  - intros T D A. apply over_iff. intros y Y. apply principal. now apply T.
  - intros T D a A X. apply principal. apply (proj1 (over_iff _ _ _) (T D A)); exact X.
Qed.
Definition checkClaim q G x e claim := certifies (summaryOf q G x e) claim.
Theorem decide_typing q G x e claim :
  checkClaim q G x e claim = true <-> Typed q G x e claim.
Proof. unfold checkClaim. rewrite certified_iff. symmetry. apply public_principal. Qed.
Definition checkAnnotation q G x e claim :=
  valid q && valid claim && checkClaim q G x e claim.
Theorem annotation_exact q G x e claim :
  checkAnnotation q G x e claim = true <->
  valid q = true /\ valid claim = true /\ Typed q G x e claim.
Proof. unfold checkAnnotation. rewrite !andb_true_iff, decide_typing. tauto. Qed.

Print Assumptions principal.
Print Assumptions public_principal.
Print Assumptions decide_typing.
Print Assumptions annotation_exact.
