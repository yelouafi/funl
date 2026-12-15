(* Two interpretations of the SAME circuit. evalCircuit describes a
   full traversal. scan describes just the prefix demanded by One. *)
Require Export ClassCircuit.
Require Import CheckedCore.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

(* A sure answer excludes normal exhaustion before the first answer.
   A cutoff before the first answer is always permitted. *)
Inductive front :=
| Unsafe
| Miss
| Hit (c : category) (sure : bool).

Definition frontEffect h :=
  match h with
  | Unsafe => Unproved
  | Miss => Silent
  | Hit c b => Stream c (if b then single else optional)
  end.
Definition firstRow x := Hit (Exact x) true.

(* Exclusive branches. *)
Definition possibilities a b :=
  match a,b with
  | Unsafe,_ | _,Unsafe => Unsafe
  | Miss,Miss => Miss
  | Hit c _,Miss | Miss,Hit c _ => Hit c false
  | Hit c s,Hit d t => Hit (merge c d) (s && t)
  end.
(* Ordered append. Reach the right only if the left may finish empty. *)
Definition priority a b :=
  match a with
  | Unsafe => Unsafe
  | Miss => b
  | Hit c true => Hit c true
  | Hit c false => match b with
      | Unsafe => Unsafe | Miss => a | Hit d t => Hit (merge c d) t end
  end.
(* Zero maxima have already become Stop at their source. *)
Definition repeatFront n h :=
  match h with
  | Hit c b => Hit c ((1 <=? lo n) && b)
  | _ => h
  end.

Definition demand := atom -> front.
Fixpoint scan c (k : demand) :=
  match c with
  | Read x => k x
  | Stop => Miss
  | Reject => Unsafe
  | Both a b => priority (scan a k) (scan b k)
  | Branch a b => possibilities (scan a k) (scan b k)
  | Scale n a => repeatFront n (scan a k)
  end.
Lemma scan_ext c k h : (forall x, k x = h x) -> scan c k = scan c h.
Proof. intro E. induction c; cbn [scan]; congruence. Qed.
Lemma scan_wire c f k : scan (wire c f) k = scan c (fun x => scan (f x) k).
Proof. induction c; cbn [wire scan]; congruence. Qed.

Lemma merge_diagonal c : merge c c = c.
Proof. destruct c as [[| | |]|[| |]]; reflexivity. Qed.
Lemma merge_assoc c d e : merge (merge c d) e = merge c (merge d e).
Proof.
  destruct c as [[| | |]|[| |]],d as [[| | |]|[| |]],e as [[| | |]|[| |]]; reflexivity.
Qed.
Lemma priority_right h : priority h Miss = h.
Proof. destruct h as [| |c []]; reflexivity. Qed.
Lemma priority_same h : priority h h = h.
Proof. destruct h as [| |c []]; cbn [priority]; now rewrite ?merge_diagonal. Qed.
Lemma priority_assoc a b c :
    priority (priority a b) c = priority a (priority b c).
Proof.
  destruct a as [| |x []], b as [| |y []], c as [| |z []]; cbn [priority];
    now rewrite ?merge_assoc.
Qed.
Lemma repeat_one h : repeatFront single h = h.
Proof. destruct h; reflexivity. Qed.

Definition firstCircuit c := feedCircuit (frontEffect (scan c firstRow)).
Lemma first_again h : scan (feedCircuit (frontEffect h)) firstRow = h.
Proof. destruct h as [| |[[| | |]|[| |]] []]; reflexivity. Qed.
Lemma first_assert p :
  frontEffect (scan (feedCircuit (ensure p)) firstRow) = ensure p.
Proof.
  destruct p as [| |c b]; try reflexivity. unfold ensure.
  destruct (subcount b single); [destruct c as [[| | |]|[| |]]|]; reflexivity.
Qed.

(* Equivalence at both observations. Comparing only evalCircuit would
   make swapping the two children of Both an unsound optimization. *)
Definition alike a b :=
  (forall k, evalCircuit a k = evalCircuit b k) /\
  (forall k, scan a k = scan b k).
Lemma alike_refl a : alike a a.
Proof. split; reflexivity. Qed.
Lemma alike_sym a b : alike a b -> alike b a.
Proof. intros [P Q]. split; intro k; symmetry; auto. Qed.
Lemma alike_trans a b c : alike a b -> alike b c -> alike a c.
Proof. intros [P Q] [R S]. split; intro k; [rewrite P|rewrite Q]; auto. Qed.
Lemma alike_wire a b f g : alike a b -> (forall x, alike (f x) (g x)) ->
  alike (wire a f) (wire b g).
Proof.
  intros [A B] H. split; intro k.
  - rewrite !wire_correct, A. f_equal. apply table_ext. intro x.
    rewrite !read_row. apply H.
  - rewrite !scan_wire, B. apply scan_ext. intro x. apply H.
Qed.
Lemma alike_both a b c d : alike a b -> alike c d -> alike (Both a c) (Both b d).
Proof. intros [A B] [C D]. split; intro k; cbn [scan evalCircuit]; congruence. Qed.
Lemma alike_branch a b c d : alike a b -> alike c d -> alike (Branch a c) (Branch b d).
Proof. intros [A B] [C D]. split; intro k; cbn [scan evalCircuit]; congruence. Qed.
