(* The failing call and binder examples of REVIEW-18 suggest a general
   law. After taking at most one input we may push One through a bind.
   The key step is distribution over an EXCLUSIVE branch. *)
Require Import Safety StreamBounds FilterCoherence Erasure Sizes Review7Checks ContractLaws PathLaws.
Require Export SetInterface SetSubstitution SetSound.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Lemma count_equal a b : subcount a b = true -> subcount b a = true -> a = b.
Proof.
  destruct a as [i [u|]],b as [j [v|]]; unfold subcount; cbn [lo hi];
    rewrite !andb_true_iff; intros [A B] [C D]; try discriminate;
    repeat match goal with H : (_ <=? _) = true |- _ => apply Nat.leb_le in H end;
    f_equal; [lia|f_equal;lia|lia].
Qed.
Lemma effect_ext a b : (forall p, precise a p <-> precise b p) -> a = b.
Proof.
  intro E. pose proof (proj1 (E _) (precise_refl _)) as A.
  pose proof (proj2 (E _) (precise_refl _)) as B.
  destruct a,b; try reflexivity; try contradiction.
  destruct A,B. f_equal; auto using below_equal,count_equal.
Qed.
Lemma optional_choice p : scale optional p = either p Silent.
Proof.
  destruct p as [| |s [n [m|]]]; try reflexivity; cbn [scale either]. f_equal.
  all: unfold times,optional,hull,zero; cbn; now rewrite ?Nat.add_0_r, ?Nat.min_0_r, ?Nat.max_0_r.
Qed.
Lemma optional_branch c : alike (Scale optional c) (Branch c Stop).
Proof. split; intro k; [apply optional_choice|cbn [scan]; destruct (scan c k); reflexivity]. Qed.
Definition offersFirst h k := evalCircuit (deliver (firstOut h)) k.
Lemma offers_iff s b k p :
    precise (offersFirst (Found s b) k) p <->
    (forall x, contains s x = true -> precise (k x) p) /\ (b = false -> precise Silent p).
Proof.
  unfold offersFirst. destruct b; cbn [firstOut deliver evalCircuit].
  - rewrite scale_single,select_iff. intuition discriminate.
  - rewrite optional_choice,either_iff,select_iff. tauto.
Qed.
Lemma offer_join a b k :
    offersFirst (joinFirst a b) k = either (offersFirst a k) (offersFirst b k).
Proof.
  destruct a as [| |s u],b as [| |t v]; cbn [joinFirst]; try reflexivity;
    try solve [unfold offersFirst; cbn [firstOut deliver evalCircuit]; destruct (evalCircuit _ _); reflexivity].
  - apply effect_ext. intro p. rewrite either_iff,!offers_iff.
    change (offersFirst Absent k) with Silent. tauto.
  - apply effect_ext. intro p. rewrite either_iff,!offers_iff.
    change (offersFirst Absent k) with Silent. tauto.
  - apply effect_ext. intro p. rewrite either_iff,!offers_iff.
    assert (E : (forall x, contains (union s t) x = true -> precise (k x) p) <->
        (forall x, contains s x = true -> precise (k x) p) /\
        (forall x, contains t x = true -> precise (k x) p)).
    { split.
      - intro H. split; intros x X; apply H; rewrite contains_union,orb_true_iff; auto.
      - intros [S T] x X. rewrite contains_union,orb_true_iff in X. destruct X; auto. }
    rewrite E. destruct u,v; cbn [andb]; intuition discriminate.
Qed.

Lemma front_injective a b : frontEffect a = frontEffect b -> a = b.
Proof.
  destruct a as [| |s []],b as [| |t []]; cbn [frontEffect single optional]; intro E; try discriminate; now inversion E.
Qed.
Lemma scan_offer h k :
    frontEffect (scan (deliver (firstOut h)) k) = offersFirst h (embed k).
Proof.
  destruct h as [| |s []]; try reflexivity; unfold offersFirst; cbn [firstOut deliver scan evalCircuit].
  - rewrite repeat_one,scale_single. apply select_front.
  - rewrite optional_choice, <- select_front. destruct (scan _ _) as [| |d []]; reflexivity.
Qed.
(* Passing the result of an exclusive choice to a consumer commutes
   with consulting that consumer on each branch. *)
Lemma deliver_join a b :
  alike (deliver (firstOut (joinFirst a b)))
    (Branch (deliver (firstOut a)) (deliver (firstOut b))).
Proof.
  split; intro k.
  - apply offer_join.
  - apply front_injective. cbn [scan]. rewrite possibilities_embed,!scan_offer. apply offer_join.
Qed.
Theorem take_branch a b :
    alike (takeSet (Branch a b)) (Branch (takeSet a) (takeSet b)).
Proof. apply (deliver_join (headView a) (headView b)). Qed.

Definition pushes c := forall f,
    alike (takeSet (wire c f)) (wire c (fun x => takeSet (f x))).
Lemma pushes_branch a b : pushes a -> pushes b -> pushes (Branch a b).
Proof.
  intros A B f. cbn [wire]. eapply alike_trans; [apply take_branch|].
  apply alike_branch; auto.
Qed.
Lemma pushes_scale n c : (n = single \/ n = optional) -> pushes c -> pushes (Scale n c).
Proof.
  intros [->| ->] H f; cbn [wire].
  - rewrite (alike_take _ _ (alike_single _)). eapply alike_trans; [apply H|].
    apply alike_sym,alike_single.
  - rewrite (alike_take _ _ (optional_branch _)).
    eapply alike_trans; [apply take_branch|]. eapply alike_trans; [|apply alike_sym,optional_branch].
    apply alike_branch; [apply H|apply alike_refl].
Qed.
Theorem take_wire a : pushes (takeSet a).
Proof.
  unfold takeSet. destruct (headView a) as [| |s b]; try solve [intro f; apply alike_refl].
  apply pushes_scale; [destruct b; auto|].
  assert (R : forall x, pushes (Read x)) by (intros x f; apply alike_refl).
  parts s; cbn [pickSet pickPart]; auto using pushes_branch.
Qed.

(* This law is specific to the exact-set discipline. It fails at the
   original seven categories. Include local binding and open recursion. *)
Lemma first_bind_once t f :
  first (bind (first t) f) = bind (first t) (fun v => first (f v)).
Proof. destruct t; try reflexivity. unfold first at 2 3. now rewrite !StreamBounds.bind_ret. Qed.
Theorem push_first a b :
  runsSame (One (Then (One a) b)) (Then (One a) (One b)) /\
  (forall q, sameSet q (One (Then (One a) b)) (Then (One a) (One b))) /\
  runsSame (One (LetIn (One a) b)) (LetIn (One a) (One b)) /\
  (forall q, sameSet q (One (LetIn (One a) b)) (LetIn (One a) (One b))).
Proof.
  split; [intros call env v; apply first_bind_once|].
  split; [intros q G x; apply take_wire|].
  split; [intros call env v; apply first_bind_once|].
  intros q G x. exact (take_wire (setCircuit q a G x) (fun y => setCircuit q b (y::G) x)).
Qed.

(* A sure first result after the consumer excludes a normal miss,
   even if earlier producer answers got filtered out. *)
Theorem set_suffix q a b f D x s :
    headView (setCircuit q (Then a f) D x) = Found s true ->
    setCircuit q (One (Then (Or a b) f)) D x = setCircuit q (One (Then a f)) D x /\
    forall call env v, legalFor q call -> map classify env = D -> classify v = x ->
      evalIn call env (One (Then (Or a b) f)) v = evalIn call env (One (Then a f)) v.
Proof.
  intro H. split.
  - change (takeSet (Both (setCircuit q (Then a f) D x) (setCircuit q (Then b f) D x)) =
            takeSet (setCircuit q (Then a f) D x)).
    apply head_same. intro g. cbn [scan]. rewrite <- head_as,H. reflexivity.
  - intros call env v L V X. subst.
    pose proof (proj2 (set_sound q (Then a f) call L env v)
      firstRow ret (fun _ => eq_refl)) as K.
    unfold firstRow in K. rewrite <- (head_as _ Exact),H, bind_identity in K.
    cbn [evalIn] in K |- *. rewrite bind_choice.
    destruct (bind (evalIn call env a v) (evalIn call env f)); try reflexivity. discriminate.
Qed.
Print Assumptions take_branch.
Print Assumptions take_wire.
Print Assumptions push_first.
Print Assumptions set_suffix.
