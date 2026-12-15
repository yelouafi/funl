(* Justify the operations of setReading against traces. Projecting sets
   to individual membership tests lets both readings share the same
   elementary facts about appending, joining and repeating traces. *)
Require Import Safety StreamBounds Review7Checks FilterCoherence.
Require Export ReadingSound SetMeaning.
From Coq Require Import List.

Definition validCell (p : cell) t :=
  describes (fst p) t /\ knows (snd p) t.

Lemma cell_append p r t u :
  validCell p t -> validCell r u -> validCell (plusCell p r) (append t u).
Proof. intros [A B] [C D]. split; [apply choice_ok|apply priority_ok]; assumption. Qed.

Lemma cell_join p r t :
  validCell p t \/ validCell r t -> validCell (joinCell p r) t.
Proof.
  intros [[D H]|[D H]]; split.
  - eapply subsumption; [apply (proj1 (either_bounds _ _))|exact D].
  - apply possible_l, H.
  - eapply subsumption; [apply (proj2 (either_bounds _ _))|exact D].
  - apply possible_r, H.
Qed.

Lemma cell_repeat (P : value -> Prop) p n t f :
    good Any n t -> answers P t -> (forall v, P v -> validCell p (f v)) ->
    validCell (scaleCell n p) (bind t f).
Proof.
  intros G A K. split.
  - assert (D : forall v, P v -> describes (fst p) (f v)) by (intros v V; apply K, V).
    cbn [scaleCell fst]. destruct (fst p); [exact I| |eapply scaled_answers; eauto].
    apply (no_answers (Group Any) (times n zero)).
    + eapply scaled_answers; [exact G|exact A|intros; apply silent_stream; auto].
    + now rewrite times_zero.
  - eapply repeat_ok; [exact G|exact A|intros v V; apply K, V].
Qed.

(* The older seven-category reading also satisfies the laws. *)
Lemma give_cell_sound p t k f : describes p t -> acceptsConsumer validCell k f ->
  validCell (giveCell p k) (bind t f).
Proof.
  intros D K. split.
  - apply feed_ok; [exact D|]. intro v. unfold whole. rewrite entry. apply K.
  - destruct p as [| |c b]; [exact I|destruct D as [->| ->]; simpl; auto|].
    eapply repeat_ok; [exact (proj1 D)|exact (proj2 D)|].
    apply range_ok. intro v. apply K.
Qed.

Theorem ordered_reading_sound : SoundReading orderedReading validCell.
Proof.
  constructor.
  - intros t T. now split.
  - intro t. split; exact I.
  - intro v. change (validCell (atRow initial (classify v)) (ret v)).
    unfold initial. rewrite pack_row. split; [apply just|reflexivity].
  - exact cell_append.
  - exact cell_join.
  - exact cell_repeat.
  - intros p t k f [_ H] K. apply give_cell_sound; [apply know_first,H|exact K].
  - intros p t k f [D _] K. apply give_cell_sound; [apply gather_ok,D|exact K].
  - intros p t k f [D _] K. apply give_cell_sound; [apply ensure_ok,D|exact K].
  - intros p t [D _]. exact D.
Qed.

Definition projectCell g (p : views) : cell :=
  (totalAs g (fst p), firstAs g (snd p)).
Lemma cell_views p t : validViews p t <->
  validCell (projectCell Exact p) t /\
  forall x, validCell (projectCell (mark x) p) (bind t (tagResult x)).
Proof.
  unfold validViews. rewrite !within_iff. unfold supports, validCell, projectCell.
  cbn [fst snd]. rewrite first_project. split.
  - intros [[D T] [H F]]. split; [split; [exact D|now apply know_back]|].
    intro x. split; [apply T|]. apply know_back. rewrite <- first_project, <- tag_first. apply F.
  - intros [[D H] T]. split; split.
    + exact D.
    + intro x. apply T.
    + now apply know_first.
    + intro x. rewrite first_project,tag_first. apply know_first,T.
Qed.

Lemma project_add g p r :
    projectCell g (addViews p r) = plusCell (projectCell g p) (projectCell g r).
Proof.
  apply injective_projections; cbn [projectCell addViews plusCell fst snd].
  - destruct (fst p),(fst r); cbn [addOut totalAs together]; now rewrite ?project_union.
  - destruct (snd p) as [| |s []],(snd r);
      cbn [addFirst firstAs priority]; now rewrite ?project_union.
Qed.
Lemma project_join g p r :
    projectCell g (joinViews p r) = joinCell (projectCell g p) (projectCell g r).
Proof.
  apply injective_projections; cbn [projectCell joinViews joinCell fst snd].
  - destruct (fst p),(fst r); cbn [joinOut totalAs either]; now rewrite ?project_union.
  - destruct (snd p),(snd r); cbn [joinFirst firstAs possibilities]; now rewrite ?project_union.
Qed.
Lemma project_scale g n p :
    projectCell g (scaleViews n p) = scaleCell n (projectCell g p).
Proof. destruct p as [[] []]; reflexivity. Qed.

Lemma views_append p r t u :
  validViews p t -> validViews r u -> validViews (addViews p r) (append t u).
Proof.
  rewrite !cell_views. intros [P T] [Q U]. split.
  - rewrite project_add. now apply cell_append.
  - intro x. rewrite project_add,bind_choice. apply cell_append; auto.
Qed.
Lemma views_join p r t :
  validViews p t \/ validViews r t -> validViews (joinViews p r) t.
Proof.
  rewrite !cell_views. intros [[D H]|[D H]]; split; try intro x;
    rewrite project_join; apply cell_join; auto.
Qed.
Lemma views_repeat (P : value -> Prop) p n t f :
    good Any n t -> answers P t -> (forall v, P v -> validViews p (f v)) ->
    validViews (scaleViews n p) (bind t f).
Proof.
  intros G A K. setoid_rewrite cell_views in K. apply cell_views. split.
  - rewrite project_scale. eapply cell_repeat; [exact G|exact A|intros v V; apply K,V].
  - intro x. rewrite project_scale,bind_group. eapply cell_repeat; [exact G|exact A|].
    intros v V. apply K,V.
Qed.

(* A collector passes its result only to the rows in that result's set. *)
Lemma give_set_sound p t k f :
  within p t -> acceptsConsumer validViews k f -> validViews (giveSet p k) (bind t f).
Proof.
  destruct p as [| |s n].
  - intros. split; exact I.
  - intros [->| ->] _; split; [left|left|right|right]; reflexivity.
  - intros [G A] K. eapply views_repeat; [exact G|exact A|].
    intros v V. cbv beta in V. specialize (K v). destruct (classify v); parts s; try discriminate;
      cbn [pickSet pickPart]; eauto 6 using views_join.
Qed.
Lemma within_assert p t : within p t -> within (assertOut p) (check t).
Proof.
  rewrite !within_iff. intros [D T]. split.
  - rewrite assert_project. now apply ensure_ok.
  - intro x. rewrite assert_project. pose proof (ensure_ok _ _ (T x)) as H.
    destruct t as [| | |v [| | |w r]]; exact H.
Qed.
Lemma within_lift p t : describes p t -> within (liftEffect p) t.
Proof.
  destruct p as [| |c b]; try exact (fun D => D).
  intros [G A]. split; [exact G|]. eapply lift_answers; [|exact A].
  intros v V. unfold hasClass in V.
  destruct c as [[]|[]], (classify v); try discriminate; reflexivity.
Qed.

Theorem set_reading_sound : SoundReading setReading validViews.
Proof.
  constructor.
  - intros t [->| ->]; split; [left|left|right|right]; reflexivity.
  - intro t. split; exact I.
  - intro v. change (validViews (atRow (pack identityView) (classify v)) (ret v)).
    rewrite pack_row. split; (split; [apply ret_good; exact I|]);
      (split; [destruct (classify v); reflexivity|exact I]).
  - exact views_append.
  - exact views_join.
  - exact views_repeat.
  - intros p t k f [_ H] K. apply give_set_sound; assumption.
  - intros p t k f [D _] K. apply give_set_sound; [|exact K].
    apply within_lift,gather_ok. apply within_iff in D. exact (proj1 D).
  - intros p t k f [D _] K. apply give_set_sound; [apply within_assert,D|exact K].
  - intros p t [D _]. apply within_iff in D. exact (proj1 D).
Qed.

Theorem set_judge_direct q env v e k p call f :
    Judge setReading q (map classify env) (classify v) e k p ->
    legalFor q call -> acceptsConsumer validViews k f ->
    validViews p (bind (evalIn call env e v) f).
Proof. intros J L K. exact (judge_sound set_reading_sound J L env v eq_refl eq_refl K). Qed.

Theorem set_typing_direct q G x e r : SetTyped q G x e r ->
  forall call, legalFor q call -> forall env v, Forall2 has G env -> has x v ->
    meets r (evalIn call env e v).
Proof. apply (derivable_sound set_reading_sound). Qed.

Theorem set_recursion_direct q G fixed e : Forall2 has G fixed ->
  SetTyped q G Number e q -> forall depth, legalFor q (runIn fixed depth e).
Proof. apply (derivable_recursion set_reading_sound). Qed.

Print Assumptions ordered_reading_sound.
Print Assumptions set_reading_sound.
Print Assumptions set_judge_direct.
Print Assumptions set_typing_direct.
Print Assumptions set_recursion_direct.
