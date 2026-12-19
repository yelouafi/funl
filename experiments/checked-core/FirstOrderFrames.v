Require Export FirstOrderChecker.
Import ListNotations.

(* An error in the analysis supplies no information. The final check
   requires every abstract result to be a complete, well-typed answer. *)
Definition covers {A B} (R:A -> B -> Prop) (p:trace A) (q:trace B) :=
  forall y, In y q -> exists x, In x p /\
    match x,y with
    | Answer a,Answer b => R a b
    | Answer _,_ => False
    | _,_ => True
    end.
Section Traces.
Context {A B:Type} {R:A -> B -> Prop}.
Lemma covers_empty p : covers R p [].
Proof. intros y H; contradiction. Qed.
Lemma covers_error q : covers R [Fault] q.
Proof. intros y H. exists Fault. split; [now left|exact I]. Qed.
Lemma covers_return a b : R a b -> covers R (ret a) (ret b).
Proof. intros H y [<-|[]]. exists (Answer a). split; [now left|exact H]. Qed.
Lemma covers_choice p q u v :
  covers R p q -> covers R u v -> covers R (p++u) (q++v).
Proof.
  intros P Q y I. apply in_app_or in I as [I|I];
    [destruct (P _ I) as [x [X H]]|destruct (Q _ I) as [x [X H]]];
    exists x; split; auto; apply in_or_app; auto.
Qed.
Lemma covers_bind {C D} (S:C -> D -> Prop) p q f g :
  covers R p q -> (forall a b, R a b -> covers S (f a) (g b)) ->
  covers S (bind p f) (bind q g).
Proof.
  intros P K y Y. apply in_flat_map in Y as [z [Z Y]].
  destruct (P _ Z) as [[a| |] [X H]].
  - destruct z as [b| |]; try contradiction.
    destruct (K a b H y Y) as [x [F G]].
    exists x. split; auto. apply in_flat_map. exists (Answer a). auto.
  - exists Fault. split; [apply in_flat_map; exists Fault; split; [assumption|now left]|exact I].
  - exists Limit. split; [apply in_flat_map; exists Limit; split; [assumption|now left]|exact I].
Qed.
End Traces.

Definition denotes n t v :=
  match t,v with
  | Numeric, Num _ => True
  | Sequence Unknown,Tup _ => True
  | Sequence Entry,Tup xs => length xs = n
  | Sequence Smaller,Tup xs => length xs < n
  | _,_ => False
  end.
Definition slot n t v :=
  match t,v with
  | None,None => True
  | Some a,Some b => denotes n a b
  | _,_ => False
  end.
Definition models n (a:context) (s:frame value) := forall i, slot n (a i) (s i).
Lemma erase_tag n t v : denotes n t v -> forget t = typeOf v.
Proof. destruct t as [|[]],v; simpl; tauto || congruence. Qed.
Lemma plain_tag n v : denotes n (plain (typeOf v)) v.
Proof. destruct v; exact I. Qed.
Lemma same_kind n t v : slot n t v -> option_map forget t = option_map typeOf v.
Proof.
  destruct t,v; simpl; try contradiction; auto. intro H. f_equal. eapply erase_tag; eauto.
Qed.
Lemma write_models n a s i t v :
  models n a s -> denotes n t v -> models n (write a i t) (write s i v).
Proof. intros M D j. unfold write. destruct (i =? j); [exact D|apply M]. Qed.
Lemma accept_sound n a s i t v :
  models n a s -> denotes n t v ->
  covers (models n) (accept a i t) (setVar s i v).
Proof.
  intros M D. specialize (M i) as B. unfold accept,setVar.
  destruct (a i) as [u|], (s i) as [w|]; try contradiction.
  - destruct (kindEq _ _); [destruct (valueEq _ _)|]; auto using covers_return,covers_empty,covers_error.
  - apply covers_return,write_models; auto.
Qed.
Lemma expose_sound n a s z h t : models n a s ->
  covers (models n) (openCons a z h t) (expose s z h t).
Proof.
  intro M. specialize (M z) as Z. unfold openCons,expose.
  destruct (a z) as [[|[]]|],(s z) as [[k|xs]|]; try contradiction;
    try apply covers_error; try (apply covers_return;assumption).
  all: destruct xs as [|b xs]; [apply covers_empty|].
  all: eapply covers_bind; [apply accept_sound; [exact M|exact I]|].
  all: intros u v P; apply accept_sound; [exact P|].
  all: simpl in *; auto; lia.
Qed.
Lemma build_sound n a s z h t : models n a s ->
  covers (models n) (closeCons a z h t) (build s z h t).
Proof.
  intro M. specialize (M h) as H. specialize (M t) as T.
  unfold closeCons,build.
  destruct (a h) as [[|r]|],(a t) as [[|[]]|]; try apply covers_error.
  all: destruct (s h) as [[|]|],(s t) as [[|]|]; try contradiction.
  all: apply accept_sound; [exact M|exact I].
Qed.
Lemma inspect_sound n a s op : models n a s ->
  covers (models n) (inspect op a) (perform op s).
Proof.
  intro M. destruct op as [x y|x v|x y z|x test]; cbn [inspect perform equate].
  - unfold equate. specialize (M x) as X. specialize (M y) as Y.
    destruct (a x),(s x); try contradiction; [apply accept_sound;auto|].
    destruct (a y),(s y); try contradiction; [apply accept_sound;auto|apply covers_error].
  - apply accept_sound; auto using plain_tag.
  - specialize (M x) as X. specialize (M y) as Y.
    destruct (a x) as [[|]|],(a y) as [[|]|]; try apply covers_error.
    destruct (s x) as [[|]|],(s y) as [[|]|]; try contradiction.
    apply accept_sound; [exact M|exact I].
  - specialize (M x) as X. destruct (a x) as [[|]|]; try apply covers_error.
    destruct (s x) as [[k|]|]; try contradiction.
    destruct (Bool.eqb _ _); auto using covers_return,covers_empty.
Qed.

Lemma same_load n a s ids : models n a s ->
  view forget (load a ids) = view typeOf (load s ids).
Proof.
  intro M. unfold view, load. rewrite !map_map. apply map_ext. intro i.
  apply (same_kind n),M.
Qed.
Lemma same_fresh n a s i : models n a s -> fresh a i = fresh s i.
Proof.
  intro M. specialize (M i). unfold fresh. destruct (a i),(s i);auto;contradiction.
Qed.
Lemma separated_agree n a s ids : models n a s -> separated a ids = separated s ids.
Proof.
  intro M. unfold separated. f_equal. induction ids as [|i ids IH]; simpl; auto.
  now rewrite (same_fresh n a s i M),IH.
Qed.
Lemma save_models n a s ids ts vs : models n a s ->
  view typeOf vs = ts ->
  models n (save a ids (map (option_map plain) ts)) (save s ids vs).
Proof.
  intros M <-. revert a s vs M. induction ids as [|i ids IH]; intros a s [|[v|] vs] M;
    simpl; auto. apply IH. rewrite (same_fresh n a s i M).
  destruct (fresh s i); auto using write_models,plain_tag.
Qed.
Lemma enter_view {X} (f:X -> kind) xs i :
  enter (view f xs) i = option_map f (enter xs i).
Proof.
  unfold enter,view. rewrite <- (map_nth (option_map f) xs None i). reflexivity.
Qed.
Definition accepts m xs := view typeOf xs = inputs m.
Definition rankOf (m:mode) (xs:row) :=
  match driver m with
  | Some j => match enter xs j with Some (Tup t) => length t | _ => 0 end
  | None => 0
  end.
Lemma initial_sound m xs : accepts m xs ->
  models (rankOf m xs) (initial m) (enter xs).
Proof.
  unfold accepts. intros E i. unfold initial. rewrite <- E, enter_view.
  destruct (enter xs i) as [[k|t]|] eqn:H; try exact I.
  unfold rankOf. destruct (driver m) as [j|]; [|exact I].
  destruct (i =? j) eqn:B; [|exact I]. apply Nat.eqb_eq in B. subst. now rewrite H.
Qed.
Lemma models_enter n a s args :
  models n a s -> models n (enter (load a args)) (enter (load s args)).
Proof.
  intros M. induction args as [|x ids IH]; intros [|i]; try exact I; [apply M|apply IH].
Qed.
Lemma smaller_call n m a s args : models n a s ->
  descent m (load a args) = true -> rankOf m (load s args) < n.
Proof.
  intros M. unfold descent,rankOf. destruct (driver m) as [j|]; [|discriminate].
  pose proof (models_enter n a s args M j) as R.
  destruct (enter (load a args) j) as [[|[]]|]; try discriminate.
  destruct (enter (load s args) j) as [[|]|]; try contradiction. auto.
Qed.
Lemma rank_bound m xs : rankOf m xs <= largest xs.
Proof.
  unfold rankOf, enter. destruct (driver m) as [i|]; [|lia].
  revert i. induction xs as [|[[a|t]|] xs IH]; intros [|i]; simpl; try lia;
    specialize (IH i); lia.
Qed.
