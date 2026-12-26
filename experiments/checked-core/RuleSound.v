(* An approved library keeps every promise. Each run ends without a fault,
   has as many answers as declared, and each answer has the stated facts. *)
Require Export RuleChecker.
Import ListNotations.

Lemma lookup_sound {A B} (R:A -> B -> Prop) (xs:list A) (ys:list B) i m :
  Forall2 R xs ys -> nth_error xs i = Some m -> exists f, nth_error ys i = Some f /\ R m f.
Proof.
  intros H. revert i. induction H; intros [|i] E; simpl in *; try discriminate; eauto.
  inversion E; subst. eauto.
Qed.
Lemma enter_view {X} (f:X -> kind) xs i : enter (view f xs) i = option_map f (enter xs i).
Proof. unfold enter,view. now rewrite <- (map_nth (option_map f) xs None i). Qed.

Definition denotes n f v :=
  sort f = typeOf v /\
  match form f with Any => True | Empty => size v = 0 | Full => size v <> 0 end /\
  match below f with Some k => size v + k <= n | None => True end.
Definition agrees n (f:option info) (v:option value) :=
  match f,v with None,None => True | Some f,Some v => denotes n f v | _,_ => False end.
Definition models n (s:facts) (u:frame value) := forall i, agrees n (s i) (u i).
Definition within (r:range) n :=
  fst r <= n /\ match snd r with Some h => n <= h | None => True end.
(* A verdict judges a whole run. A refusal says nothing. *)
Definition sat {X} (Q:X -> Prop) (v:verdict) (t:trace X) :=
  match v with
  | None => True
  | Some r => (forall e, In e t -> exists x, e = Answer x /\ Q x) /\ within r (length t)
  end.

Section Counting.
Context {X:Type} (Q:X -> Prop).
Lemma sat_none : sat Q none [].
Proof. split; [intros e []|split; simpl; lia]. Qed.
Lemma sat_one x : Q x -> sat Q one (ret x).
Proof. intro H. split; [intros e [<-|[]]; eauto|split; simpl; lia]. Qed.
Lemma sat_plus a b t u : sat Q a t -> sat Q b u -> sat Q (plus a b) (t++u).
Proof.
  destruct a as [[l h]|],b as [[l' h']|]; try (intros; exact I).
  intros [A [L H]] [B [L' H']]. split.
  - intros e E. apply in_app_or in E as [E|E]; auto.
  - rewrite app_length. split; simpl in *; [lia|]. destruct h,h'; simpl; auto; lia.
Qed.
Lemma sat_left a b t : sat Q a t -> sat Q (join a b) t.
Proof.
  destruct a as [[l h]|],b as [[l' h']|]; try (intros; exact I).
  intros [A [L H]]. split; auto. split; simpl in *; [lia|]. destruct h,h'; simpl; auto; lia.
Qed.
Lemma sat_right a b t : sat Q b t -> sat Q (join a b) t.
Proof.
  destruct a as [[l h]|],b as [[l' h']|]; try (intros; exact I).
  intros [A [L H]]. split; auto. split; simpl in *; [lia|]. destruct h,h'; simpl; auto; lia.
Qed.
Lemma sat_maybe a t : sat Q a t -> sat Q (maybe a) t.
Proof. apply sat_right. Qed.
Lemma sat_nothing a : sat Q (maybe a) [].
Proof. apply sat_left,sat_none. Qed.
End Counting.
Lemma sat_each {X Y} (P:X -> Prop) (Q:Y -> Prop) r a t K :
  sat P (Some r) t -> (forall x, P x -> sat Q a (K x)) -> sat Q (each r a) (bind t K).
Proof.
  destruct a as [[l h]|]; [|intros; exact I].
  destruct r as [l0 h0]. intros [A [L H]] S.
  assert (B : (forall e, In e (bind t K) -> exists x, e = Answer x /\ Q x) /\
              length t * l <= length (bind t K) /\
              match h with Some b => length (bind t K) <= length t * b | None => True end).
  { clear L H. induction t as [|e t IH].
    - simpl. repeat split; [intros e []|lia|destruct h; auto].
    - destruct (A e (or_introl eq_refl)) as [x [-> Px]].
      destruct (IH (fun e E => A e (or_intror E))) as [B [C D]].
      destruct (S x Px) as [F [G J]]. simpl in *. rewrite app_length. split; [|split].
      + intros e E. apply in_app_or in E as [E|E]; auto.
      + lia.
      + destruct h; auto; lia. }
  destruct B as [B [C D]]. split; [exact B|]. simpl in *. split; simpl.
  - nia.
  - destruct h0 as [h0|],h as [h|]; simpl; auto.
    + destruct h0,h; simpl; nia.
    + destruct h0; auto. destruct t; [simpl; lia|simpl in H; lia].
    + destruct h; auto. nia.
Qed.
Lemma bind_assoc {X Y Z} (t:trace X) (f:X -> trace Y) (g:Y -> trace Z) :
  bind (bind t f) g = bind t (fun x => bind (f x) g).
Proof.
  induction t as [|[x| |] t IH]; simpl; auto; unfold bind in *.
  - now rewrite flat_map_app,IH.
  - now rewrite IH.
  - now rewrite IH.
Qed.
Lemma bind_app {X Y} (t u:trace X) (f:X -> trace Y) : bind (t++u) f = bind t f ++ bind u f.
Proof. apply flat_map_app. Qed.
Lemma bind_ret {X Y} (x:X) (f:X -> trace Y) : bind (ret x) f = f x.
Proof. apply app_nil_r. Qed.

(* What the checker knows about a frame *)
Lemma same_fresh n s u i : models n s u -> fresh s i = fresh u i.
Proof. intro M. specialize (M i). unfold fresh. destruct (s i),(u i); auto; contradiction. Qed.
Lemma same_known n s u i : models n s u -> known s i = known u i.
Proof. intro M. unfold known. now rewrite (same_fresh n s u i M). Qed.
Lemma same_ready n s u e : models n s u -> ready s e = ready u e.
Proof. intro M. destruct e; simpl; now rewrite ?(same_known n s u _ M). Qed.
Lemma same_pick n s u es : models n s u -> pick s es = pick u es.
Proof.
  intro M. induction es as [|e es IH]; simpl; auto. now rewrite (same_ready n s u e M),IH.
Qed.
Lemma same_separated n s u ids : models n s u -> separated s ids = separated u ids.
Proof.
  intro M. unfold separated. f_equal. induction ids as [|i ids IH]; simpl; auto.
  now rewrite (same_fresh n s u i M),IH.
Qed.
Lemma same_kinds n s u ids : models n s u -> view sort (load s ids) = view typeOf (load u ids).
Proof.
  intro M. unfold view,load. rewrite !map_map. apply map_ext. intro i. specialize (M i).
  destruct (s i),(u i); simpl in *; try contradiction; auto. f_equal. apply M.
Qed.
Lemma write_both n s u i f v :
  models n s u -> denotes n f v -> models n (write s i f) (write u i v).
Proof. intros M D j. unfold write. destruct (i =? j); [exact D|apply M]. Qed.
(* A better fact about a value that is already known *)
Lemma refine n s u i f v :
  models n s u -> u i = Some v -> denotes n f v -> models n (write s i f) u.
Proof.
  intros M E D j. unfold write. destruct (i =? j) eqn:B; [|apply M].
  apply Nat.eqb_eq in B. subst. now rewrite E.
Qed.
Lemma describes n v : denotes n (describe v) v.
Proof. unfold describe,denotes. destruct (size v) eqn:E; simpl; repeat split; auto; lia. Qed.
Lemma meet_denotes n f g v e : denotes n f v -> denotes n g v ->
  meetForm (form f) (form g) = Some e ->
  denotes n (Info (sort g) e (meetBelow (below f) (below g))) v.
Proof.
  intros [A [B C]] [A' [B' C']] E. unfold denotes; simpl. repeat split; auto.
  - destruct (form f),(form g); inversion E; subst; auto.
  - destruct (below f),(below g); simpl; auto; lia.
Qed.
Lemma meet_conflict n f g v : denotes n f v -> denotes n g v ->
  meetForm (form f) (form g) <> None.
Proof. intros [_ [B _]] [_ [B' _]]. destruct (form f),(form g); simpl; congruence. Qed.
Lemma both_empty v w : typeOf v = typeOf w -> size v = 0 -> size w = 0 -> v = w.
Proof. destruct v as [|[]],w as [|[]]; simpl; congruence. Qed.

Lemma learn_sound {X} (Q:X -> Prop) n s u i f v k K :
  models n s u -> denotes n f v ->
  (forall s' u' m, models n s' u' -> extends u u' -> u' i = Some v -> denotes n m v ->
     sat Q (k s' m) (K u')) ->
  sat Q (learn s i f k) (bind (setVar u i v) K).
Proof.
  intros M D H. pose proof (M i) as Mi. unfold learn,setVar.
  destruct (s i) as [g|],(u i) as [w|] eqn:E; try contradiction.
  - destruct (kindEq _ _) as [Eq|]; [|exact I].
    simpl in Mi. destruct (valueEq w v) as [->|N].
    + rewrite bind_ret.
      destruct (meetForm _ _) as [e|] eqn:F; [|now apply (meet_conflict n) with (v:=v) in F].
      pose proof (meet_denotes n g f v e Mi D F) as G.
      assert (S : sat Q (k (write s i (Info (sort f) e (meetBelow (below g) (below f))))
                           (Info (sort f) e (meetBelow (below g) (below f)))) (K u)).
      { apply H; auto. - now apply refine with v. - unfold extends; auto. }
      destruct (certain _ _); auto using sat_maybe.
    + simpl. destruct (meetForm _ _) as [e|]; [|apply sat_none].
      destruct (certain _ _) eqn:C; [|apply sat_nothing].
      exfalso. apply N. destruct Mi as [A [B _]],D as [A' [B' _]].
      destruct (form g),(form f); try discriminate. apply both_empty; congruence.
  - rewrite bind_ret. apply H; auto.
    + now apply write_both.
    + now apply new_slot.
    + unfold write. now rewrite Nat.eqb_refl.
Qed.
Lemma kind_of_info n f v : denotes n f v -> typeOf v = sort f.
Proof. intros [H _]. auto. Qed.
Lemma foresee_sound {X} (Q:X -> Prop) n s u e k K :
  models n s u -> (forall s' u', models n s' u' -> sat Q (k s') (K u')) ->
  sat Q (foresee e s k) (bind (enact e u) K).
Proof.
  intros M H. destruct e as [x y|x v|z h t|x y z|x yes]; cbn [foresee enact].
  - unfold equate. pose proof (M x) as Mx. pose proof (M y) as My.
    destruct (s x) as [f|],(u x) as [v|] eqn:Ux; try contradiction.
    + apply learn_sound with n; auto. intros s' u' m M' E' _ D.
      apply H. apply refine with v; auto.
    + destruct (s y) as [f|],(u y) as [v|]; try contradiction; [|exact I].
      apply learn_sound with n; auto.
  - apply learn_sound with n; auto using describes.
  - pose proof (M z) as Mz.
    destruct (s z) as [[d e b]|] eqn:Sz,(u z) as [v|] eqn:Uz; try contradiction.
    + destruct d; [exact I|].
      destruct Mz as [T [F B]]. simpl in T,F,B. destruct v as [a|xs]; [discriminate|].
      destruct xs as [|a xs].
      { simpl. destruct e; [apply sat_nothing|apply sat_none|simpl in F; congruence]. }
      assert (S : sat Q (learn (write s z (Info Tuple Full b)) h (anything Number) (fun u _ =>
                  learn u t (Info Tuple Any (up b)) (fun w _ => k w)))
          (bind (bind (setVar u h (Num a)) (fun r => setVar r t (Tup xs))) K)).
      { rewrite bind_assoc. apply learn_sound with n.
        - apply refine with (Tup (a::xs)); auto. repeat split; simpl; auto.
        - repeat split.
        - intros s' u' m M' _ _ _. apply learn_sound with n; auto.
          repeat split; simpl. destruct b; simpl in *; auto; lia. }
      destruct e; [apply sat_maybe; exact S|simpl in F; discriminate|exact S].
    + pose proof (M h) as Mh. pose proof (M t) as Mt.
      destruct (s h) as [[[|] eh bh]|],(s t) as [[[|] et bt]|]; try exact I.
      destruct (u h) as [[a|]|]; try contradiction; try (destruct Mh as [C _]; discriminate).
      destruct (u t) as [[|xs]|]; try contradiction; try (destruct Mt as [C _]; discriminate).
      unfold setVar. rewrite Uz,bind_ret. apply H,write_both; auto.
      destruct Mt as [_ [_ B]]. simpl in B. repeat split; simpl; [lia|].
      destruct bt as [[|b]|]; simpl; auto; lia.
  - pose proof (M x) as Mx. pose proof (M y) as My.
    destruct (s x) as [[[|] ex bx]|],(s y) as [[[|] ey by']|]; try exact I.
    destruct (u x) as [[a|]|]; try contradiction; try (destruct Mx as [C _]; discriminate).
    destruct (u y) as [[b|]|]; try contradiction; try (destruct My as [C _]; discriminate).
    apply learn_sound with n; auto.
    destruct Mx as [_ [A _]],My as [_ [B _]]. simpl in A,B. repeat split; simpl.
    destruct ex,ey; simpl; auto; lia.
  - pose proof (M x) as Mx.
    destruct (s x) as [[[|] ex bx]|]; try exact I.
    destruct (u x) as [[a|]|] eqn:Ux; try contradiction; try (destruct Mx as [C _]; discriminate).
    destruct Mx as [_ [A B]]. simpl in A,B.
    assert (S : (a =? 0) = yes -> sat Q (k (write s x (Info Number (if yes then Empty else Full) bx))) (K u)).
    { intro E. apply H. apply refine with (Num a); auto. repeat split; simpl; auto.
      destruct yes; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; auto. }
    destruct (a =? 0) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E];
      destruct ex,yes; simpl in *; try contradiction; try lia; rewrite ?app_nil_r;
      auto using sat_maybe,sat_nothing; exact (sat_none Q).
Qed.
Lemma settling_sound {X} (Q:X -> Prop) n k K fuel : 
  (forall s u es, models n s u -> sat Q (k (s,es)) (K (u,es))) ->
  forall s u es, models n s u -> sat Q (settling fuel s es k) (bind (settle fuel u es) K).
Proof.
  intro H. induction fuel as [|fuel IH]; intros s u es M; cbn [settling settle].
  - rewrite bind_ret. auto.
  - rewrite (same_pick n s u es M). destruct (pick u es) as [[e rest]|].
    + rewrite bind_assoc. apply foresee_sound with n; auto.
    + rewrite bind_ret. auto.
Qed.
Lemma split_sound {X} (Q:X -> Prop) n u t k xs :
  (forall s, models n s u -> sat Q (k s) t) ->
  forall s, models n s u -> sat Q (split xs s k) t.
Proof.
  intro H. induction xs as [|x xs IH]; intros s M; cbn [split]; auto.
  pose proof (M x) as Mx. destruct (s x) as [[d [] b]|]; auto.
  destruct (u x) as [v|] eqn:E; [|contradiction]. destruct Mx as [A [_ B]]. simpl in A,B.
  destruct (Nat.eq_dec (size v) 0) as [Z|Z].
  - apply sat_left,IH. apply refine with v; auto. repeat split; auto.
  - apply sat_right,IH. apply refine with v; auto. repeat split; auto.
Qed.

(* Calls *)
Definition accepts m xs := view typeOf xs = wants m.
Definition rankOf m (xs:row) :=
  match measure m with
  | Some j => match enter xs j with Some v => size v | None => 0 end
  | None => 0
  end.
Definition holds n p (x:option value) :=
  match p,x with
  | In_ _,Some _ => True | Out f,Some v => denotes n f v | _,None => False
  end.
Definition returns m n (t:trace row) :=
  sat (Forall2 (holds n) (places m)) (Some (rangeOf (gives m))) t.
Definition implements (ms:interface) (f:proc) :=
  forall m xs, In m ms -> accepts m xs -> returns m (rankOf m xs) (f xs).
Definition recursiveAt n (ms:interface) (f:proc) :=
  forall m xs, In m ms -> accepts m xs -> rankOf m xs < n -> returns m (rankOf m xs) (f xs).

Lemma shift_sound n n' d f v :
  denotes n' f v -> (forall a, d = Some a -> n' + a <= n) -> denotes n (shift d f) v.
Proof.
  intros [A [B C]] D. repeat split; auto. unfold shift; simpl.
  destruct d as [a|],(below f) as [b|]; auto. specialize (D a eq_refl). lia.
Qed.
(* An input of the promise is known before the call *)
Definition supplied (u:frame value) i p :=
  match p with In_ _ => fresh u i = false | Out _ => True end.
Lemma supplied_write u ids ps i v :
  Forall2 (supplied u) ids ps -> Forall2 (supplied (write u i v)) ids ps.
Proof.
  intro H. induction H as [|j p ids ps J _ IH]; constructor; auto.
  destruct p; simpl in *; auto. unfold fresh,write in *. now destruct (i =? j).
Qed.
Lemma supplies n s u ids ps : models n s u ->
  view sort (load s ids) = map given ps -> Forall2 (supplied u) ids ps.
Proof.
  intro M. revert ps. induction ids as [|i ids IH]; intros [|p ps] E; simpl in *;
    try discriminate; constructor.
  - injection E as E _. destruct p; simpl in *; auto. rewrite <- (same_fresh n s u i M).
    unfold fresh. now destruct (s i).
  - apply IH. now injection E.
Qed.
Lemma save_sound n n' d ids ps : forall s u r,
  models n s u -> (forall a, d = Some a -> n' + a <= n) ->
  Forall2 (supplied u) ids ps -> Forall2 (holds n') ps r ->
  models n (save s ids (map (fun p => match p with In_ _ => None
     | Out f => Some (shift d f) end) ps)) (save u ids r).
Proof.
  revert ps. induction ids as [|i ids IH]; intros ps s u r M D E F;
    inversion E as [|? p ? ps' Ep Es]; subst; [exact M|].
  inversion F as [|? x ? r' Hp Hr]; subst.
  destruct p as [k|f],x as [v|]; try contradiction; simpl in *.
  - rewrite Ep. now apply IH.
  - rewrite (same_fresh n s u i M). destruct (fresh u i); [|now apply IH].
    apply IH; auto using supplied_write. apply write_both; auto. now apply shift_sound with n'.
Qed.
Lemma enter_load n s u args i : models n s u ->
  agrees n (enter (load s args) i) (enter (load u args) i).
Proof.
  intro M. revert i. induction args as [|x args IH]; intros [|i]; simpl; auto; try exact I; [apply M|apply IH].
Qed.
Lemma distance_sound n s u args m a : models n s u ->
  distance m (load s args) = Some a -> rankOf m (load u args) + a <= n.
Proof.
  intros M. unfold distance,rankOf. destruct (measure m) as [i|]; [|discriminate].
  pose proof (enter_load n s u args i M) as R.
  destruct (enter (load s args) i),(enter (load u args) i); try contradiction; try discriminate.
  intro E. destruct R as [_ [_ B]]. now rewrite E in B.
Qed.
Lemma asking_sound {X} (Q:X -> Prop) n ms fs f lib who args s u es k K :
  recursiveAt n ms f -> Forall2 implements fs lib -> models n s u ->
  (forall s u es, models n s u -> sat Q (k (s,es)) (K (u,es))) ->
  sat Q (asking ms fs who args (s,es) k) (bind (ask f lib who args (u,es)) K).
Proof.
  intros D L M H. unfold asking,ask.
  destruct (select ms fs who) as [ls|] eqn:E; [|exact I].
  rewrite <- (same_separated n s u args M).
  destruct (separated s args); [|destruct (select f lib who); exact I].
  destruct (find _ _) as [m|] eqn:F; [|exact I].
  apply find_some in F as [J F]. unfold fits in F.
  destruct (kindsEq _ _) as [W|]; [|discriminate].
  assert (A : accepts m (load u args)).
  { unfold accepts. now rewrite <- (same_kinds n s u args M). }
  assert (R : exists p, select f lib who = Some p /\
                returns m (rankOf m (load u args)) (p (load u args))).
  { destruct who as [|i].
    - inversion E; subst. exists f. split; auto. apply D; auto.
      simpl in F. destruct (distance m (load s args)) as [[|a]|] eqn:G; try discriminate.
      pose proof (distance_sound _ _ _ _ _ _ M G). lia.
    - destruct (lookup_sound _ _ _ i _ L E) as [p [P T]]. exists p. split; [exact P|apply T;auto]. }
  destruct R as [p [P R]]. rewrite P,bind_assoc.
  eapply sat_each; [exact R|]. intros r S. unfold waking,wake.
  apply settling_sound with n; auto. unfold results.
  apply save_sound with (rankOf m (load u args)); auto.
  - intros a. now apply distance_sound.
  - eapply supplies; eauto.
Qed.

(* Every path of the body is judged together with the work after it. *)
Theorem judge_sound {X} (Q:X -> Prop) n ms fs f lib g :
  recursiveAt n ms f -> Forall2 implements fs lib ->
  forall s u es k K, models n s u ->
  (forall s u es, models n s u -> sat Q (k (s,es)) (K (u,es))) ->
  sat Q (judge ms fs g (s,es) k) (bind (solve f lib g (u,es)) K).
Proof.
  intros D L. induction g; intros s u es k K M H; cbn [judge solve].
  - rewrite bind_ret. auto.
  - apply sat_none.
  - apply settling_sound with n; auto.
  - rewrite bind_app. apply split_sound with n u; auto. intros. apply sat_plus; auto.
  - rewrite bind_assoc. apply IHg1; auto.
  - apply asking_sound with n; auto.
Qed.

Lemma implies_sound n f g v : implies f g = true -> denotes n f v -> denotes n g v.
Proof.
  unfold implies. rewrite !andb_true_iff. intros [[A B] C] [D [E F]].
  destruct (kindEq _ _) as [K|]; [|discriminate]. repeat split; [congruence| |].
  - destruct (form g),(form f); auto; discriminate.
  - destruct (below g),(below f); auto; try discriminate. apply Nat.leb_le in C. lia.
Qed.
Lemma finish_sound n m s u es : models n s u ->
  sat (Forall2 (holds n) (places m)) (finish m (s,es)) (leave (length (places m)) (u,es)).
Proof.
  intro M. unfold finish,leave. simpl. destruct es; [|exact I].
  destruct (forallb _ _) eqn:F; [|exact I].
  assert (G : existsb (fresh u) (params (length (places m))) = false /\
              Forall2 (holds n) (places m) (load u (params (length (places m))))).
  { revert F. unfold params. generalize 0 as z. induction (places m) as [|p ps IH]; intro z.
    - split; [reflexivity|constructor].
    - cbn [length seq combine forallb fst snd load map existsb]. rewrite andb_true_iff.
      intros [A B]. destruct (IH _ B) as [C E]. unfold load in E. rewrite C.
      pose proof (M z) as Mz. unfold delivers in A. unfold fresh.
      destruct p as [k|g],(s z) as [f|],(u z) as [v|] eqn:U; try contradiction; try discriminate;
        (split; [reflexivity|constructor; auto]); simpl; auto.
      now apply implies_sound with f. }
  destruct G as [G H]. unfold complete. rewrite G. now apply sat_one.
Qed.
Lemma starts_sound m xs : accepts m xs -> models (rankOf m xs) (starts m) (enter xs).
Proof.
  unfold accepts. intros E i. unfold starts. rewrite <- E,enter_view.
  destruct (enter xs i) as [v|] eqn:H; [|exact I]. repeat split; simpl.
  unfold rankOf. destruct (measure m) as [j|]; auto.
  destruct (i =? j) eqn:B; auto. apply Nat.eqb_eq in B. subst. rewrite H. lia.
Qed.
Lemma inside_sound a b n : inside a b = true -> within a n -> within b n.
Proof.
  unfold inside,within. rewrite andb_true_iff. intros [A B] [C D]. apply Nat.leb_le in A.
  split; [lia|]. destruct (snd a),(snd b); auto; try discriminate. apply Nat.leb_le in B. lia.
Qed.
Lemma enough m xs : rankOf m xs <= biggest xs.
Proof.
  unfold rankOf,enter. destruct (measure m) as [i|]; [|lia].
  revert i. induction xs as [|[v|] xs IH]; intros [|i]; simpl; try lia; specialize (IH i); lia.
Qed.
(* A call may use every promise of the relation on a smaller measure. *)
Theorem attempt_sound ms fs lib g fuel :
  Forall2 implements fs lib -> forallb (keeps ms fs g) ms = true ->
  forall m xs, In m ms -> accepts m xs -> rankOf m xs < fuel ->
    returns m (rankOf m xs) (attempt lib g fuel xs).
Proof.
  intros L C. rewrite forallb_forall in C.
  induction fuel as [|k IH]; intros m xs J A B; [lia|].
  assert (D : recursiveAt (rankOf m xs) ms (attempt lib g k)).
  { intros m' ys U Y R. apply IH; auto; lia. }
  specialize (C _ J). unfold keeps in C.
  assert (W : length xs = length (places m)).
  { apply (f_equal (@length _)) in A. unfold view,wants in A. now rewrite !map_length in A. }
  cbn [attempt]. rewrite W.
  pose proof (judge_sound (Forall2 (holds (rankOf m xs)) (places m)) _ _ _ _ _ g D L
    _ _ [] (finish m) (leave (length (places m))) (starts_sound m xs A)
    (fun s u es M => finish_sound _ m s u es M)) as S.
  destruct (judge _ _ _ _ _) as [r|]; [|discriminate].
  destruct S as [S T]. split; [exact S|]. now apply inside_sound with r.
Qed.
Theorem approve_sound fs lib d ms :
  Forall2 implements fs lib -> approve fs d = Some ms -> implements ms (answer lib (body d)).
Proof.
  intros L. unfold approve. destruct (_ && _) eqn:C; [|discriminate].
  intros [= E]. rewrite E in C. rewrite !andb_true_iff in C. destruct C as [_ C].
  intros m xs J A. apply attempt_sound with ms fs; auto.
  - rewrite forallb_forall in *. intros x X. specialize (C x X).
    now apply andb_true_iff in C as [_ C].
  - pose proof (enough m xs). lia.
Qed.
Theorem library_keeps ds : forall lib,
  interfaces ds = Some lib -> Forall2 implements lib (connect (map body ds)).
Proof.
  induction ds as [|d ds IH]; intros lib E; simpl in E; [inversion E; constructor|].
  destruct (interfaces ds) as [fs|]; [|discriminate].
  destruct (approve fs d) as [ms|] eqn:A; [|discriminate]. inversion E; subst.
  specialize (IH _ eq_refl). constructor; auto. now apply (approve_sound fs).
Qed.
(* The promises of an approved relation, with the tests that were found *)
Definition offered ds i := match interfaces ds with
  | Some lib => nth i lib [] | None => [] end.
Theorem promises_kept ds i m xs :
  In m (offered ds i) -> accepts m xs -> returns m (rankOf m xs) (runs ds i xs).
Proof.
  unfold offered. destruct (interfaces ds) as [lib|] eqn:E; [|intros []].
  intros J A. pose proof (library_keeps _ _ E) as L.
  destruct (nth_error lib i) as [ms|] eqn:N.
  - destruct (lookup_sound _ _ _ _ _ L N) as [p [P T]].
    pose proof (nth_error_nth _ _ (@nil promise) N) as Z.
    assert (J' : In m ms) by (rewrite <- Z; exact J).
    unfold runs,request. rewrite (nth_error_nth _ _ missing P). now apply T.
  - apply nth_error_None in N. rewrite nth_overflow in J by assumption. destruct J.
Qed.
Lemma approve_offers fs d ms m : approve fs d = Some ms -> In m (promises d) -> In m ms.
Proof.
  unfold approve. destruct (_ && _); [|discriminate]. intros [= <-] H.
  unfold withTests. apply in_or_app. auto.
Qed.
(* What the author declared is offered. *)
Theorem declared_offered ds i d m :
  approved ds = true -> nth_error ds i = Some d -> In m (promises d) -> In m (offered ds i).
Proof.
  unfold approved,offered. destruct (interfaces ds) as [lib|] eqn:E; [|discriminate].
  intros _. revert i lib E. induction ds as [|d' ds IH]; intros [|i] lib E D J;
    simpl in D,E; try discriminate; destruct (interfaces ds) as [fs|]; try discriminate;
    destruct (approve fs d') as [ms|] eqn:A; try discriminate; inversion E; subst.
  - inversion D; subst. eapply approve_offers; eauto.
  - eapply (IH i fs); eauto.
Qed.
Print Assumptions judge_sound.
Print Assumptions promises_kept.
Print Assumptions declared_offered.
