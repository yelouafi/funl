(* A symbolic run that ends well describes the run on values. *)
Require Export Check FactsSound EqualSound Related Follow.
Close Scope Z_scope.

Definition fill (xs:row val) := map (fun x => match x with Some v => v | None => nowhere end) xs.
Definition given (xs:row val) := map (fun x => match x with Some _ => true | None => false end) xs.
(* Read the facts of a promise with these values at its places. *)
Definition at_row en (r:row val) := Env (fill r) (answers en) (followed en) (kinds en).
Definition facts_at en (r:row val) (fs:world) := forallb (fact_holds (at_row en r)) fs = true.
Definition matches en p (xs:row val) := given xs = inputs p /\ facts_at en xs (needs p).
Definition measured en p (xs:row val) := map (fun e => num (eval (at_row en xs) e)) (measure p).
(* The first number that differs is smaller, and was not negative. *)
Fixpoint below (new old:list Z) :=
  match new,old with
  | n::ns,o::os => ((0 <=? o) && (n <? o))%Z || ((n =? o)%Z && below ns os)
  | _,_ => false
  end.
Definition less_than new old := (length new =? length old) && below new old.
(* What a promise says of the answers to a call. *)
Definition kept en p (xs:row val) (rows:list (row val)) :=
  count_ok (eff p) (length rows) = true /\
  Forall (fun r => length r = length xs /\ Forall (fun x => known (enter [x]) 0 = true) r /\
                   (forall i v, nth i xs None = Some v -> nth i r None = Some v) /\ facts_at en r (gives p)) rows.

Lemma one_answer {A} f (rows:list A) : count_ok f (length rows) = true -> f <> Iterates ->
  rows = match nth_error rows 0 with Some r => [r] | None => [] end.
Proof. destruct rows as [|r [|? ?]]; auto. destruct f; simpl; intros; congruence. Qed.
Section Check.
Variable en : env.
Notation den := (fun e v => eval en e = v).
Notation RO := (outs (fun _ => True)).
Notation SYM := (frames den).

Lemma filled_fill args xs : Forall2 (maybe den) args xs -> map (eval en) (filled args) = fill xs.
Proof.
  intros H; induction H; simpl; auto. f_equal; auto. destruct x,y; simpl in *; try tauto; auto.
Qed.
Lemma fact_at args xs (f:claim) : Forall2 (maybe den) args xs ->
  holds en (subst_query (at_places (filled args)) (fst f)) = holds (at_row en xs) (fst f).
Proof. intros H. rewrite (subst_holds _ _ _ _ (placed_row en _)), (filled_fill _ _ H). reflexivity. Qed.

Section InWorld.
Variable w : world.
Hypothesis S : sat en w.

Lemma find_out_sound q b : find_out w q = Good b -> holds en q = b.
Proof.
  unfold find_out. destruct (recall w q) eqn:E; [intros [= <-]; eapply recall_sound; eauto|].
  destruct q; try discriminate.
  - destruct (surely_int w e) eqn:I; [|discriminate]. intros [= <-]. exact (surely_int_sound _ _ _ _ S I).
  - destruct (surely_char w e) eqn:I; [|discriminate]. intros [= <-]. exact (surely_char_sound _ _ _ _ S I).
Qed.
Lemma ask_tuple_sound e b : ask_tuple w e = Good b -> is_tuple (eval en e) = b.
Proof.
  unfold ask_tuple. intros H. apply bind_good in H as (i&I&H). apply find_out_sound in I. cbn [holds] in I. rewrite is_tuple_kinds,I.
  destruct i; [now injection H as <-|]. destruct letters eqn:L; [|injection H as <-; now rewrite no_character].
  apply bind_good in H as (c&C&H). apply find_out_sound in C. cbn [holds] in C. rewrite C. now injection H as <-.
Qed.
Lemma every_good {A} (f:A -> out bool) (P:A -> bool) xs b :
  (forall x c, In x xs -> f x = Good c -> P x = c) -> every f xs = Good b -> forallb P xs = b.
Proof.
  intros H; induction xs as [|x xs IH]; simpl; [congruence|]. intros E.
  apply bind_good in E as (c&C&E). rewrite (H x c) by (auto; now left).
  destruct c; [|simpl; congruence]. simpl. apply IH; auto. intros; apply H; auto. now right.
Qed.
Lemma has_length_sound e n b : has_length w e n = Good b ->
  b = match eval en e with Tup vs => length vs =? n | _ => false end.
Proof.
  assert (G: (let* fits := ask_tuple w e in if fits then find_out w (Eq (Len e) (Const (Z.of_nat n))) else Good false) = Good b ->
    b = match eval en e with Tup vs => length vs =? n | _ => false end).
  { intros H. apply bind_good in H as (i&I&H). apply ask_tuple_sound in I.
    destruct (eval en e) eqn:E; cbn [is_tuple] in I; subst i; [congruence| |congruence]. apply find_out_sound in H. simpl in H. rewrite E in H.
    simpl in H. rewrite <-H. destruct (Nat.eqb_spec (length vs) n); destruct (Z.eqb_spec (Z.of_nat (length vs)) (Z.of_nat n)); auto; lia. }
  destruct e; auto. simpl. intros [= <-]. now rewrite map_length.
Qed.
Lemma list_eq_nth (us vs:list val) : length us = length vs ->
  forallb (fun p => val_eqb (nth p us nowhere) (nth p vs nowhere)) (seq 0 (length us)) = val_eqb (Tup us) (Tup vs).
Proof.
  intros L. destruct (val_eqb (Tup us) (Tup vs)) eqn:E.
  - apply val_eqb_true in E. injection E as ->. apply forallb_forall. intros. now apply val_eqb_true.
  - destruct (forallb _ _) eqn:F; auto. rewrite forallb_forall in F. rewrite <-E. symmetry. apply val_eqb_true.
    f_equal. apply (nth_ext _ _ nowhere nowhere L). intros n N. apply val_eqb_true,F,in_seq. lia.
Qed.
Lemma val_eqb_sym a b : val_eqb a b = val_eqb b a.
Proof.
  destruct (val_eqb a b) eqn:E; symmetry.
  - apply val_eqb_true in E as ->. now apply val_eqb_true.
  - destruct (val_eqb b a) eqn:F; auto. apply val_eqb_true in F as ->. rewrite (proj2 (val_eqb_true a a) eq_refl) in E. discriminate.
Qed.
Lemma same_sound k : forall a b t, same w k a b = Good t -> val_eqb (eval en a) (eval en b) = t.
Proof.
  induction k; intros a b t H; cbn [same] in H.
  - destruct (exp_eqb a b) eqn:E; [|discriminate]. injection H as <-. apply exp_eqb_true in E as ->. now apply val_eqb_true.
  - destruct (exp_eqb a b) eqn:E; [injection H as <-; apply exp_eqb_true in E as ->; now apply val_eqb_true|].
    assert (P: forall es e, (let* fits := has_length w e (length es) in
        if fits then every (fun p => same w k (nth p es (Const 0)) (nth_item e p)) (seq 0 (length es)) else Good false) = Good t ->
        val_eqb (eval en (Tuple es)) (eval en e) = t).
    { clear H E. intros es e H. apply bind_good in H as (f&F&H). apply has_length_sound in F.
      destruct f.
      - destruct (eval en e) as [|vs|] eqn:E; [discriminate| |discriminate]. symmetry in F. apply Nat.eqb_eq in F.
        cbn [eval]. rewrite <-list_eq_nth by (now rewrite map_length). rewrite map_length.
        eapply every_good; [|exact H]. intros p c _ C. apply IHk in C. rewrite nth_item_eval,E in C.
        change nowhere with (eval en (Const 0)) at 1. now rewrite map_nth.
      - injection H as <-. destruct (val_eqb _ _) eqn:V; auto. apply val_eqb_true in V. rewrite <-V in F.
        cbn [eval] in F. rewrite map_length,Nat.eqb_refl in F. discriminate. }
    destruct a; try (destruct b; try (exact (find_out_sound _ _ H)); rewrite val_eqb_sym; exact (P _ _ H)).
    exact (P _ _ H).
Qed.
Lemma equal_sound a b t : equal w a b = Good t -> val_eqb (eval en a) (eval en b) = t.
Proof. unfold equal. apply same_sound. Qed.
Opaque equal.
Lemma truth_of_sound k : forall q t, truth_of w k q = Good t -> holds en q = t.
Proof.
  induction k; intros q t H; destruct q; cbn [truth_of] in H; try discriminate;
    try (exact (find_out_sound _ _ H)); try (exact (equal_sound _ _ _ H)).
  rename q into c. set (item x := let* b := truth_of w k (subst_query (for_item x) c) in Good (Bool.eqb b truth)) in H.
  assert (I: forall x r, item x = Good r -> Bool.eqb (holds (Env (eval en x::inputs_of en) (answers en) (followed en) (kinds en)) c) truth = r).
  { intros x r X. unfold item in X. apply bind_good in X as (b&B&X). injection X as <-. apply IHk in B. rewrite (subst_holds _ _ _ _ (placed_item en x)) in B.
    now rewrite B. }
  revert t H. induction e; intros t H; try (exact (find_out_sound _ _ H)).
  - cbn [holds eval items]. clear - H I. revert t H. induction es as [|x es IH]; intros t H; [injection H as <-; reflexivity|].
    cbn [every] in H. apply bind_good in H as (b&B&H). cbn [map forallb]. rewrite (I _ _ B). destruct b; [exact (IH _ H)|now injection H].
  - apply bind_good in H as (b&B&H). apply IHe1 in B. cbn [holds] in *. cbn [eval items]. rewrite forallb_app,B.
    destruct b; [exact (IHe2 _ H)|now injection H].
Qed.
Lemma holds_here_sound f b : holds_here w f = Good b -> fact_holds en f = b.
Proof.
  unfold holds_here,fact_holds. intros H. apply bind_good in H as (c&C&H). injection H as <-. f_equal.
  exact (truth_of_sound _ _ _ C).
Qed.

(* Equations. *)
Lemma set_related' s t i x y : SYM s t -> eval en x = y -> RO (Forall2 SYM) (set_sym w s i x) (set_val t i y).
Proof.
  intros H E. unfold set_sym,set_val. pose proof (H i) as M. destruct (s i) as [a|],(t i) as [b|]; simpl in M; try tauto.
  - destruct (equal w a x) as [c|] eqn:C; simpl; auto. apply equal_sound in C. rewrite M,E in C. rewrite C.
    eexists; split; [reflexivity|]. destruct c; repeat constructor; auto.
  - apply outs_good. constructor; [|constructor]. now apply write_related.
Qed.
Lemma set_all_related ids : forall s t es vs, SYM s t -> Forall2 den es vs ->
  RO (Forall2 SYM) (set_all (set_sym w) s ids es) (set_all set_val t ids vs).
Proof.
  induction ids as [|i ids IH]; intros s t es vs H E; [apply outs_good; auto|].
  destruct E as [|e v es vs EV E]; [apply outs_good; auto|]. simpl.
  eapply outs_bind; [now apply set_related'|]. intros. eapply outs_each; eauto.
Qed.
Lemma present_related xs ys : Forall2 (maybe den) xs ys ->
  match present xs,present ys with Some es,Some vs => Forall2 den es vs | None,None => True | _,_ => False end.
Proof.
  intros H; induction H; simpl; auto. destruct x,y; simpl in H; try tauto; auto.
  destruct (present l),(present l'); simpl; auto.
Qed.
Lemma integers_related s t x y k k' : SYM s t ->
  (forall a b m n, eval en a = Int m -> eval en b = Int n -> RO (Forall2 SYM) (k a b) (k' m n)) ->
  RO (Forall2 SYM) (integers w s x y k)
     (match t x,t y with Some (Int m),Some (Int n) => k' m n | _,_ => stop NotAnInteger end).
Proof.
  intros H K. unfold integers. pose proof (H x) as X. pose proof (H y) as Y.
  destruct (s x) as [a|]; [|left; exact I]. destruct (s y) as [b|]; [|left; exact I].
  destruct (t x) as [v|]; simpl in X; [|tauto]. destruct (t y) as [u|]; simpl in Y; [|tauto].
  destruct (find_out w (IsInt a)) as [i|] eqn:A; [|left; exact I]. apply find_out_sound in A.
  destruct (find_out w (IsInt b)) as [j|] eqn:B; [|left; exact I]. apply find_out_sound in B. simpl in A,B. cbn [bind].
  destruct (i && j) eqn:IJ; [|left; exact I]. apply andb_true_iff in IJ as [-> ->].
  subst. destruct (eval en a) eqn:EA; [|discriminate..]. destruct (eval en b) eqn:EB; [|discriminate..]. auto.
Qed.
Lemma parts_related e vs n : eval en e = Tup vs -> length vs = n -> Forall2 den (map (nth_item e) (seq 0 n)) vs.
Proof.
  intros E <-. pose proof (nth_item_eval en e) as P. rewrite E in P. simpl in P. clear E.
  assert (G: forall us k, (forall i, i < length us -> nth i us nowhere = nth (k+i) vs nowhere) ->
    Forall2 den (map (nth_item e) (seq k (length us))) us).
  { induction us as [|u us IH]; intros k H; simpl; constructor.
    - rewrite P. specialize (H 0 ltac:(simpl; lia)). simpl in H. now rewrite Nat.add_0_r in H.
    - apply IH. intros i I. specialize (H (Datatypes.S i) ltac:(simpl; lia)). simpl in H. rewrite H. f_equal. lia. }
  apply (G vs 0). auto.
Qed.
Lemma shortest_eval e : is_int (eval en e) = true -> eval en (shortest w e) = eval en e.
Proof. exact (shortest_sound en w e S). Qed.
Lemma operate_eval o a b m n : eval en a = Int m -> eval en b = Int n -> eval en (operate w o a b) = Int (compute o m n).
Proof.
  intros A B. assert (E: eval en (Op o a b) = Int (compute o m n)) by (cbn [eval]; now rewrite A,B).
  assert (F: eval en (shortest w (Op o a b)) = Int (compute o m n)) by (pose proof (shortest_eval (Op o a b)) as P; rewrite E in P; now apply P).
  unfold operate. destruct a; auto. destruct b; auto.
Qed.
Lemma neat_eval e : eval en (neat w e) = eval en e.
Proof. exact (neat_sound en w e S). Qed.
Lemma item_at_eval e : forall j z, eval en j = Int z -> (0 <=? z)%Z = true ->
  eval en (item_at w e j) = nth (Z.to_nat z) (items (eval en e)) nowhere.
Proof.
  assert (P: forall e j z, eval en j = Int z -> (0 <=? z)%Z = true -> eval en (Part e j) = nth (Z.to_nat z) (items (eval en e)) nowhere).
  { intros a j n J Z. cbn [eval]. rewrite J. cbn [num]. unfold at_index. now rewrite Z. }
  assert (C: forall e n z, eval en (Const n) = Int z -> (0 <=? z)%Z = true -> eval en (item_in w e (Const n)) = nth (Z.to_nat z) (items (eval en e)) nowhere).
  { intros a m n [= ->] Z. rewrite (item_in_eval en w _ S). cbn [eval num]. unfold at_index. now rewrite Z. }
  induction e; intros index m J M; destruct index; try (exact (C _ _ _ J M)); try (exact (P _ _ _ J M)); cbn [item_at];
    match goal with |- context [shortest w ?o] =>
      assert (E: eval en o = Int (m + 1)) by (cbn [eval] in J |- *; now rewrite J);
      assert (F: eval en (shortest w o) = Int (m + 1)) by (pose proof (shortest_eval o) as Q; rewrite E in Q; now apply Q) end;
    apply Z.leb_le in M; rewrite (IHe _ _ F) by (apply Z.leb_le; lia); cbn [eval items];
    replace (Z.to_nat (m + 1)) with (Datatypes.S (Z.to_nat m)) by lia;
    (destruct (items (eval en e)); [now destruct (Z.to_nat m)|reflexivity]).
Qed.
Lemma enact_related' e s t : SYM s t -> RO (Forall2 SYM) (enact_sym w e s) (enact_val e t).
Proof.
  intros H. destruct e; cbn [enact_sym enact_val].
  - pose proof (H x) as X. pose proof (H y) as Y. destruct (s x),(t x); simpl in X; try tauto; [now apply set_related'|].
    destruct (s y),(t y); simpl in Y; try tauto; [now apply set_related'|left; exact I].
  - now apply set_related'.
  - now apply set_related'.
  - pose proof (H x) as X. destruct (s x) as [e|],(t x) as [v|]; simpl in X; try tauto.
    + destruct (has_length w e (length items)) as [f|] eqn:F; [|left; exact I]. apply has_length_sound in F. rewrite X in F. cbn [bind].
      destruct v as [z|vs|c]; [subst; apply outs_good; constructor| |subst; apply outs_good; constructor]. subst f.
      destruct (Nat.eqb_spec (length vs) (length items)) as [L|L]; [|apply outs_good; constructor].
      apply set_all_related; auto. now apply parts_related.
    + pose proof (present_related _ _ (load_related _ _ _ items H)) as P.
      destruct (present (load s items)) as [es|],(present (load t items)) as [vs|]; try tauto; [|left; exact I].
      apply set_related'; auto. simpl. f_equal. clear - P. induction P; simpl; congruence.
  - pose proof (H x) as X. pose proof (H y) as Y.
    destruct (s x) as [a|]; [|left; exact I]. destruct (s y) as [b|]; [|left; exact I].
    destruct (t x) as [v|]; simpl in X; [|tauto]. destruct (t y) as [u|]; simpl in Y; [|tauto].
    destruct (find_out w (IsInt a)) as [i|] eqn:A; [|left; exact I]. apply find_out_sound in A.
    destruct (find_out w (IsInt b)) as [j|] eqn:B; [|left; exact I]. apply find_out_sound in B. cbn [holds] in A,B. rewrite X in A. rewrite Y in B. cbn [bind].
    destruct i,j; try (left; exact I).
    { destruct v,u; try discriminate. apply set_related'; auto. now apply operate_eval. }
    destruct o; try (left; exact I).
    destruct (ask_tuple w a) as [i|] eqn:A'; [|left; exact I]. apply ask_tuple_sound in A'. rewrite X in A'.
    destruct (ask_tuple w b) as [j|] eqn:B'; [|left; exact I]. apply ask_tuple_sound in B'. rewrite Y in B'. cbn [bind].
    destruct v as [|vs|],u as [|us|]; cbn [is_tuple] in A',B'; subst i j; try (left; exact I).
    + apply set_related'; auto. rewrite (joined_sound _ w) by assumption. cbn [eval]. now rewrite X,Y.
  - apply (integers_related s t x y _ (fun a b => Good (if (a <=? b)%Z then [t] else []))); auto. intros a b m n A B.
    destruct (find_out w (Le a b)) as [c|] eqn:C; [|left; exact I]. apply find_out_sound in C. simpl in C. rewrite A,B in C.
    simpl in C. rewrite C. apply outs_good. destruct c; auto.
  - apply (integers_related s t x y _ (fun a b => Good (if (a <? b)%Z then [t] else []))); auto. intros a b m n A B.
    destruct (find_out w (Le b a)) as [c|] eqn:C; [|left; exact I]. apply find_out_sound in C. simpl in C. rewrite A,B in C.
    simpl in C. apply outs_good. destruct (Z.leb_spec n m); destruct (Z.ltb_spec m n); subst c; auto; lia.
  - pose proof (H x) as X. destruct (s x) as [e|],(t x) as [v|]; simpl in X; try tauto; [|left; exact I].
    destruct (find_out w (IsInt e)) as [c|] eqn:C; [|left; exact I]. apply find_out_sound in C. simpl in C. rewrite X in C.
    destruct v; simpl in C; subst c; apply outs_good; auto.
  - pose proof (H x) as X. destruct (s x) as [e|],(t x) as [v|]; simpl in X; try tauto; [|left; exact I].
    destruct (find_out w (IsChar e)) as [c|] eqn:C; [|left; exact I]. apply find_out_sound in C. simpl in C. rewrite X in C.
    destruct v; simpl in C; subst c; apply outs_good; auto.
  - pose proof (H x) as X. destruct (s x) as [e|],(t x) as [v|]; simpl in X; try tauto; [|left; exact I].
    pose proof (H i) as J. destruct (s i) as [j|],(t i) as [n|]; simpl in J; try tauto; [|left; exact I].
    destruct (ask_tuple w e) as [c|] eqn:C; [|left; exact I]. apply ask_tuple_sound in C. rewrite X in C. cbn [bind].
    destruct v as [z|vs|]; cbn [is_tuple] in C; subst c; cbn [negb]; [left; exact I| |left; exact I].
    destruct (find_out w (IsInt j)) as [c|] eqn:C; [|left; exact I]. apply find_out_sound in C. simpl in C. rewrite J in C. cbn [bind].
    destruct n as [z|us|]; simpl in C; subst c; [|apply outs_good; constructor..].
    destruct (find_out w (Le (Const 0) j)) as [lo|] eqn:C; [|left; exact I]. apply find_out_sound in C. simpl in C. rewrite J in C. cbn [bind].
    destruct (find_out w (Le (Len e) j)) as [hi|] eqn:C'; [|left; exact I]. apply find_out_sound in C'. simpl in C'. rewrite J,X in C'. cbn [bind].
    simpl in C,C'. rewrite C. replace (z <? Z.of_nat (length vs))%Z with (negb hi)
      by (subst hi; destruct (Z.leb_spec (Z.of_nat (length vs)) z); destruct (Z.ltb_spec z (Z.of_nat (length vs))); auto; lia).
    destruct (lo && negb hi) eqn:B; [|apply outs_good; constructor]. apply andb_true_iff in B as [-> _].
    apply set_related'; auto. rewrite (item_at_eval _ _ _ J C). now rewrite X.
  - pose proof (H x) as X. destruct (s x) as [e|],(t x) as [v|]; simpl in X; try tauto; [|left; exact I].
    destruct (ask_tuple w e) as [c|] eqn:C; [|left; exact I]. apply ask_tuple_sound in C. rewrite X in C. cbn [bind].
    destruct v as [z|vs|]; cbn [is_tuple] in C; subst c; cbn [negb]; [left; exact I| |left; exact I].
    apply set_related'; auto. now rewrite (rest_in_eval en w _ S),X.
Qed.

(* Calls are taken by their promises. *)
Variable library : list (list promise).
Variable own : list promise.
Variable current : list exp.
Variable real : target -> proc.
Fixpoint allowed who p xs := match who with
  | Earlier _ => True | Listed f | Headed f | Everywhere _ f => allowed f p xs
  | Self => less_than (measured en p xs) (map (fun e => num (eval en e)) current) = true end.
Lemma descends_sound old : forall new, descends w old new = Good tt ->
  below (map (fun e => num (eval en e)) new) (map (fun e => num (eval en e)) old) = true.
Proof.
  induction old as [|a old IH]; intros [|b new] H; try discriminate. cbn [descends] in H. cbn [map below].
  apply bind_good in H as (up&U&H). apply find_out_sound in U. cbn [holds] in U. destruct up.
  - apply bind_good in H as (l&L&H). apply find_out_sound in L. cbn [holds] in L. destruct l; [|discriminate].
    rewrite (IH _ H). apply Z.leb_le in U. apply Z.leb_le in L. replace (_ =? _)%Z with true; [now rewrite orb_true_r|]. symmetry. apply Z.eqb_eq. lia.
  - apply bind_good in H as (l&L&H). apply find_out_sound in L. cbn [holds eval num] in L. destruct l; [|discriminate].
    apply Z.leb_gt in U. rewrite L. replace (_ <? _)%Z with true; [reflexivity|]. symmetry. apply Z.ltb_lt. lia.
Qed.
Lemma smaller_sound who args xs p : Forall2 (maybe den) args xs -> smaller w current who args p = Good tt -> allowed who p xs.
Proof.
  intros H; induction who; cbn [smaller allowed]; auto. destruct (Nat.eqb_spec (length current) (length (measure p))) as [L|]; [|discriminate].
  intros D. apply descends_sound in D. unfold less_than. unfold measured. rewrite !map_length,L,Nat.eqb_refl. cbn [andb].
  rewrite map_map in D. rewrite <-D. f_equal. apply map_ext. intros e. f_equal. unfold at_row. rewrite <-(filled_fill _ _ H).
  symmetry. apply subst_eval,placed_row.
Qed.
Hypothesis promised : forall who xs p, In p (offers library own who) -> matches en p xs -> allowed who p xs ->
  real who xs = Good (answers en who xs) /\ kept en p xs (answers en who xs).

Lemma select_sound args xs ps p : Forall2 (maybe den) args xs -> select w args ps = Good p ->
  In p ps /\ matches en p xs.
Proof.
  intros H; induction ps as [|q ps IH]; simpl; [discriminate|]. unfold pattern_eqb.
  destruct (list_eq_dec _ _ _) as [E|_]; [|intros X; destruct (IH X); auto]. intros X.
  apply bind_good in X as (ok&O&X). destruct ok; [|destruct (IH X); auto]. injection X as <-. split; auto. split.
  - rewrite <-E. clear - H. unfold given. induction H; simpl; auto. f_equal; auto. destruct x,y; simpl in *; tauto.
  - unfold facts_at. eapply every_good; [|exact O]. intros f c _ C. apply holds_here_sound in C.
    unfold fact_holds in *. simpl in C. now rewrite <-(fact_at _ _ _ H).
Qed.
Lemma chosen_sound who args xs p : Forall2 (maybe den) args xs -> chosen w library own current who args = Good p ->
  In p (offers library own who) /\ matches en p xs /\ allowed who p xs.
Proof.
  intros H X. unfold chosen in X. apply bind_good in X as (q&Q&X). apply bind_good in X as (u&U&X). injection X as <-.
  destruct (select_sound _ _ _ _ H Q) as [A B]. repeat split; auto; try apply B. destruct u. eapply smaller_sound; eauto.
Qed.
Lemma den_args args xs : Forall2 (maybe den) args xs -> map (option_map (eval en)) args = xs.
Proof. intros H; induction H; simpl; auto. f_equal; auto. destruct x,y; simpl in *; try tauto; congruence. Qed.
Lemma fill_nth (r:row val) i : nth i (fill r) nowhere = match nth i r None with Some v => v | None => nowhere end.
Proof. exact (map_nth (fun x : option val => match x with Some v => v | None => nowhere end) r None i). Qed.
(* A result that is built from the inputs is what it is built as. *)
Lemma built_right p args xs r k e : Forall2 (maybe den) args xs -> given xs = inputs p -> facts_at en r (gives p) ->
  (forall i v, nth i xs None = Some v -> nth i r None = Some v) -> built p k = Some e ->
  eval en (subst (at_places (filled args)) e) = nth k (fill r) nowhere.
Proof.
  intros H G F E B. unfold built in B. destruct (find _ _) as [[q t]|] eqn:Fi; [|discriminate]. apply find_some in Fi as [I Sa].
  unfold says_what in Sa. destruct q; try discriminate. destruct a; try discriminate. destruct t; [|discriminate]. injection B as ->.
  apply andb_true_iff in Sa as [K O]. apply Nat.eqb_eq in K as ->.
  unfold facts_at in F. rewrite forallb_forall in F. specialize (F _ I). unfold fact_holds in F. cbn [fst snd holds eval] in F.
  apply eqb_prop in F. apply val_eqb_true in F. cbn [at_row inputs_of] in F. rewrite F.
  assert (A: forall i, nth i (inputs p) false = true -> eval en (at_places (filled args) i) = nth i (fill r) nowhere).
  { intros i J. rewrite fill_nth. rewrite <-G in J. unfold given in J.
    destruct (nth i xs None) as [v|] eqn:N.
    - rewrite (E _ _ N). unfold at_places. change (eval en (nth i (filled args) (Const 0)) = v).
      rewrite <-(map_nth (eval en)). change (nth i (map (eval en) (filled args)) nowhere = v). rewrite (filled_fill _ _ H),fill_nth,N. reflexivity.
    - exfalso. clear - J N. revert i J N. induction xs as [|[x|] xs IH]; intros [|i] J N; simpl in *; try discriminate; eauto. }
  clear - O A. induction e using exp_all; simpl in *; try discriminate; auto.
  - f_equal. rewrite map_map. induction H; simpl in *; auto. apply andb_true_iff in O as [O1 O2]. f_equal; auto.
  - apply andb_true_iff in O as [O1 O2]. now rewrite item_of_eval,(IHe1 O1),(IHe2 O2).
  - now rewrite (IHe O).
  - now rewrite (IHe O).
  - apply andb_true_iff in O as [O1 O2]. now rewrite (IHe1 O1),(IHe2 O2).
  - now rewrite rest_of_eval,(IHe O).
  - apply andb_true_iff in O as [O1 O2]. now rewrite (IHe1 O1),(IHe2 O2).
Qed.
Lemma results_related p who j args xs r : given xs = inputs p -> facts_at en r (gives p) ->
  Forall2 (maybe den) args xs -> nth_error (answers en who xs) (position en j) = Some r ->
  length r = length xs -> Forall (fun x => known (enter [x]) 0 = true) r ->
  (forall i v, nth i xs None = Some v -> nth i r None = Some v) ->
  Forall2 (maybe den) (results w p who args j 0 args) r.
Proof.
  intros Gi Fa H N L K E. pose proof (den_args _ _ H) as D.
  assert (G: forall k ax xx rr, Forall2 (maybe den) ax xx -> length rr = length xx -> Forall (fun x => known (enter [x]) 0 = true) rr ->
    (forall i v, nth i xx None = Some v -> nth i rr None = Some v) -> (forall i, i < length rr -> nth i rr None = nth (k+i) r None) ->
    Forall2 (maybe den) (results w p who args j k ax) rr).
  { intros k ax xx rr Hx. revert k rr. induction Hx as [|a x ax xx AX Hx IH]; intros k rr L' K' E' N'.
    - destruct rr; [constructor|discriminate].
    - destruct rr as [|y rr]; [discriminate|]. pose proof (N' 0 ltac:(simpl; lia)) as N0. rewrite Nat.add_0_r in N0. simpl in N0.
      assert (R: Forall2 (maybe den) (results w p who args j (Datatypes.S k) ax) rr).
      { apply IH; auto; [now inversion K'| |].
        - intros i v V. exact (E' (Datatypes.S i) v V).
        - intros i I. specialize (N' (Datatypes.S i) ltac:(simpl; lia)). simpl in N'. rewrite N'. f_equal. lia. }
      destruct a as [a|]; simpl; constructor; auto.
      + destruct x as [x|]; simpl in AX; [|tauto]. specialize (E' 0 x eq_refl). simpl in E'. subst y. exact AX.
      + pose proof (Forall_inv K') as KY. unfold known in KY. destruct y as [y|]; [|discriminate].
        destruct (built p k) as [e|] eqn:B.
        * cbn [maybe]. rewrite neat_eval,(built_right p args xs r k e H Gi Fa E B),fill_nth. now rewrite <-N0.
        * cbn [maybe eval]. rewrite D,N. simpl. now rewrite <-N0. }
  apply (G 0 args xs r); auto.
Qed.
Lemma call_related' d t who args xs : Forall2 (maybe den) args xs ->
  RO (Forall2 (Forall2 (maybe den))) (call_sym w library own current d t who args) (follow real (followed en) d t who xs).
Proof.
  intros H. unfold call_sym. destruct (chosen _ _ _ _ _ _) as [p|] eqn:C; [|left; exact I]. cbn [bind].
  destruct (chosen_sound _ _ _ _ H C) as (I1&M&A). destruct (promised _ _ _ I1 M A) as (Re&Co&Ro).
  unfold follow. rewrite Re. cbn [bind]. pose proof (den_args _ _ H) as D.
  assert (G: forall j, RO (Forall2 (Forall2 (maybe den)))
     (let* there := find_out w (Has who args j) in Good (if there then [results w p who args j 0 args] else []))
     (Good (match nth_error (answers en who xs) (position en j) with Some r => [r] | None => [] end))).
  { intros j. destruct (find_out w (Has who args j)) as [b|] eqn:F; [|left; exact I]. apply find_out_sound in F.
    cbn [holds] in F. rewrite D in F. cbn [bind]. destruct (nth_error _ _) as [r|] eqn:N; subst b; apply outs_good; [|constructor].
    constructor; [|constructor]. rewrite Forall_forall in Ro. destruct (Ro _ (nth_error_In _ _ N)) as (L&K&E&Fa).
    eapply results_related; eauto. apply M. }
  pose proof (one_answer _ _ Co) as One.
  destruct (eff p) eqn:Ne; cycle 3.
  { (* No answers. *)
    simpl in Co. apply Nat.eqb_eq in Co. destruct (answers en who xs); [|discriminate].
    destruct d; [apply outs_good; constructor|]. destruct (followed en t); apply outs_good; constructor. }
  all: destruct d; [try (left; exact I); rewrite One by congruence; exact (G First)|].
  all: specialize (G (Any t)); cbn [position] in G; destruct (nth_error (answers en who xs) (followed en t)); exact G.
Qed.

(* What the checker adds to a world when a call has an answer. *)
Lemma consequences_sat q : holds en q = true -> sat en (consequences w library own current q).
Proof.
  destruct q; try reflexivity. intros H. unfold consequences.
  destruct (chosen _ _ _ _ _ _) as [p|] eqn:C; [|reflexivity]. set (xs := map (option_map (eval en)) args).
  assert (A: Forall2 (maybe den) args xs) by (subst xs; clear; induction args as [|[a|] args IH]; simpl; constructor; simpl; auto).
  destruct (chosen_sound _ _ _ _ A C) as (I1&M&Al). destruct (promised _ _ _ I1 M Al) as (_&_&Ro).
  cbn [holds] in H. fold xs in H. destruct (nth_error _ _) as [r|] eqn:N; [|discriminate].
  rewrite Forall_forall in Ro. destruct (Ro _ (nth_error_In _ _ N)) as (L&K&E&G).
  pose proof (results_related _ _ _ _ _ _ (proj1 M) G A N L K E) as R. unfold sat. apply forallb_forall. intros f F. apply filter_In in F as [F _].
  apply in_map_iff in F as (g&<-&F). unfold fact_holds. cbn [fst snd]. rewrite (fact_at _ _ _ R).
  unfold facts_at in G. rewrite forallb_forall in G. exact (G _ F).
Qed.
Lemma impossible_sound q : impossible w library own current q = true -> holds en q = true.
Proof.
  destruct q; try discriminate. destruct j; try discriminate. unfold impossible.
  destruct (chosen _ _ _ _ _ _) as [p|] eqn:C; [|discriminate]. destruct (eff p) eqn:Ef; try discriminate. intros _.
  set (xs := map (option_map (eval en)) args).
  assert (A: Forall2 (maybe den) args xs) by (subst xs; clear; induction args as [|[a|] args IH]; simpl; constructor; simpl; auto).
  destruct (chosen_sound _ _ _ _ A C) as (I1&M&Al). destruct (promised _ _ _ I1 M Al) as (_&Co&_).
  cbn [holds]. fold xs. rewrite Ef in Co. simpl in Co. destruct (answers en who xs); [discriminate|reflexivity].
Qed.

Lemma arguments_related ins : forall k xs, given xs = ins -> (forall i, i < length xs -> nth i (fill xs) nowhere = nth (k+i) (inputs_of en) nowhere) ->
  Forall2 (maybe den) (arguments k ins) xs.
Proof.
  induction ins as [|b ins IH]; intros k [|x xs] G H; try discriminate; [constructor|]. injection G as <- G. cbn [arguments].
  constructor.
  - destruct x as [v|]; simpl; auto. specialize (H 0 ltac:(simpl; lia)). simpl in H. now rewrite Nat.add_0_r in H.
  - apply IH; auto. intros i I. specialize (H (Datatypes.S i) ltac:(simpl; lia)). simpl in H. rewrite H. f_equal. lia.
Qed.
End InWorld.
End Check.
