(* What the facts are said to imply does follow from them. *)
Require Export Facts.
Open Scope Z_scope.
Local Arguments Z.add : simpl never.
Local Arguments Z.sub : simpl never.
Local Arguments Z.mul : simpl never.

Section ExpInd.
Variable P : exp -> Prop.
Hypothesis arg : forall k, P (Arg k).
Hypothesis const : forall z, P (Const z).
Hypothesis spelled : forall c, P (Letter c).
Hypothesis tuple : forall es, Forall P es -> P (Tuple es).
Hypothesis part : forall e i, P e -> P i -> P (Part e i).
Hypothesis len : forall e, P e -> P (Len e).
Hypothesis size : forall e, P e -> P (Size e).
Hypothesis joined : forall a b, P a -> P b -> P (Join a b).
Hypothesis rest : forall e, P e -> P (Rest e).
Hypothesis op : forall o a b, P a -> P b -> P (Op o a b).
Hypothesis res : forall f args j k, Forall (fun a => match a with Some e => P e | None => True end) args -> P (Res f args j k).
Fixpoint exp_all e : P e :=
  match e with
  | Arg k => arg k | Const z => const z | Letter c => spelled c
  | Tuple es => tuple es ((fix go es : Forall P es := match es with
      | [] => Forall_nil _ | x::rest => Forall_cons x (exp_all x) (go rest) end) es)
  | Part e i => part e i (exp_all e) (exp_all i)
  | Len e => len e (exp_all e) | Size e => size e (exp_all e)
  | Join a b => joined a b (exp_all a) (exp_all b)
  | Rest e => rest e (exp_all e)
  | Op o a b => op o a b (exp_all a) (exp_all b)
  | Res f args j k => res f args j k ((fix go xs : Forall _ xs := match xs with
      | [] => Forall_nil _
      | Some x::rest => Forall_cons (Some x) (exp_all x) (go rest)
      | None::rest => Forall_cons None I (go rest) end) args)
  end.
End ExpInd.
Section ValInd.
Variable P : val -> Prop.
Hypothesis int : forall z, P (Int z).
Hypothesis tup : forall vs, Forall P vs -> P (Tup vs).
Hypothesis char : forall c, P (Char c).
Fixpoint val_all v : P v :=
  match v with
  | Int z => int z | Char c => char c
  | Tup vs => tup vs ((fix go vs : Forall P vs := match vs with
      | [] => Forall_nil _ | x::rest => Forall_cons x (val_all x) (go rest) end) vs)
  end.
End ValInd.

Lemma letter_eqb_true c d : letter_eqb c d = true <-> c = d.
Proof.
  destruct c as [x p],d as [y q]. unfold letter_eqb. cbn [proj1_sig]. rewrite Z.eqb_eq. split; [|congruence].
  intros ->. f_equal. apply (Eqdep_dec.UIP_dec Bool.bool_dec).
Qed.
Lemma val_eqb_true v : forall w, val_eqb v w = true <-> v = w.
Proof.
  induction v using val_all; intros [y|ys|d]; simpl; try (split; congruence).
  - rewrite Z.eqb_eq. split; congruence.
  - assert (E: (fix go xs ys := match xs,ys with [],[] => true
      | x::xs,y::ys => val_eqb x y && go xs ys | _,_ => false end) vs ys = true <-> vs = ys).
    { revert ys; induction H; intros [|y ys]; simpl; try (split; congruence).
      rewrite andb_true_iff,H,IHForall. split; [intros [-> ->]|intros [=]]; auto. }
    rewrite E. split; congruence.
  - rewrite letter_eqb_true. split; congruence.
Qed.
Lemma op_eqb_true a b : op_eqb a b = true -> a = b. Proof. destruct a,b; simpl; congruence. Qed.
Lemma target_eqb_true a : forall b, target_eqb a b = true -> a = b.
Proof. induction a; intros []; simpl; try congruence; [rewrite Nat.eqb_eq; congruence| | |]; intros H; try (apply andb_true_iff in H as [N H]; apply Nat.eqb_eq in N); f_equal; auto. Qed.
Lemma index_eqb_true a b : index_eqb a b = true -> a = b.
Proof. destruct a,b; simpl; try congruence. rewrite Nat.eqb_eq; congruence. Qed.
Lemma exp_eqb_true a : forall b, exp_eqb a b = true -> a = b.
Proof.
  induction a using exp_all; intros b' E; destruct b'; simpl in E; try discriminate;
    repeat (apply andb_true_iff in E as [E ?]); f_equal; auto using op_eqb_true,target_eqb_true,index_eqb_true.
  - now apply Nat.eqb_eq.
  - now apply Z.eqb_eq.
  - now apply letter_eqb_true.
  - revert es0 E; induction H; intros [|y ys] E; try discriminate; auto.
    apply andb_true_iff in E as [E1 E2]. f_equal; auto.
  - rename H0 into A. revert args0 A; induction H; intros [|y ys] A; try discriminate; auto;
      destruct x; try discriminate; destruct y; try discriminate.
    + apply andb_true_iff in A as [A1 A2]. f_equal; auto. f_equal; auto.
    + f_equal; auto.
  - now apply Nat.eqb_eq.
Qed.
Lemma args_eqb_true xs ys : args_eqb xs ys = true -> xs = ys.
Proof. unfold args_eqb; intros H; apply exp_eqb_true in H; congruence. Qed.
Lemma query_eqb_true p q : query_eqb p q = true -> p = q.
Proof.
  revert q; induction p; intros [] E; simpl in E; try discriminate; repeat (apply andb_true_iff in E as [E ?]);
    f_equal; auto using eqb_prop, exp_eqb_true,target_eqb_true,index_eqb_true,args_eqb_true.
  - now apply Nat.eqb_eq.
  - match goal with H : _ = true |- _ => change (exp_eqb (Tuple es) (Tuple es0) = true) in H; apply exp_eqb_true in H end. congruence.
Qed.

Lemma target_eqb_refl f : target_eqb f f = true.
Proof. induction f; cbn; rewrite ?Nat.eqb_refl; auto. Qed.
Lemma index_eqb_refl i : index_eqb i i = true.
Proof. destruct i; cbn; auto using Nat.eqb_refl. Qed.
Lemma exp_eqb_refl a : exp_eqb a a = true.
Proof.
  induction a using exp_all; cbn; rewrite ?Nat.eqb_refl,?Z.eqb_refl,?target_eqb_refl,?index_eqb_refl,?IHa,?IHa1,?IHa2; auto.
  1: now apply letter_eqb_true.
  all: try (destruct o; reflexivity); induction H as [|x l X H IH]; auto.
  - now rewrite X.
  - cbn [andb] in IH |- *. destruct x; auto. now rewrite X.
Qed.
Lemma query_eqb_refl p : query_eqb p p = true.
Proof.
  induction p; cbn; rewrite ?exp_eqb_refl,?Nat.eqb_refl,?IHp,?target_eqb_refl,?eqb_reflx; auto.
  - change (args_eqb args args && index_eqb j j = true). unfold args_eqb. now rewrite exp_eqb_refl,index_eqb_refl.
  - exact (exp_eqb_refl (Tuple es)).
Qed.

(* Substitution is evaluation at other places. *)
Definition placed en f en' := answers en' = answers en /\ (followed en' = followed en /\ kinds en' = kinds en) /\
  forall k, nth k (inputs_of en') nowhere = eval en (f k).
Lemma nth_item_eval en e : forall n, eval en (nth_item e n) = nth n (items (eval en e)) nowhere.
Proof.
  assert (P: forall e n, eval en (Part e (Const (Z.of_nat n))) = nth n (items (eval en e)) nowhere).
  { intros. cbn [eval num]. unfold at_index. destruct (Z.leb_spec 0 (Z.of_nat n)); [|lia]. now rewrite Nat2Z.id. }
  assert (T: forall es n, eval en (nth n es (Const 0)) = nth n (map (eval en) es) nowhere).
  { intros. change nowhere with (eval en (Const 0)). now rewrite map_nth. }
  induction e; intros n; try exact (P _ n); cbn [nth_item].
  - apply T.
  - destruct e1; try exact (P _ n). cbn [eval items]. destruct (Nat.ltb_spec n (length es)).
    + rewrite T,app_nth1; [reflexivity|now rewrite map_length].
    + rewrite IHe2,app_nth2; rewrite map_length; auto.
  - rewrite IHe. cbn [eval items]. destruct (items (eval en e)); [now destruct n|reflexivity].
Qed.
Lemma item_of_eval en e i : eval en (item_of e i) = at_index (items (eval en e)) (num (eval en i)).
Proof.
  destruct i; try reflexivity. unfold item_of,at_index. cbn [eval num]. destruct (0 <=? z) eqn:Z.
  - apply nth_item_eval.
  - destruct e; cbn [eval num]; unfold at_index; rewrite ?Z; reflexivity.
Qed.
Lemma rest_of_eval en e : eval en (rest_of e) = Tup (tl (items (eval en e))).
Proof.
  destruct e; try reflexivity.
  - cbn. f_equal. now destruct es.
  - destruct e1; try reflexivity. now destruct es.
Qed.
Lemma subst_eval e : forall en f en', placed en f en' -> eval en (subst f e) = eval en' e.
Proof.
  induction e using exp_all; intros en f' en' P; pose proof P as (A&(F&_)&K); cbn [subst eval]; auto.
  - f_equal. rewrite map_map. induction H; simpl; f_equal; eauto.
  - now rewrite item_of_eval,(IHe1 _ _ _ P),(IHe2 _ _ _ P).
  - now rewrite (IHe _ _ _ P).
  - now rewrite (IHe _ _ _ P).
  - now rewrite (IHe1 _ _ _ P),(IHe2 _ _ _ P).
  - now rewrite rest_of_eval,(IHe _ _ _ P).
  - now rewrite (IHe1 _ _ _ P),(IHe2 _ _ _ P).
  - unfold position. rewrite A,F. do 3 f_equal. rewrite map_map. induction H; simpl; auto. f_equal; auto.
    destruct x; simpl; f_equal; eauto.
Qed.
Lemma subst_args en f en' (args:list (option exp)) : placed en f en' ->
  map (option_map (eval en)) (map (option_map (subst f)) args) = map (option_map (eval en')) args.
Proof. intros P. rewrite map_map. apply map_ext. intros [e|]; simpl; [f_equal; now apply subst_eval|reflexivity]. Qed.
Lemma placed_under en f en' v : placed en f en' ->
  placed (Env (v::inputs_of en) (answers en) (followed en) (kinds en)) (under f) (Env (v::inputs_of en') (answers en') (followed en') (kinds en')).
Proof.
  intros (A&F&K). split; [exact A|]. split; [exact F|]. intros [|k]; [reflexivity|]. cbn [inputs_of nth under]. rewrite K.
  symmetry. apply subst_eval. repeat split.
Qed.
Lemma subst_holds q : forall en f en', placed en f en' -> holds en (subst_query f q) = holds en' q.
Proof.
  induction q; intros en f en' P; cbn [subst_query holds]; rewrite ?(subst_eval _ _ _ _ P); auto.
  - induction (items (eval en' e)) as [|v vs IH]; auto. cbn [forallb]. rewrite IH. f_equal. f_equal.
    apply IHq. now apply placed_under.
  - rewrite (subst_args _ _ _ _ P). destruct P as (->&(F&_)&_). unfold position. now rewrite F.
  - rewrite map_map. destruct P as (A&(F&K)&E). rewrite K. f_equal. apply map_ext. intros e. apply subst_eval. repeat split; auto.
Qed.
Lemma placed_row en row : placed en (at_places row) (Env (map (eval en) row) (answers en) (followed en) (kinds en)).
Proof.
  split; [reflexivity|]. split; [now split|]. intros k. cbn [inputs_of]. unfold at_places.
  change nowhere with (eval en (Const 0)). now rewrite map_nth.
Qed.
Lemma placed_item en x : placed en (for_item x) (Env (eval en x::inputs_of en) (answers en) (followed en) (kinds en)).
Proof. split; [reflexivity|]. split; [now split|]. intros [|k]; reflexivity. Qed.

Local Arguments refute : simpl never.
Local Arguments effort : simpl never.
Local Arguments contradicts : simpl never.
Local Opaque effort contradicts.
Fixpoint items_weight vs := match vs with [] => 0 | v::rest => weight v + items_weight rest end.
Section Env.
Variable en : env.
Lemma recall_sound w q b : sat en w -> recall w q = Some b -> holds en q = b.
Proof.
  unfold sat; induction w as [|[p c] w IH]; simpl; [discriminate|].
  intros H; apply andb_true_iff in H as [H1 H2].
  destruct (query_eqb p q) eqn:E; [|auto]. intros [= <-]. apply query_eqb_true in E as ->.
  now apply eqb_prop in H1.
Qed.

Definition mono_val m := fold_right (fun e z => num (eval en e) * z) 1 m.
Definition terms_val ts := fold_right (fun t z => fst t * mono_val (snd t) + z) 0 ts.
Definition poly_val (p:poly) := fst p + terms_val (snd p).
Definition valid ps := Forall (fun p => 0 <= poly_val p) ps.

Lemma drop_one_val a m n : drop_one a m = Some n -> mono_val m = num (eval en a) * mono_val n.
Proof.
  revert n; induction m as [|b m IH]; simpl; [discriminate|]. intros n.
  destruct (exp_eqb a b) eqn:E.
  - intros [= <-]. now apply exp_eqb_true in E as ->.
  - destruct (drop_one a m) as [n'|]; [|discriminate]. intros [= <-]. simpl. rewrite (IH n' eq_refl). ring.
Qed.
Lemma mono_eqb_val m : forall n, mono_eqb m n = true -> mono_val m = mono_val n.
Proof.
  induction m as [|a m IH]; simpl; intros n.
  - destruct n; [reflexivity|discriminate].
  - destruct (drop_one a n) eqn:E; [|discriminate]. intros H. rewrite (drop_one_val _ _ _ E). now rewrite (IH _ H).
Qed.
Lemma add_term_val c m ts : terms_val (add_term c m ts) = c * mono_val m + terms_val ts.
Proof.
  induction ts as [|[d n] ts IH]; simpl.
  - destruct (Z.eqb_spec c 0); subst; simpl; ring.
  - destruct (mono_eqb m n) eqn:E.
    + apply mono_eqb_val in E. rewrite E. destruct (Z.eqb_spec (c+d) 0); simpl.
      * replace c with (-d) by lia. ring.
      * ring.
    + simpl. rewrite IH. ring.
Qed.
Lemma combine_val p k q : poly_val (combine p k q) = poly_val p + k * poly_val q.
Proof.
  unfold combine,poly_val; simpl.
  assert (H: terms_val (fold_right (fun t ts => add_term (k * fst t) (snd t) ts) (snd p) (snd q)) =
             terms_val (snd p) + k * terms_val (snd q)).
  { induction (snd q) as [|t ts IH]; simpl; [ring|]. rewrite add_term_val,IH. ring. }
  rewrite H. ring.
Qed.
Lemma constant_val z : poly_val (constant z) = z. Proof. unfold poly_val; simpl; ring. Qed.
Lemma mono_app m n : mono_val (m ++ n) = mono_val m * mono_val n.
Proof. unfold mono_val. induction m; cbn [app fold_right]; [|rewrite IHm]; ring. Qed.
Lemma times_term_val c m q : poly_val (times_term c m q) = c * mono_val m * poly_val q.
Proof.
  unfold times_term. destruct q as [k ts]. cbn [fst snd]. induction ts as [|t ts IH]; cbn [fold_right].
  - unfold poly_val; cbn [fst snd]. rewrite add_term_val. unfold terms_val, mono_val; simpl. ring.
  - set (r := fold_right _ _ ts) in *. unfold poly_val in *; cbn [fst snd] in *.
    rewrite add_term_val,mono_app.
    change (terms_val (t::ts)) with (fst t * mono_val (snd t) + terms_val ts).
    transitivity (c * mono_val m * (k + terms_val ts) + c * fst t * (mono_val m * mono_val (snd t))); [rewrite <-IH|]; ring.
Qed.
Lemma times_val p q : poly_val (times p q) = poly_val p * poly_val q.
Proof.
  unfold times. destruct p as [k ts]; cbn [fst snd]. induction ts as [|t ts IH]; cbn [fold_right].
  - rewrite combine_val,constant_val. unfold poly_val, terms_val; simpl. ring.
  - rewrite combine_val,times_term_val,IH.
    change (poly_val (k,t::ts)) with (k + (fst t * mono_val (snd t) + terms_val ts)).
    change (poly_val (k,ts)) with (k + terms_val ts). ring.
Qed.
Lemma atom_val e : poly_val (0,[(1,[e])]) = num (eval en e).
Proof. unfold poly_val, terms_val, mono_val. cbn [fst snd fold_right]. ring. Qed.
Lemma weight_items v : weight v = 1 + items_weight (items v).
Proof. destruct v; reflexivity. Qed.
Lemma items_weight_app us vs : items_weight (us ++ vs) = items_weight us + items_weight vs.
Proof. induction us; cbn [app items_weight]; [ring|]. rewrite IHus. ring. Qed.
Lemma weigh_val e : poly_val (weigh e) = weight (eval en e).
Proof.
  induction e using exp_all; cbn [weigh]; try (exact (atom_val (Size _))); try (rewrite constant_val; reflexivity).
  - induction H; [reflexivity|]. cbn [fold_right]. rewrite combine_val,IHForall,H.
    cbn [eval map weight]. ring.
  - rewrite !combine_val,constant_val,IHe1,IHe2. cbn [eval]. rewrite !weight_items. cbn [items]. rewrite items_weight_app. ring.
Qed.
Lemma count_items_val e : poly_val (count_items e) = num (eval en (Len e)).
Proof.
  induction e; try (exact (atom_val (Len _))); cbn [count_items].
  - rewrite constant_val. cbn. now rewrite map_length.
  - rewrite combine_val,IHe1,IHe2. cbn. rewrite app_length,Nat2Z.inj_add. ring.
Qed.
Lemma linear_val e : poly_val (linear e) = num (eval en e).
Proof.
  induction e; cbn [linear]; try (exact (atom_val _)); try (rewrite constant_val; reflexivity).
  - apply count_items_val.
  - apply weigh_val.
  - destruct o; rewrite ?combine_val,?times_val,IHe1,IHe2; cbn [eval num compute]; ring.
Qed.
Lemma at_most_val a b : poly_val (at_most a b) = num (eval en b) - num (eval en a).
Proof. unfold at_most. rewrite combine_val,!linear_val. ring. Qed.
Lemma less_val a b : poly_val (less a b) = num (eval en b) - num (eval en a) - 1.
Proof. unfold less. rewrite combine_val,at_most_val,constant_val. ring. Qed.

Lemma weight_pos v : 1 <= weight v.
Proof.
  induction v using val_all; simpl; [lia| |lia]. induction H; simpl in *; lia.
Qed.
Lemma surely_int_sound w e b : sat en w -> surely_int w e = Some b -> is_int (eval en e) = b.
Proof.
  intros S. assert (G: forall e, match recall w (IsInt e) with
      | None => if letters then match recall w (IsChar e) with Some true => Some false | _ => None end else None
      | known => known end = Some b -> is_int (eval en e) = b).
  { intros x. destruct (recall w (IsInt x)) as [c|] eqn:E; [intros [= <-]; exact (recall_sound _ _ _ S E)|].
    destruct letters; [|discriminate]. destruct (recall w (IsChar x)) as [[]|] eqn:C; try discriminate.
    intros [= <-]. apply (recall_sound _ _ _ S) in C. cbn [holds] in C. now destruct (eval en x). }
  destruct e; try (intros [= <-]; reflexivity); apply G.
Qed.
Lemma surely_char_sound w e b : sat en w -> surely_char w e = Some b -> is_char (eval en e) = b.
Proof.
  intros S. assert (G: forall e, match recall w (IsChar e) with
      | None => match recall w (IsInt e) with Some true => Some false | _ => None end
      | known => known end = Some b -> is_char (eval en e) = b).
  { intros x. destruct (recall w (IsChar x)) as [c|] eqn:E; [intros [= <-]; exact (recall_sound _ _ _ S E)|].
    destruct (recall w (IsInt x)) as [[]|] eqn:C; try discriminate.
    intros [= <-]. apply (recall_sound _ _ _ S) in C. cbn [holds] in C. now destruct (eval en x). }
  destruct e; try (intros [= <-]; reflexivity); apply G.
Qed.
Lemma no_character v : letters = false -> is_char v = false.
Proof. intros F. destruct v as [| |[c L]]; auto. congruence. Qed.
Lemma is_tuple_kinds v : is_tuple v = negb (is_int v) && negb (is_char v).
Proof. now destruct v. Qed.
Lemma surely_tuple_sound w e : sat en w -> surely_tuple w e = true -> is_tuple (eval en e) = true.
Proof.
  intros S. unfold surely_tuple. destruct (surely_int w e) as [[]|] eqn:I; try discriminate.
  apply (surely_int_sound _ _ _ S) in I. rewrite is_tuple_kinds,I. destruct letters eqn:L.
  - destruct (surely_char w e) as [[]|] eqn:C; try discriminate. now rewrite (surely_char_sound _ _ _ S C).
  - intros _. now rewrite no_character.
Qed.
Lemma stated_valid w : sat en w -> valid (flat_map stated w).
Proof.
  unfold sat,valid; induction w as [|[q b] w IH]; simpl; [constructor|].
  intros H; apply andb_true_iff in H as [H1 H2]. apply Forall_app; split; [|auto].
  unfold fact_holds in H1; simpl in H1; apply eqb_prop in H1.
  destruct q; destruct b; cbn [stated holds] in *; try (apply Forall_nil).
  - apply Z.leb_le in H1. apply Forall_cons; [rewrite at_most_val; lia|apply Forall_nil].
  - apply Z.leb_gt in H1. apply Forall_cons; [rewrite less_val; lia|apply Forall_nil].
  - apply val_eqb_true in H1. repeat apply Forall_cons; try apply Forall_nil;
      rewrite at_most_val; cbn [eval num]; rewrite H1; lia.
Qed.
Lemma valid_app ps qs : valid ps -> valid qs -> valid (ps ++ qs).
Proof. intros; now apply Forall_app. Qed.

Lemma whole_weight t n : Z.of_nat (length (items (eval en t))) = n -> is_int (eval en t) = false ->
  poly_val (fold_right (fun k p => combine (weigh (Part t (Const (Z.of_nat k)))) 1 p) (constant 1) (seq 0 (Z.to_nat n)))
  = weight (eval en t).
Proof.
  intros L I. destruct (eval en t) as [z|vs|c] eqn:E; [discriminate| |simpl in L; subst n; reflexivity]. simpl in L.
  assert (H: forall us, (length us <= length vs)%nat ->
     (forall k, (k < length us)%nat -> nth k us nowhere = nth (length vs - length us + k) vs nowhere) ->
     poly_val (fold_right (fun k p => combine (weigh (Part t (Const (Z.of_nat k)))) 1 p) (constant 1)
       (seq (length vs - length us) (length us))) = weight (Tup us)).
  { induction us as [|u us IH]; intros Le N; [reflexivity|].
    cbn [length seq fold_right]. rewrite combine_val.
    replace (S (length vs - S (length us)))%nat with (length vs - length us)%nat by (simpl in Le; lia).
    rewrite IH.
    - rewrite weigh_val. cbn [eval]. rewrite E. cbn [items num]. unfold at_index.
      destruct (Z.leb_spec 0 (Z.of_nat (length vs - S (length us)))); [|lia]. rewrite Nat2Z.id.
      pose proof (N 0%nat ltac:(simpl; lia)) as N0. simpl length in N0. rewrite Nat.add_0_r in N0.
      cbn [length]. rewrite <-N0. cbn [nth]. simpl. ring.
    - simpl in Le; lia.
    - intros k K. specialize (N (S k) ltac:(simpl; lia)). simpl in N. rewrite N. f_equal. simpl in Le; lia. }
  specialize (H vs ltac:(lia) ltac:(intros; f_equal; lia)). rewrite Nat.sub_diag in H.
  rewrite <-L,Nat2Z.id. exact H.
Qed.
Lemma not_negative_sound w e : sat en w -> not_negative w e = true -> 0 <= num (eval en e).
Proof.
  intros S N. unfold not_negative in N.
  assert (R: match recall w (Le (Const 0) e) with Some t => t | None => false end = true -> 0 <= num (eval en e)).
  { destruct (recall w (Le (Const 0) e)) as [t|] eqn:E; [|discriminate]. intros ->.
    apply (recall_sound _ _ _ S) in E. cbn [holds eval num] in E. now apply Z.leb_le in E. }
  destruct e; try exact (R N). now apply Z.leb_le in N.
Qed.
Lemma says_at_least_sound w t n : sat en w -> says_at_least w t n = true -> n <= Z.of_nat (length (items (eval en t))).
Proof.
  intros S H. pose proof S as A. unfold says_at_least in H. apply existsb_exists in H as ([q b]&I&H).
  unfold sat in S. rewrite forallb_forall in S. specialize (S _ I). unfold fact_holds in S. cbn [fst snd] in S. apply eqb_prop in S.
  destruct q as [ | |a c|a c| | | ]; try discriminate; destruct a; try discriminate.
  - destruct b; [destruct c; discriminate|]. cbn [holds eval num] in S. apply Z.leb_gt in S.
    assert (G: exp_eqb t a && (n <=? 1) && not_negative w c = true -> n <= Z.of_nat (length (items (eval en t)))).
    { intros G. apply andb_true_iff in G as [G N]. apply andb_true_iff in G as [G L]. apply exp_eqb_true in G as ->.
      apply Z.leb_le in L. apply (not_negative_sound _ _ A) in N. lia. }
    destruct c; try exact (G H). apply andb_true_iff in H as [G' L]. apply exp_eqb_true in G' as ->. apply Z.leb_le in L. cbn in S. lia.
  - destruct c; try discriminate. cbn [holds eval val_eqb] in S.
    destruct z,b; try discriminate; apply andb_true_iff in H as [G L]; apply exp_eqb_true in G as ->; apply Z.leb_le in L;
      try (apply Z.eqb_eq in S; lia). apply Z.eqb_neq in S. lia.
Qed.
Lemma has_at_least_sound w t : sat en w -> forall n, has_at_least w t n = true -> n <= Z.of_nat (length (items (eval en t))).
Proof.
  intros S. induction t; intros n H; cbn [has_at_least] in H; apply orb_true_iff in H as [H|H]; try discriminate;
    try exact (says_at_least_sound _ _ _ S H).
  apply IHt in H. cbn [eval items]. destruct (items (eval en t)); cbn [tl length] in *; lia.
Qed.
Lemma has_item_sound w t : sat en w -> has_item w t = true -> exists v vs, items (eval en t) = v::vs.
Proof.
  intros S H. apply (has_at_least_sound _ _ S) in H. destruct (items (eval en t)); [cbn in H; lia|eauto].
Qed.
Lemma around_valid w e : sat en w -> valid (around w e).
Proof.
  intros S. destruct e; try (constructor; fail).
  - unfold around. constructor; [rewrite at_most_val; simpl; lia|].
    destruct e; try constructor; [rewrite at_most_val; cbn [eval num items]; destruct (items (eval en e)); cbn [tl length]; lia|].
    constructor; [rewrite at_most_val; cbn [eval num items compute]; destruct (items (eval en e)); cbn [tl length]; lia|].
    destruct (has_item w e) eqn:H; [|constructor]. apply (has_item_sound _ _ S) in H as (v&vs&H).
    constructor; [|constructor]. rewrite at_most_val. cbn [eval num items compute]. rewrite H. cbn [tl length]. lia.
  - unfold around. constructor; [rewrite at_most_val; simpl; pose proof (weight_pos (eval en e)); lia|].
    apply valid_app.
    + destruct (surely_int w e) as [[]|] eqn:E; try constructor; [|constructor].
      apply (surely_int_sound _ _ _ S) in E. rewrite at_most_val. simpl. destruct (eval en e); [simpl; lia|discriminate..].
    + destruct e; try constructor; cycle 1.
      { rewrite at_most_val. cbn [eval num]. rewrite !weight_items. cbn [items]. destruct (items (eval en e)); cbn [tl items_weight]; [lia|].
        pose proof (weight_pos v). lia. }
      { destruct (has_item w e) eqn:H; [|constructor]. apply (has_item_sound _ _ S) in H as (v&vs&H).
        assert (E: num (eval en (Size (Rest e))) = num (eval en (Op Sub (Size e) (Size (item_of e (Const 0)))))).
        { cbn [eval num compute]. rewrite item_of_eval. cbn [eval num]. rewrite !weight_items. cbn [items]. rewrite H. cbn. rewrite weight_items. ring. }
        repeat constructor; rewrite at_most_val,E; lia. }
      destruct e2; try constructor.
      unfold valid. apply Forall_forall. intros p Hp. apply in_flat_map in Hp as ([q b]&Hq&Hp).
      destruct q; try destruct Hp. destruct a; try destruct Hp. destruct b0; try destruct Hp. destruct b; try destruct Hp.
      destruct (exp_eqb e1 a && (0 <=? z) && (z <? z0)) eqn:C; [|destruct Hp].
      apply andb_true_iff in C as [C C3]; apply andb_true_iff in C as [C1 C2].
      apply exp_eqb_true in C1 as <-. apply Z.leb_le in C2. apply Z.ltb_lt in C3.
      unfold sat in S. rewrite forallb_forall in S. specialize (S _ Hq). unfold fact_holds in S; simpl in S.
      apply eqb_prop in S. apply Z.eqb_eq in S.
      assert (I: is_int (eval en e1) = false) by (destruct (eval en e1); [simpl in S; lia|reflexivity..]).
      pose proof (whole_weight e1 z0 S I) as W.
      destruct Hp as [<-|[<-|[]]]; rewrite combine_val,weigh_val,W; lia.
Qed.
Lemma always_valid w ps : sat en w -> valid (always w ps).
Proof.
  intros S. unfold always,valid. apply Forall_forall. intros p H. apply in_flat_map in H as (e&_&H).
  pose proof (around_valid w e S) as V. unfold valid in V. rewrite Forall_forall in V. auto.
Qed.
Lemma squares_valid ps : valid (squares ps).
Proof.
  unfold valid; apply Forall_forall. intros q H. apply in_flat_map in H as (p&_&H).
  apply in_flat_map in H as ([c m]&_&H). cbn [snd] in H. destruct m as [|a [|b [|? ?]]]; try destruct H.
  destruct (exp_eqb a b) eqn:E.
  - apply exp_eqb_true in E as ->. cbn [map In] in H. destruct H as [<-|[<-|[<-|[]]]]; unfold poly_val; simpl.
    + nia.
    + pose proof (Z.square_nonneg (num (eval en b) + 1)). nia.
    + pose proof (Z.square_nonneg (num (eval en b) - 1)). nia.
  - cbv zeta in H. set (r := root (times_itself a p)) in H. set (s := root (times_itself b p)) in H. clearbody r s.
    cbn [map In] in H. set (x := num (eval en a)). set (y := num (eval en b)).
    destruct H as [<-|[<-|[]]]; unfold poly_val,terms_val,mono_val; cbn [fst snd fold_right]; fold x y; [pose proof (Z.square_nonneg (r * x + s * y)) as G|pose proof (Z.square_nonneg (r * x - s * y)) as G];
      ring_simplify in G; ring_simplify; exact G.
Qed.
Lemma firstn_valid n ps : valid ps -> valid (firstn n ps).
Proof. unfold valid; intros H. rewrite <-(firstn_skipn n ps) in H. now apply Forall_app in H. Qed.
Lemma products_valid ps : valid ps -> valid (products ps).
Proof.
  intros V. unfold products. cbv zeta.
  match goal with |- context[fold_right ?f [constant 1]] => assert (F: forall m, valid (fold_right f [constant 1] m)) end.
  { induction m as [|a m IH]; cbn [fold_right]; unfold valid in *; rewrite Forall_forall in *.
    - intros r [<-|[]]. rewrite constant_val. lia.
    - intros r H. assert (H': forall (A:Type) n (l:list A) x, In x (firstn n l) -> In x l)
        by (intros A n l x I; rewrite <-(firstn_skipn n l); apply in_or_app; now left).
      apply H' in H. apply in_flat_map in H as (p&Hp&H). apply H' in Hp. apply in_map_iff in H as (q&<-&Hq). apply filter_In in Hp as [Hp _].
      rewrite times_val. pose proof (V _ Hp). pose proof (IH _ Hq). nia. }
  unfold valid in *. apply Forall_forall. intros r H. apply in_flat_map in H as (m&_&H).
  pose proof (F m) as G. unfold valid in G. rewrite Forall_forall in G. exact (G _ H).
Qed.
(* Rows of numbers. *)
Section Rows.
Variable vals : positive -> Z.
Fixpoint entries (r:list (positive * Z)) := match r with [] => 0 | (i,c)::rest => c * vals i + entries rest end.
Definition row_val (r:row_of_numbers) := fst r + entries (snd r).
Lemma put_val i c r : entries (put i c r) = c * vals i + entries r.
Proof.
  induction r as [|[j d] r IH]; cbn [put entries]; [ring|]. destruct (Pos.compare_spec i j) as [->| |]; cbn [entries]; [|ring|rewrite IH; ring].
  destruct (Z.eqb_spec (c+d) 0); cbn [entries]; [|ring]. replace c with (-d) by lia. ring.
Qed.
Lemma scale_val a r : entries (map (fun t => (fst t,a * snd t)) r) = a * entries r.
Proof. induction r as [|[i c] r IH]; cbn [map entries fst snd]; [ring|rewrite IH; ring]. Qed.
Lemma blend_val a r : forall b s, entries (blend a r b s) = a * entries r + b * entries s.
Proof.
  induction r as [|[i c] r IH]; intros b s.
  - destruct s as [|[j d] s]; [cbn; ring|]. change (blend a [] b ((j,d)::s)) with (map (fun t => (fst t,b * snd t)) ((j,d)::s)).
    rewrite scale_val. cbn [entries]. ring.
  - induction s as [|[j d] s IHs].
    + change (blend a ((i,c)::r) b []) with (map (fun t => (fst t,a * snd t)) ((i,c)::r)). rewrite scale_val. cbn [entries]. ring.
    + cbn [blend]. destruct (Pos.compare_spec i j) as [->| |].
      * destruct (Z.eqb_spec (a*c+b*d) 0) as [E|]; cbn [entries]; rewrite IH; [|ring].
        transitivity ((a*c+b*d) * vals j + (a * entries r + b * entries s)); [rewrite E|]; ring.
      * cbn [entries]. rewrite IH. cbn [entries]. ring.
      * cbn [entries]. cbn [blend] in IHs. rewrite IHs. cbn [entries]. ring.
Qed.
Definition rows_hold rows := Forall (fun r => 0 <= row_val r) rows.
Lemma sides_hold i rows : rows_hold rows -> let '(up,down,without) := sides i rows in
  Forall (fun p => 0 <= fst p /\ 0 <= row_val (snd p)) up /\ Forall (fun p => 0 <= fst p /\ 0 <= row_val (snd p)) down /\ rows_hold without.
Proof.
  intros H; induction H as [|r rows R H IH]; cbn [sides]; [repeat split; constructor|]. destruct (sides i rows) as [[up down] without].
  destruct IH as (A&B&C). destruct (coefficient i (snd r)); repeat split; auto; constructor; auto; split; auto; discriminate.
Qed.
Lemma factor_divides r t : In t r -> (common_factor r | snd t).
Proof.
  induction r as [|u r IH]; [intros []|]. cbn [common_factor fold_right]. intros [->|H]; [apply Z.gcd_divide_l|].
  eapply Z.divide_trans; [apply Z.gcd_divide_r|exact (IH H)].
Qed.
Lemma divided_val g r : g <> 0 -> (forall t, In t r -> (g | snd t)) -> entries r = g * entries (map (fun t => (fst t,snd t / g)) r).
Proof.
  intros N; induction r as [|[i c] r IH]; intros H; cbn [map entries fst snd]; [ring|].
  rewrite IH by (intros t T; apply H; now right). destruct (H (i,c) (or_introl eq_refl)) as [k K]. cbn [snd] in K. subst c.
  rewrite Z.div_mul by exact N. ring.
Qed.
Lemma tighten_holds r : 0 <= row_val r -> 0 <= row_val (tighten r).
Proof.
  unfold tighten. destruct (Z.ltb_spec 1 (common_factor (snd r))) as [G|]; [|auto]. unfold row_val. cbn [fst snd].
  set (g := common_factor (snd r)) in *.
  assert (D: entries (snd r) = g * entries (map (fun t => (fst t,snd t / g)) (snd r))).
  { apply divided_val; [lia|exact (factor_divides (snd r))]. }
  intros H. rewrite D,Z.mul_comm in H. rewrite <-Z.div_add by lia. apply Z.div_pos; [exact H|lia].
Qed.
Lemma add_row_holds r rows : 0 <= row_val r -> rows_hold rows -> rows_hold (add_row r rows).
Proof.
  intros R H; induction H as [|s rows S H IH]; cbn [add_row]; [now repeat constructor|].
  destruct (same_entries _ _); [destruct (_ <? _)|]; constructor; auto.
Qed.
Lemma tidy_holds more rows : rows_hold more -> rows_hold rows -> rows_hold (tidy more rows).
Proof.
  intros M; revert rows; induction M as [|r more R M IH]; intros rows H; [exact H|]. apply IH. apply add_row_holds; [now apply tighten_holds|exact H].
Qed.
Lemma eliminate_holds i rows : rows_hold rows -> rows_hold (eliminate i rows).
Proof.
  intros H. pose proof (sides_hold i rows H) as S. unfold eliminate. destruct (sides i rows) as [[up down] without]. destruct S as (A&B&C).
  destruct (300 <? _)%nat; [exact C|]. apply tidy_holds; [|exact C]. apply Forall_flat_map. eapply Forall_impl; [|exact A]. intros [a p] [P1 P2].
  apply Forall_flat_map. eapply Forall_impl; [|exact B]. intros [b q] [Q1 Q2]. cbn [fst snd] in *.
  assert (V: 0 <= row_val (b * fst p + a * fst q,blend b (snd p) a (snd q))).
  { unfold row_val in *. cbn [fst snd]. rewrite blend_val. pose proof (Z.mul_nonneg_nonneg _ _ Q1 P2). pose proof (Z.mul_nonneg_nonneg _ _ P1 Q2). lia. }
  destruct (blend b (snd p) a (snd q)) eqn:E; [destruct (_ <? 0)|]; repeat constructor; exact V.
Qed.
Lemma search_sound fuel : forall rows, rows_hold rows -> search fuel rows = true -> False.
Proof.
  induction fuel; intros rows V H; cbn [search] in H; apply orb_true_iff in H as [H|H]; try discriminate.
  1,2: apply existsb_exists in H as ([c [|]]&Hp&H); try discriminate; simpl in H; apply Z.ltb_lt in H;
    unfold rows_hold in V; rewrite Forall_forall in V; specialize (V _ Hp); unfold row_val in V; simpl in V; lia.
  destruct (easiest rows) as [i|]; [|discriminate]. exact (IHfuel _ (eliminate_holds i rows V) H).
Qed.
End Rows.
Lemma number_val m ms n : number m ms = Some n -> mono_val (nth n ms []) = mono_val m.
Proof.
  enough (G: forall k, number_from k m ms = Some n -> (k <= n)%nat /\ mono_val (nth (n - k)%nat ms []) = mono_val m).
  { intros H. apply G in H as [_ H]. now rewrite Nat.sub_0_r in H. }
  induction ms as [|o ms IH]; cbn [number_from]; [discriminate|]. intros k. destruct (mono_eqb m o) eqn:E.
  - intros [= <-]. rewrite Nat.sub_diag. split; [lia|]. symmetry. now apply mono_eqb_val.
  - intros H. apply IH in H as [L H]. split; [lia|]. replace (n - k)%nat with (S (n - S k)) by lia. exact H.
Qed.
Section Numbered.
Variable ms : list (list exp).
Let value (i:positive) := mono_val (nth (pred (Pos.to_nat i)) ms []).
Let true_rows := rows_hold value.
Lemma row_of_holds p : 0 <= poly_val p -> true_rows (row_of ms p).
Proof.
  destruct p as [c ts]. intros P. unfold row_of. cbn [fst snd]. destruct (numbered ms ts) as [r|] eqn:E; constructor; [|constructor].
  apply tighten_holds. unfold row_val, poly_val in *. cbn [fst snd] in *.
  replace (entries _ r) with (terms_val ts); [exact P|]. clear P. revert r E. induction ts as [|[d m] ts IH]; cbn [numbered].
  - intros r [= <-]. reflexivity.
  - intros r. destruct (number m ms) as [n|] eqn:N; [|discriminate]. destruct (numbered ms ts) as [s|]; [|discriminate]. intros [= <-].
    rewrite put_val. unfold value at 1. rewrite SuccNat2Pos.id_succ. cbn [pred]. rewrite (number_val _ _ _ N),<-(IH s eq_refl). reflexivity.
Qed.
Lemma rows_of_hold ps : valid ps -> true_rows (flat_map (row_of ms) ps).
Proof. intros V. apply Forall_flat_map. eapply Forall_impl; [|exact V]. exact row_of_holds. Qed.
Lemma near_holds fuel : forall known rows, true_rows rows -> true_rows (near fuel known rows).
Proof.
  induction fuel as [|k IH]; intros known rows H; cbn [near]; [exact H|].
  destruct (partition (touches known) rows) as [found rest] eqn:P.
  assert (B: true_rows found /\ true_rows rest).
  { unfold true_rows,rows_hold in *. rewrite Forall_forall in H. split; apply Forall_forall; intros r R; apply H;
      apply (elements_in_partition _ _ P); auto. }
  destruct B as [F R]. destruct found; [constructor|]. apply Forall_app; split; [exact F|now apply IH].
Qed.
Lemma refute_sound asked rows : true_rows asked -> true_rows rows -> refute asked rows = true -> False.
Proof.
  intros A R H. unfold refute in H.
  destruct asked; apply (search_sound value) in H; auto. apply tidy_holds; [exact A|now apply near_holds].
Qed.
Definition one_holds (sides:list row_of_numbers * list row_of_numbers) := true_rows (fst sides) \/ true_rows (snd sides).
Lemma apart_holds sides : Forall one_holds sides -> forall rows, true_rows rows -> true_rows (fold_left apart sides rows).
Proof.
  intros F; induction F as [|s sides O F IH]; intros rows R; [exact R|]. cbn [fold_left]. apply IH. unfold apart.
  destruct (refute (fst s) rows) eqn:R1; [|destruct (refute (snd s) rows) eqn:R2; [|exact R]];
    (apply tidy_holds; [|exact R]); destruct O as [O|O]; auto; exfalso; [apply (refute_sound _ _ O R R1)|apply (refute_sound _ _ O R R2)].
Qed.
End Numbered.
Lemma sides_apart_hold w ms : sat en w ->
  Forall (one_holds ms) (map (fun p => (row_of ms (fst p),row_of ms (snd p))) (flat_map (sides_apart w) w)).
Proof.
  intros S. apply Forall_map,Forall_forall. intros [p q] H. apply in_flat_map in H as (f&I&H).
  destruct f as [[e|?|l m|a b|? ? ?|? ? ?|? ?] truth]; try destruct H. destruct truth; [destruct H|]. cbn [sides_apart] in H.
  destruct (both_int w a b) eqn:B; [|destruct H]. destruct H as [[= <- <-]|[]]. unfold both_int in B.
  destruct (surely_int w a) as [[]|] eqn:A1; try discriminate.
  destruct (surely_int w b) as [[]|] eqn:A2; try discriminate.
  apply (surely_int_sound _ _ _ S) in A1. apply (surely_int_sound _ _ _ S) in A2.
  assert (N: num (eval en a) <> num (eval en b)).
  { unfold sat in S. rewrite forallb_forall in S. specialize (S _ I). unfold fact_holds in S. simpl in S.
    apply eqb_prop in S. destruct (eval en a),(eval en b); try discriminate. simpl in *. now apply Z.eqb_neq. }
  unfold one_holds. cbn [fst snd].
  destruct (Z.lt_ge_cases (num (eval en a)) (num (eval en b))); [left|right]; apply row_of_holds; rewrite less_val; lia.
Qed.
Lemma equations_zero w : sat en w -> Forall (fun e => poly_val e = 0) (equations w).
Proof.
  induction w as [|[q b] w IH]; intros S; [constructor|]. unfold sat in S. cbn [forallb] in S. apply andb_true_iff in S as [F S].
  specialize (IH S). unfold equations in *. cbn [flat_map]. destruct q; try exact IH. destruct b; [|exact IH].
  constructor; [|exact IH]. unfold fact_holds in F. cbn [fst snd holds] in F. apply eqb_prop,val_eqb_true in F.
  pose proof (at_most_val b0 a) as V. unfold at_most in V. rewrite V,F. lia.
Qed.
Lemma scaled_valid eqs ps : Forall (fun e => poly_val e = 0) eqs -> valid (scaled eqs ps).
Proof.
  intros E. apply firstn_valid. unfold valid. apply Forall_forall. intros q H.
  apply in_flat_map in H as (m&_&H). destruct m as [|x [|y m]]; try destruct H.
  apply in_flat_map in H as (p&P&H). rewrite Forall_forall in E. specialize (E _ P).
  apply in_flat_map in H as ([c n]&_&H). cbn [snd] in H. destruct n as [|b n]; [destruct H|].
  destruct (leave_out (b::n) (x::y::m)) as [[|a r]|]; try destruct H as [<-|[<-|[]]]; try destruct H; rewrite times_term_val,E; lia.
Qed.
Lemma same_form_eval w a b : sat en w -> same_form w a b = true -> eval en a = eval en b.
Proof.
  intros S H. unfold same_form in H. apply orb_true_iff in H as [H|H]; [now apply exp_eqb_true in H as ->|].
  apply andb_true_iff in H as [B H]. unfold both_int in B.
  destruct (surely_int w a) as [[]|] eqn:A1; try discriminate. destruct (surely_int w b) as [[]|] eqn:A2; try discriminate.
  apply (surely_int_sound _ _ _ S) in A1. apply (surely_int_sound _ _ _ S) in A2.
  pose proof (at_most_val b a) as V. unfold at_most in V. destruct (combine _ _ _) as [c ts]. destruct c; try discriminate. destruct ts; [|discriminate].
  unfold poly_val in V. cbn in V. destruct (eval en a),(eval en b); try discriminate. cbn [num] in V. f_equal. lia.
Qed.
Lemma vanishes_zero n eqs : Forall (fun e => poly_val e = 0) eqs -> forall d, vanishes n eqs d = true -> poly_val d = 0.
Proof.
  intros E. induction n as [|n IH]; intros d H; cbn [vanishes] in H; apply orb_true_iff in H as [H|H]; try discriminate.
  1,2: unfold is_zero in H; destruct d as [c ts]; destruct c; try discriminate; destruct ts; [reflexivity|discriminate].
  apply existsb_exists in H as (e & I & H). apply andb_true_iff in H as [_ H]. rewrite Forall_forall in E. specialize (E _ I).
  apply orb_true_iff in H as [H|H]; apply IH in H; rewrite combine_val in H; lia.
Qed.
Lemma bounded_le known d : valid known -> bounded known d = true -> 0 <= poly_val d.
Proof.
  intros V H. unfold valid in V. rewrite Forall_forall in V. unfold bounded in H. apply existsb_exists in H as (p & P & H).
  apply andb_true_iff in H as [_ H]. specialize (V p P).
  pose proof (combine_val d (-1) p) as C. destruct (combine d (-1) p) as [c ts]; destruct ts; [|discriminate].
  apply Z.leb_le in H. change (poly_val (c,[])) with (c + 0) in C. lia.
Qed.
Lemma same_number_eval w a b : sat en w -> same_number w (numbers_in w) a b = true -> eval en a = eval en b.
Proof.
  intros S H. unfold same_number in H. apply orb_true_iff in H as [H|H]; [now apply exp_eqb_true in H as ->|].
  pose proof (at_most_val a b) as V. pose proof (at_most_val b a) as V'. unfold at_most in V,V'.
  assert (G: both_int w a b = true /\ num (eval en a) = num (eval en b)).
  { cbv zeta in H. destruct (snd (combine (linear a) (-1) (linear b))) eqn:D.
    - apply andb_true_iff in H as [H B]. split; [exact B|]. apply Z.eqb_eq in H.
      destruct (combine (linear a) (-1) (linear b)) as [c ts]. cbn [fst snd] in H,D. subst c ts.
      change (poly_val (0,[])) with 0 in V'. lia.
    - apply andb_true_iff in H as [B H]. split; [exact B|]. cbn [zeros bounds numbers_in] in H.
      apply orb_true_iff in H as [H|H]; [apply (vanishes_zero _ _ (equations_zero _ S)) in H; lia|].
      apply andb_true_iff in H as [H H']. apply (bounded_le _ _ (stated_valid _ S)) in H,H'. lia. }
  clear H. destruct G as [B H]. unfold both_int in B.
  destruct (surely_int w a) as [[]|] eqn:A1; try discriminate. destruct (surely_int w b) as [[]|] eqn:A2; try discriminate.
  apply (surely_int_sound _ _ _ S) in A1. apply (surely_int_sound _ _ _ S) in A2.
  destruct (eval en a),(eval en b); try discriminate. cbn [num] in H. f_equal. lia.
Qed.
Lemma twins_eval same : (forall a b, same a b = true -> eval en a = eval en b) ->
  forall a b, twins same a b = true -> eval en a = eval en b.
Proof.
  intros Same a b H. destruct a as [| | | | | | | | | |f xs i k]; try discriminate. destruct b as [| | | | | | | | | |g ys j l]; try discriminate.
  cbn [twins] in H. apply andb_true_iff in H as [H A]. apply andb_true_iff in H as [H K]. apply andb_true_iff in H as [F I].
  apply target_eqb_true in F as ->. apply index_eqb_true in I as ->. apply Nat.eqb_eq in K as ->.
  assert (M: map (option_map (eval en)) xs = map (option_map (eval en)) ys).
  { revert ys A. induction xs as [|[x|] xs IH]; intros [|[y|] ys] A; try discriminate; [reflexivity| |].
    - apply andb_true_iff in A as [A B]. cbn [map option_map]. f_equal; [now rewrite (Same _ _ A)|exact (IH _ B)].
    - cbn [map option_map]. f_equal. exact (IH _ A). }
  cbn [eval]. now rewrite M.
Qed.
Lemma twin_eval w a b : sat en w -> twin w (numbers_in w) a b = true -> eval en a = eval en b.
Proof.
  intros S. apply twins_eval. intros x y H. apply orb_true_iff in H as [H|H]; [exact (same_number_eval _ _ _ S H)|].
  revert H. apply twins_eval. intros ? ?. now apply same_number_eval.
Qed.
Lemma alike_zero w es : sat en w -> Forall (fun e => poly_val e = 0) (alike w (numbers_in w) es).
Proof.
  intros S. induction es as [|a es IH]; cbn [alike]; [constructor|]. apply Forall_app. split; [|exact IH].
  apply Forall_forall. intros p H. apply in_flat_map in H as (b&_&H).
  destruct (twin _ _ _ _) eqn:T; [|destruct H]. apply (twin_eval _ _ _ S) in T. destruct H as [<-|[]].
  pose proof (at_most_val b a) as V. unfold at_most in V. rewrite V,T. lia.
Qed.
Lemma no_less_either_valid es : Forall (fun e => poly_val e = 0) es -> valid (flat_map no_less_either es).
Proof.
  intros E. unfold valid. apply Forall_forall. intros p H. apply in_flat_map in H as (e&I&H).
  rewrite Forall_forall in E. specialize (E _ I). destruct H as [<-|[<-|[]]]; [lia|]. rewrite combine_val,constant_val,E. lia.
Qed.
Lemma known_facts_valid w extra : sat en w -> valid extra -> valid (known_facts w extra).
Proof.
  intros S V. assert (P: valid (extra ++ flat_map stated w)) by (apply valid_app; auto using stated_valid).
  unfold known_facts. set (calls := alike _ _ _). assert (C: Forall (fun e => poly_val e = 0) calls) by now apply alike_zero.
  assert (E: Forall (fun e => poly_val e = 0) (equations w ++ calls)) by (apply Forall_app; auto using equations_zero).
  repeat (apply valid_app; [solve [auto using always_valid,squares_valid,products_valid,no_less_either_valid,scaled_valid]|]).
  auto using scaled_valid.
Qed.
Local Transparent contradicts.
Lemma Forall_filter {A} (P:A -> Prop) f l : Forall P l -> Forall P (filter f l).
Proof. rewrite !Forall_forall. intros H x I. apply filter_In in I as [I _]. auto. Qed.
Lemma contradicts_sound w extra : sat en w -> valid extra -> contradicts w extra = true -> False.
Proof.
  intros S V H. pose proof (known_facts_valid w extra S V) as K. unfold contradicts in H.
  set (pairs := flat_map (sides_apart w) w) in *. set (ms := monomials _) in *. set (asked := flat_map (row_of ms) extra) in *.
  set (matters := match asked with [] => _ | _ => _ end) in *. set (rows := tidy _ []) in *.
  assert (R: rows_hold (fun i => mono_val (nth (pred (Pos.to_nat i)) ms [])) rows).
  { apply tidy_holds; [apply Forall_filter; now apply rows_of_hold|constructor]. }
  pose proof (rows_of_hold ms _ V) as Asked.
  apply orb_true_iff in H as [H|H].
  { apply orb_true_iff in H as [H|H]; [|exact (refute_sound ms _ _ Asked R H)].
    refine (refute_sound ms _ _ Asked _ H). now apply Forall_filter. }
  pose proof (sides_apart_hold w ms S) as A. fold pairs in A.
  apply Forall_filter with (f := fun sides => existsb matters (fst sides)) in A.
  destruct (filter (fun sides => existsb matters (fst sides)) _) as [|p pairs']; [discriminate|].
  refine (refute_sound ms _ _ Asked _ H). apply apart_holds; [exact A|]. apply apart_holds; [exact A|exact R].
Qed.
Local Opaque contradicts.
Lemma one_valid p : 0 <= poly_val p -> valid [p]. Proof. repeat constructor; auto. Qed.
Lemma recall_type_sound same : (forall a b, same a b = true -> eval en a = eval en b) ->
  forall w t es b, sat en w -> recall_type same w t es = Some b -> kinds en t (map (eval en) es) = b.
Proof.
  intros Same w; induction w as [|[q c] rest IH]; intros t es b S H; [discriminate|]. cbn [recall_type] in H.
  unfold sat in S. cbn [forallb] in S. apply andb_true_iff in S as [F S].
  destruct q; eauto. destruct (_ && _) eqn:E; eauto. injection H as <-.
  apply andb_true_iff in E as [T A]. apply Nat.eqb_eq in T as ->.
  assert (M: map (eval en) es = map (eval en) es0).
  { clear - Same A. revert es0 A. induction es as [|e es IHe]; intros [|f fs] A; try discriminate; [reflexivity|]. cbn [all_same] in A.
    apply andb_true_iff in A as [A1 A2]. cbn [map]. f_equal; [now apply Same|auto]. }
  rewrite M. unfold fact_holds in F. cbn [fst snd holds] in F.
  now apply eqb_prop in F.
Qed.
Lemma known_value_eval w e : sat en w -> eval en (known_value w e) = eval en e.
Proof.
  induction w as [|[q b] w IH]; intros S; [reflexivity|]. unfold sat in S. cbn [forallb] in S. apply andb_true_iff in S as [F S].
  specialize (IH S). cbn [known_value]. destruct q; try exact IH. destruct b0; try exact IH. destruct b; [|exact IH].
  destruct (exp_eqb a e) eqn:E; [|exact IH]. apply exp_eqb_true in E as <-. unfold fact_holds in F. cbn [fst snd holds] in F.
  apply eqb_prop,val_eqb_true in F. now symmetry.
Qed.
Lemma known_letter_eval w e c : sat en w -> known_letter w e = Some c -> eval en e = Char c.
Proof.
  assert (G: forall w, sat en w -> said_letter w e = Some c -> eval en e = Char c).
  { clear w. induction w as [|[q b] w IH]; intros S; [discriminate|]. unfold sat in S. cbn [forallb] in S. apply andb_true_iff in S as [F S].
    specialize (IH S). cbn [said_letter]. destruct q; try exact IH. unfold fact_holds in F. cbn [fst snd holds] in F.
    assert (L: forall x d, eval en x = Char d -> (if exp_eqb x e then Some d else said_letter w e) = Some c -> eval en e = Char c).
    { intros x d X. destruct (exp_eqb x e) eqn:E; [|exact IH]. intros [= <-]. now apply exp_eqb_true in E as <-. }
    destruct b; [apply eqb_prop,val_eqb_true in F|destruct b0; try exact IH; destruct a; exact IH].
    destruct b0; try (apply L; exact F); destruct a; try exact IH; apply L; now symmetry. }
  intros S. destruct e; try exact (G w S). now intros [= ->].
Qed.
Lemma letters_say_sound w a b t : sat en w -> letters_say w a b = Some t -> val_eqb (eval en a) (eval en b) = t.
Proof.
  intros S. unfold letters_say. destruct letters; [|discriminate]. intros H.
  assert (K: match surely_char w a,surely_char w b with
      | Some true,Some false | Some false,Some true => Some false | _,_ => None end = Some t -> val_eqb (eval en a) (eval en b) = t).
  { clear H. destruct (surely_char w a) as [x|] eqn:A; [|discriminate]. apply (surely_char_sound _ _ _ S) in A.
    destruct (surely_char w b) as [y|] eqn:B; [|destruct x; discriminate]. apply (surely_char_sound _ _ _ S) in B.
    destruct x,y; try discriminate; intros [= <-]; destruct (eval en a),(eval en b); try discriminate; reflexivity. }
  destruct (known_letter w a) as [c|] eqn:A; [|exact (K H)]. destruct (known_letter w b) as [d|] eqn:B; [|exact (K H)].
  injection H as <-. now rewrite (known_letter_eval _ _ _ S A),(known_letter_eval _ _ _ S B).
Qed.
Lemma by_values_sound w q b : sat en w -> by_values w q = Some b -> holds en q = b.
Proof.
  intros S H. destruct q; try discriminate; cbn [by_values holds] in *;
    rewrite <-(known_value_eval w a S),<-(known_value_eval w b0 S);
    destruct (known_value w a); try discriminate; destruct (known_value w b0); try discriminate; now injection H as <-.
Qed.
Theorem decide_plain_sound w q b : sat en w -> decide_plain w q = Some b -> holds en q = b.
Proof.
  intros S. unfold decide_plain. destruct (recall w q) eqn:R; [intros [= <-]; exact (recall_sound _ _ _ S R)|].
  destruct (by_values w q) eqn:V; [intros [= <-]; exact (by_values_sound _ _ _ S V)|]. clear V.
  destruct q; [| |destruct (contradicts w [less b0 a]) eqn:C1; [|destruct (contradicts w [at_most a b0]) eqn:C2; [|discriminate]]| |discriminate|discriminate|intros H; match type of H with match ?known with _ => _ end = _ => destruct known eqn:T end;
    [injection H as <-; exact (recall_type_sound _ (fun a b => same_form_eval w a b S) w _ _ _ S T)
    |exact (recall_type_sound _ (fun a b => same_number_eval w a b S) w _ _ _ S H)]].
  - intros H. exact (surely_int_sound _ _ _ S H).
  - intros H. exact (surely_char_sound _ _ _ S H).
  - intros [= <-]. simpl. destruct (Z.leb_spec (num (eval en a)) (num (eval en b0))); auto.
    exfalso. eapply contradicts_sound; [exact S| |exact C1]. apply one_valid. rewrite less_val. lia.
  - intros [= <-]. simpl. destruct (Z.leb_spec (num (eval en a)) (num (eval en b0))); auto.
    exfalso. eapply contradicts_sound; [exact S| |exact C2]. apply one_valid. rewrite at_most_val. lia.
  - destruct (exp_eqb a b0) eqn:E.
    { intros [= <-]. apply exp_eqb_true in E as ->. simpl. now apply val_eqb_true. }
    destruct (surely_int w a) as [ka|] eqn:A1; destruct (surely_int w b0) as [kb|] eqn:A2;
      try (destruct ka); try (destruct kb).
    all: try (intros H; destruct (letters_say w a b0) eqn:G; [injection H as <-; exact (letters_say_sound _ _ _ _ S G)|];
      destruct (twin w (numbers_in w) a b0) eqn:Tw; [injection H as <-; apply (twin_eval _ _ _ S) in Tw; simpl; now apply val_eqb_true|];
      apply (recall_sound _ _ _ S) in H; simpl in *;
      destruct (val_eqb (eval en a) (eval en b0)) eqn:X; destruct b; auto;
      [apply val_eqb_true in X; rewrite X in H; rewrite (proj2 (val_eqb_true _ _) eq_refl) in H; discriminate
      |apply val_eqb_true in H; rewrite H,(proj2 (val_eqb_true _ _) eq_refl) in X; discriminate]).
    all: apply (surely_int_sound _ _ _ S) in A1; apply (surely_int_sound _ _ _ S) in A2.
    + destruct (contradicts w [at_most a b0;at_most b0 a]) eqn:C1.
      * intros [= <-]. simpl. destruct (val_eqb (eval en a) (eval en b0)) eqn:X; auto.
        apply val_eqb_true in X. exfalso. eapply contradicts_sound; [exact S| |exact C1].
        repeat constructor; rewrite at_most_val,X; lia.
      * destruct (contradicts w [less a b0]) eqn:C2; [|discriminate].
        destruct (contradicts w [less b0 a]) eqn:C3; [|discriminate]. intros [= <-].
        simpl. apply val_eqb_true.
        destruct (eval en a) as [x| |] eqn:EA; [|discriminate..]. destruct (eval en b0) as [y| |] eqn:EB; [|discriminate..].
        f_equal. destruct (Z.lt_trichotomy x y) as [L|[L|L]]; auto; exfalso.
        -- eapply contradicts_sound; [exact S| |exact C2]. apply one_valid. rewrite less_val,EA,EB. simpl. lia.
        -- eapply contradicts_sound; [exact S| |exact C3]. apply one_valid. rewrite less_val,EA,EB. simpl. lia.
    + intros [= <-]. simpl. destruct (eval en a),(eval en b0); try discriminate; reflexivity.
    + intros [= <-]. simpl. destruct (eval en a),(eval en b0); try discriminate; reflexivity.
Qed.
Lemma confirms_sound w q b : sat en w -> confirms w q b = true -> holds en q = b.
Proof.
  intros S. assert (C: forall p, contradicts w [p] = true -> 0 <= poly_val p -> False).
  { intros p C V. eapply contradicts_sound; [exact S| |exact C]. now apply one_valid. }
  assert (I: forall x y, both_int w x y = true -> is_int (eval en x) = true /\ is_int (eval en y) = true).
  { intros x y B. unfold both_int in B. destruct (surely_int w x) as [[]|] eqn:X; try discriminate. destruct (surely_int w y) as [[]|] eqn:Y; try discriminate.
    split; eapply surely_int_sound; eauto. }
  destruct q as [| |x y|x y| | |]; try discriminate; destruct b; cbn [confirms holds]; intros H.
  - apply Z.leb_le. destruct (Z.le_gt_cases (num (eval en x)) (num (eval en y))); auto. exfalso. apply (C _ H). rewrite less_val. lia.
  - apply Z.leb_gt. destruct (Z.le_gt_cases (num (eval en x)) (num (eval en y))); auto. exfalso. apply (C _ H). rewrite at_most_val. lia.
  - apply andb_true_iff in H as [H L]. apply andb_true_iff in H as [B G]. apply I in B as [X Y]. apply val_eqb_true.
    destruct (eval en x) as [m| |] eqn:EX; [|discriminate..]. destruct (eval en y) as [n| |] eqn:EY; [|discriminate..]. f_equal.
    destruct (Z.lt_trichotomy m n) as [M|[M|M]]; auto; exfalso.
    + apply (C _ G). rewrite less_val,EX,EY. simpl. lia.
    + apply (C _ L). rewrite less_val,EX,EY. simpl. lia.
  - apply andb_true_iff in H as [_ H]. destruct (val_eqb (eval en x) (eval en y)) eqn:X; auto. apply val_eqb_true in X. exfalso.
    eapply contradicts_sound; [exact S| |exact H]. repeat constructor; rewrite at_most_val,X; lia.
Qed.
Lemma items_weight_pos vs : 0 <= items_weight vs.
Proof. induction vs as [|v vs IH]; cbn [items_weight]; [lia|]. pose proof (weight_pos v). lia. Qed.
Lemma item_weight u vs : In u vs -> weight u <= items_weight vs.
Proof.
  induction vs as [|v vs IH]; intros []; cbn [items_weight].
  - subst. pose proof (items_weight_pos vs). lia.
  - specialize (IH H). pose proof (weight_pos v). lia.
Qed.
Lemma sat_app w u : sat en w -> sat en u -> sat en (w ++ u).
Proof. unfold sat. rewrite forallb_app. intros -> ->. reflexivity. Qed.
Lemma swap_eval a b es : eval en a = eval en b -> map (eval en) (map (swap a b) es) = map (eval en) es.
Proof.
  intros E. rewrite map_map. apply map_ext. intros e. unfold swap. destruct (exp_eqb a e) eqn:A; [|reflexivity].
  apply exp_eqb_true in A as <-. now symmetry.
Qed.
Lemma copies_sat w a b : sat en w -> eval en a = eval en b -> sat en (copies w a b).
Proof.
  intros S E. unfold copies. apply sat_app.
  - destruct (surely_int w a) eqn:I; [|reflexivity]. apply (surely_int_sound _ _ _ S) in I.
    unfold sat. cbn [forallb]. unfold fact_holds. cbn [fst snd holds]. rewrite <- E,I. now destruct b0.
  - apply sat_app.
    { destruct letters; [|reflexivity]. destruct (surely_char w a) eqn:I; [|reflexivity]. apply (surely_char_sound _ _ _ S) in I.
      unfold sat. cbn [forallb]. unfold fact_holds. cbn [fst snd holds]. rewrite <- E,I. now destruct b0. }
    apply forallb_forall. intros f [<-|[<-|F]].
    + unfold fact_holds. cbn [fst snd holds eval num]. rewrite E,Z.leb_refl. reflexivity.
    + unfold fact_holds. cbn [fst snd holds eval num]. rewrite E,Z.leb_refl. reflexivity.
    + apply in_flat_map in F as ([q t]&Hq&F). destruct q; try destruct F.
      2:{ destruct (existsb _ _); [|destruct F]. destruct F as [<-|[]]. unfold sat in S. rewrite forallb_forall in S.
          specialize (S _ Hq). unfold fact_holds in *. cbn [fst snd holds] in *. now rewrite swap_eval. }
      destruct t; try destruct F.
      destruct (exp_eqb a e) eqn:A; [|destruct F]. destruct F as [<-|[]]. apply exp_eqb_true in A as <-.
      unfold sat in S. rewrite forallb_forall in S. specialize (S _ Hq). unfold fact_holds in *.
      cbn [fst snd holds] in *. rewrite <- E. exact S.
Qed.
Lemma same_as_sat w a b : sat en w -> eval en a = eval en b -> sat en (same_as w a b).
Proof.
  intros S E. unfold same_as, sat. cbn [forallb]. apply andb_true_iff; split; [|now apply copies_sat].
  unfold fact_holds. cbn [fst snd holds]. rewrite E. now rewrite (proj2 (val_eqb_true _ _) eq_refl).
Qed.
Lemma about_item_sat w p : sat en w -> sat en (about_item w p).
Proof.
  intros S. destruct p as [t j]. unfold about_item.
  destruct (decide_plain w (Le (Const 0) j)) as [[]|] eqn:A; try reflexivity.
  destruct (decide_plain w (Le (Len t) j)) as [[]|] eqn:B; try reflexivity.
  apply (decide_plain_sound _ _ _ S) in A. apply (decide_plain_sound _ _ _ S) in B. cbn [holds eval num] in A,B.
  assert (I: In (eval en (Part t j)) (items (eval en t))).
  { cbn [eval]. unfold at_index. rewrite A. apply nth_In. apply Z.leb_le in A. apply Z.leb_gt in B. lia. }
  unfold sat. cbn [forallb]. apply andb_true_iff; split.
  - unfold fact_holds. cbn [fst snd holds]. apply eqb_true_iff,Z.leb_le. cbn [eval num compute].
    change (at_index _ _) with (eval en (Part t j)). rewrite (weight_items (eval en t)).
    pose proof (item_weight _ _ I). lia.
  - apply forallb_forall. intros f F. apply in_flat_map in F as ([q b]&Hq&F). destruct q; try destruct F.
    { assert (Q: b = true -> eval en a = eval en b0).
      { intros ->. unfold sat in S. rewrite forallb_forall in S. specialize (S _ Hq). unfold fact_holds in S. cbn [fst snd holds] in S.
        apply eqb_prop in S. now apply val_eqb_true in S. }
      assert (K: forall known, eval en known = eval en (Part t j) -> In f (same_as w known (Part t j)) -> fact_holds en f = true).
      { intros known R I'. pose proof (same_as_sat _ _ _ S R) as C. unfold sat in C. rewrite forallb_forall in C. exact (C _ I'). }
      assert (L: b = true -> In f (if exp_eqb t a then same_as w (Part b0 j) (Part t j)
                  else if exp_eqb t b0 then same_as w (Part a j) (Part t j) else []) -> fact_holds en f = true).
      { intros B' F'. specialize (Q B'). destruct (exp_eqb t a) eqn:E.
        - apply exp_eqb_true in E as <-. apply (K _) in F'; [exact F'|]. cbn [eval]. now rewrite Q.
        - destruct (exp_eqb t b0) eqn:E'; [|destruct F']. apply exp_eqb_true in E' as <-.
          apply (K _) in F'; [exact F'|]. cbn [eval]. now rewrite Q. }
      destruct b0; destruct b; try (now destruct F); try (exact (L eq_refl F)); specialize (Q eq_refl); clear L.
      - destruct (exp_eqb j a) eqn:E; [|destruct F]. apply exp_eqb_true in E as <-.
        apply (K _) in F; [exact F|]. rewrite item_of_eval; cbn [eval] in *; now rewrite Q.
      - destruct (exp_eqb t a) eqn:E; [|destruct F]. apply exp_eqb_true in E as <-.
        apply (K _) in F; [exact F|]. rewrite item_of_eval,(known_value_eval _ _ S); cbn [eval] in *; now rewrite Q. }
    destruct b; try destruct F.
    destruct (exp_eqb t e) eqn:E; [|destruct F]. destruct F as [<-|[]]. apply exp_eqb_true in E as <-.
    unfold sat in S. rewrite forallb_forall in S. specialize (S _ Hq). unfold fact_holds in S. cbn [fst snd holds] in S.
    apply eqb_prop in S. rewrite forallb_forall in S. specialize (S _ I). unfold fact_holds. cbn [fst snd].
    rewrite (subst_holds _ _ _ _ (placed_item en (Part t j))). exact S.
Qed.
Lemma at_known_place_sat w a b : sat en w -> eval en a = eval en b -> sat en (at_known_place w a b).
Proof.
  intros S E. unfold at_known_place. destruct b; try reflexivity. destruct b1; try reflexivity.
  unfold sat. cbn [forallb]. rewrite andb_true_r. unfold fact_holds. cbn [fst snd holds].
  rewrite item_of_eval,(known_value_eval _ _ S),E. cbn [eval]. now rewrite (proj2 (val_eqb_true _ _) eq_refl).
Qed.
Lemma learn_sat news w : sat en news -> sat en w -> sat en (learn news w).
Proof.
  intros N S. unfold learn. induction news as [|f news IH]; [exact S|]. cbn [fold_right].
  unfold sat in N. cbn [forallb] in N. apply andb_true_iff in N as [F N]. specialize (IH N).
  assert (G: sat en (f :: fold_right (fun f known => match recall known (fst f) with
    | Some b => if Bool.eqb b (snd f) then known else f::known | None => f::known end) w news))
    by (unfold sat; cbn [forallb]; apply andb_true_iff; now split).
  destruct (recall _ _) as [b|]; [destruct (Bool.eqb b _); [exact IH|exact G]|exact G].
Qed.
Lemma written_items_in a e : In e (written_items a) -> In (eval en e) (items (eval en a)).
Proof.
  induction a; intros I; try destruct I; cbn [written_items eval items] in *.
  - now apply in_map.
  - apply in_app_iff in I. apply in_app_iff. destruct I; auto.
Qed.
Lemma across_sat w : sat en w -> sat en (across w).
Proof.
  intros S. unfold across. apply learn_sat; [|exact S]. apply forallb_forall. intros f F.
  apply in_flat_map in F as ([q t]&Hq&F). destruct q; try destruct F.
  2:{ destruct t; [|destruct F]. apply in_map_iff in F as (x&<-&I). apply written_items_in in I.
      unfold sat in S. rewrite forallb_forall in S. specialize (S _ Hq). unfold fact_holds in S.
      cbn [fst snd holds] in S. apply eqb_prop in S. rewrite forallb_forall in S.
      specialize (S _ I). unfold fact_holds. cbn [fst snd].
      rewrite (subst_holds _ _ _ _ (placed_item en x)). exact S. }
  destruct t; try destruct F.
  assert (E: eval en a = eval en b).
  { unfold sat in S. rewrite forallb_forall in S. specialize (S _ Hq). unfold fact_holds in S.
    cbn [fst snd holds] in S. apply eqb_prop in S. now apply val_eqb_true. }
  assert (C: sat en (at_known_place w a b ++ copies w a b ++ copies w b a))
    by (apply sat_app; [now apply at_known_place_sat|apply sat_app; now apply copies_sat]).
  unfold sat in C. rewrite forallb_forall in C. exact (C _ F).
Qed.
Lemma named_item_sat w news p : sat en w -> sat en news -> sat en (named_item w news p).
Proof.
  intros S N. unfold named_item. apply forallb_forall. intros f F.
  apply in_flat_map in F as ([q t]&Hq&F). destruct q; try destruct F. destruct t; [|destruct F].
  unfold sat in S. rewrite forallb_forall in S. specialize (S _ Hq). unfold fact_holds in S. cbn [fst snd holds] in S.
  apply eqb_prop in S. apply val_eqb_true in S.
  assert (K: forall a b, eval en a = eval en b -> In f (copies news a b) -> fact_holds en f = true).
  { intros x y E I. pose proof (copies_sat _ _ _ N E) as C. unfold sat in C. rewrite forallb_forall in C. exact (C _ I). }
  destruct (exp_eqb _ b) eqn:E; [apply exp_eqb_true in E as <-; exact (K _ _ (eq_sym S) F)|].
  destruct (exp_eqb _ a) eqn:E'; [apply exp_eqb_true in E' as <-; exact (K _ _ S F)|destruct F].
Qed.
Lemma with_items_sat ps : forall w, sat en w -> sat en (with_items ps w).
Proof.
  unfold with_items. induction ps as [|p ps IH]; intros w S; [exact S|]. cbn [fold_left]. apply IH.
  pose proof (about_item_sat w p S) as N. destruct (about_item w p) as [|f fs]; [exact S|].
  apply learn_sat; [|exact S]. apply sat_app; [now apply named_item_sat|exact N].
Qed.
Lemma informed_sat w q : sat en w -> sat en (informed w q).
Proof. intros S. now apply with_items_sat,across_sat,across_sat. Qed.
Theorem decide_here_sound w q b : sat en w -> decide_here w q = Some b -> holds en q = b.
Proof.
  intros S. unfold decide_here. destruct (decide_plain w q) eqn:D; [intros [= <-]; now apply (decide_plain_sound w)|].
  intros H. exact (decide_plain_sound _ _ _ (informed_sat w q S) H).
Qed.
End Env.
Definition with_item en v := Env (v::inputs_of en) (answers en) (followed en) (kinds en).
Lemma has_part_sound en e v : forall u, has_part u e = true -> In v (items (eval en e)) -> In v (items (eval en u)).
Proof.
  induction u; cbn [has_part]; intros W I; apply orb_true_iff in W as [W|W]; try discriminate;
    try (now apply exp_eqb_true in W as <-).
  cbn [eval items]. apply in_app_iff. apply orb_true_iff in W as [W|W]; auto.
Qed.
Lemma within_sound en u v : forall e, within e u = true -> In v (items (eval en e)) -> In v (items (eval en u)).
Proof.
  induction e; cbn [within]; intros W I; apply orb_true_iff in W as [W|W]; try discriminate;
    try (now apply (has_part_sound _ _ _ _ W)).
  apply IHe; [exact W|]. cbn [eval items] in I. destruct (items (eval en e)); [destruct I|now right].
Qed.
Lemma any_item_sat en w e v : sat en w -> In v (items (eval en e)) -> sat (with_item en v) (any_item w e).
Proof.
  intros S I. unfold sat,any_item. rewrite forallb_app. apply andb_true_iff; split.
  - pose proof (across_sat en w S) as A. unfold sat in A. rewrite forallb_forall in *. intros f F.
    apply in_flat_map in F as ([g b]&G&F). destruct g; try contradiction. destruct b; [|contradiction].
    destruct (within e e0) eqn:E; [|contradiction]. apply (within_sound en _ v) in E; [|exact I]. destruct F as [<-|[]].
    specialize (A _ G). unfold fact_holds in A. cbn [fst snd holds] in A. apply eqb_prop in A.
    rewrite forallb_forall in A. exact (A _ E).
  - rewrite forallb_forall. intros f F. apply in_map_iff in F as (g&<-&G). unfold sat in S. rewrite forallb_forall in S.
    specialize (S _ G). unfold fact_holds in *. cbn [fst snd]. rewrite (subst_holds _ (with_item en v) _ en); [exact S|].
    repeat split.
Qed.
Lemma said_length_sound en w e n : sat en w -> said_length w e = Some n -> Z.of_nat (length (items (eval en e))) = n.
Proof.
  induction w as [|[q t] w IH]; intros S H; [discriminate|].
  unfold sat in S. cbn [forallb] in S. apply andb_true_iff in S as [F S]. specialize (IH S).
  destruct q; try exact (IH H). destruct t; [|exact (IH H)].
  unfold fact_holds in F. cbn [fst snd holds] in F. apply eqb_prop in F. apply val_eqb_true in F.
  destruct b; try exact (IH H); cbn [said_length] in H.
  - destruct (exp_eqb a (Len e)) eqn:E; [|exact (IH H)]. apply exp_eqb_true in E as ->.
    cbn [eval] in F. congruence.
  - destruct (exp_eqb a e) eqn:E; [|exact (IH H)]. apply exp_eqb_true in E as ->.
    injection H as <-. rewrite F. cbn [eval items]. now rewrite map_length.
Qed.
Lemma known_length_sound en w e n : sat en w -> known_length w e = Some n -> Z.of_nat (length (items (eval en e))) = n.
Proof.
  destruct e; try exact (said_length_sound en w _ n). intros _ [= <-]. cbn [eval items]. now rewrite map_length.
Qed.
Lemma each_item_sound en w e c t b : sat en w -> each_item w e c t = Some b -> holds en (Each e c t) = b.
Proof.
  intros S. unfold each_item. destruct (known_length w e) as [n|] eqn:L; [|discriminate].
  apply (known_length_sound en _ _ _ S) in L. destruct (n <=? _); [|discriminate]. cbn zeta.
  assert (G: forall k a, (k < Z.to_nat n)%nat ->
    decide_here w (subst_query (for_item (item_of e (Const (Z.of_nat k)))) c) = Some a ->
    holds (with_item en (nth k (items (eval en e)) nowhere)) c = a).
  { intros k a K D. apply (decide_here_sound en _ _ _ S) in D.
    rewrite (subst_holds _ _ _ _ (placed_item en _)) in D. rewrite item_of_eval in D. cbn [eval num] in D.
    unfold at_index in D. rewrite (proj2 (Z.leb_le _ _) (Nat2Z.is_nonneg k)),Nat2Z.id in D. exact D. }
  destruct (forallb _ _) eqn:A.
  - intros [= <-]. cbn [holds]. apply forallb_forall. intros v V. apply (In_nth _ _ nowhere) in V as (k&K&<-).
    rewrite forallb_forall in A. specialize (A k). destruct (decide_here w _) as [a|] eqn:D in A;
      [|discriminate A; apply in_seq; lia].
    assert (I: In k (seq 0 (Z.to_nat n))) by (apply in_seq; lia). specialize (A I). apply eqb_prop in A as ->.
    apply G in D; [|lia]. unfold with_item in D. rewrite D. apply eqb_reflx.
  - destruct (existsb _ _) eqn:X; [|discriminate]. intros [= <-]. apply existsb_exists in X as (k&K&X). apply in_seq in K.
    destruct (decide_here w _) as [a|] eqn:D; [|discriminate]. apply eqb_prop in X as ->. apply G in D; [|lia].
    cbn [holds]. apply Bool.not_true_is_false. intros F. rewrite forallb_forall in F.
    specialize (F (nth k (items (eval en e)) nowhere)). unfold with_item in D. rewrite D in F.
    destruct t; discriminate F; apply nth_In; lia.
Qed.
Lemma of_any_sound en w e c t : sat en w -> of_any w e c t = true -> holds en (Each e c t) = true.
Proof.
  intros S. unfold of_any. cbn zeta. destruct (existsb _ _) eqn:X.
  { intros _. apply existsb_exists in X as ([q b]&F&E). apply andb_true_iff in E as [Q B]. cbn [fst snd] in *.
    apply query_eqb_true in Q as <-. apply eqb_prop in B as <-. cbn [holds]. apply forallb_forall. intros v I.
    pose proof (any_item_sat en w e v S I) as A. unfold sat in A. rewrite forallb_forall in A. exact (A _ F). }
  cbn [orb]. destruct (decide_here (any_item w e) c) as [b|] eqn:A; [|discriminate].
  intros E. apply eqb_prop in E as ->. cbn [holds]. apply forallb_forall. intros v I.
  rewrite <-(decide_here_sound (with_item en v) _ _ _ (any_item_sat en w e v S I) A). apply eqb_reflx.
Qed.
Lemma of_every_sound en w e c t : sat en w -> of_every w e c t = true -> holds en (Each e c t) = true.
Proof.
  intros S. unfold of_every. destruct (of_any w e c t) eqn:A; [intros _; now apply (of_any_sound en w)|cbn [orb]].
  destruct (decide_here w _) as [b|] eqn:D; [|discriminate]. intros E. apply andb_true_iff in E as [B R].
  apply eqb_prop in B as ->. apply (of_any_sound en w _ _ _ S) in R. apply (decide_here_sound en _ _ _ S) in D.
  rewrite (subst_holds _ _ _ _ (placed_item en _)),item_of_eval in D. cbn [holds] in *. rewrite rest_of_eval in R. cbn [items] in R.
  destruct (items (eval en e)) as [|v vs]; [reflexivity|]. cbn [tl] in R. cbn [forallb]. apply andb_true_iff. split; [|exact R].
  change (at_index (v::vs) (num (eval en (Const 0)))) with v in D. rewrite D. apply eqb_reflx.
Qed.
Lemma decide_as_written_sound en w q b : sat en w -> decide_as_written w q = Some b -> holds en q = b.
Proof.
  intros S. unfold decide_as_written. destruct (decide_here w q) eqn:D; [intros [= <-]; now apply (decide_here_sound en w)|].
  destruct q as [| | | |e c t| |]; try discriminate. destruct (of_every w e c t) eqn:A; [|exact (each_item_sound en w e c t b S)].
  intros [= <-]. now apply (of_every_sound en w).
Qed.
Lemma written_out_eval en w e : sat en w -> eval en (written_out w e) = eval en e.
Proof.
  induction w as [|[q b] w IH]; intros S; [reflexivity|]. unfold sat in S. cbn [forallb] in S. apply andb_true_iff in S as [F S].
  specialize (IH S). cbn [written_out]. destruct q; try exact IH. destruct b0; try exact IH. destruct b; [|exact IH].
  destruct (exp_eqb a e) eqn:E; [|exact IH]. apply exp_eqb_true in E as <-. unfold fact_holds in F. cbn [fst snd holds] in F.
  apply eqb_prop,val_eqb_true in F. now symmetry.
Qed.
Lemma filled_in_eval en w e : sat en w -> eval en (filled_in w e) = eval en e.
Proof.
  intros S. induction e; try reflexivity; cbn [filled_in].
  - rewrite item_of_eval,(written_out_eval en w _ S),IHe1,(known_value_eval en w e2 S). reflexivity.
  - cbn [eval]. now rewrite IHe.
  - cbn [eval]. now rewrite IHe.
  - now rewrite rest_of_eval,IHe.
Qed.
Lemma filled_query_holds en w q : sat en w -> holds en (filled_query w q) = holds en q.
Proof.
  intros S. destruct q; cbn [filled_query holds]; rewrite ?(filled_in_eval en w _ S); try reflexivity.
  f_equal. rewrite map_map. apply map_ext. intros e. now apply filled_in_eval.
Qed.
Theorem decide_sound en w q b : sat en w -> decide w q = Some b -> holds en q = b.
Proof.
  intros S. unfold decide. destruct (decide_as_written w q) eqn:D; [intros [= <-]; exact (decide_as_written_sound en w q _ S D)|].
  cbn zeta. destruct (query_eqb _ _); [discriminate|]. intros F. rewrite <-(filled_query_holds en w q S).
  exact (decide_as_written_sound en w _ _ S F).
Qed.
