(* Rewriting by equations that hold changes no value. *)
Require Import Equal FactsSound.

Lemma map_nth_seq_items (vs:list val) : map (fun k => nth k vs nowhere) (seq 0 (length vs)) = vs.
Proof.
  apply (nth_ext _ _ nowhere nowhere); rewrite map_length,seq_length; [reflexivity|]. intros k K.
  rewrite (nth_indep _ _ (nth 0 vs nowhere)) by now rewrite map_length,seq_length.
  rewrite (map_nth (fun k => nth k vs nowhere)). now rewrite seq_nth.
Qed.
Section Written.
Variable en : env.
Notation number e := (num (eval en e)).
Lemma insert_mono order a m : mono_val en (insert order a m) = number a * mono_val en m.
Proof.
  induction m as [|b m IH]; cbn [insert]; [reflexivity|]. destruct (order a b); try reflexivity.
  unfold mono_val in *; cbn [fold_right]. rewrite IH. ring.
Qed.
Lemma sorted_mono order m : mono_val en (sorted order m) = mono_val en m.
Proof.
  unfold sorted. induction m as [|a m IH]; cbn [fold_right]; [reflexivity|]. rewrite insert_mono,IH. reflexivity.
Qed.
Lemma insert_terms order t ts : terms_val en (insert order t ts) = fst t * mono_val en (snd t) + terms_val en ts.
Proof.
  induction ts as [|s ts IH]; cbn [insert]; [reflexivity|]. destruct (order t s); try reflexivity.
  unfold terms_val in *; cbn [fold_right]. rewrite IH. ring.
Qed.
Lemma sorted_terms order ts : terms_val en (sorted order ts) = terms_val en ts.
Proof.
  unfold sorted. induction ts as [|t ts IH]; cbn [fold_right]; [reflexivity|]. rewrite insert_terms,IH. reflexivity.
Qed.
Lemma sorted_inside order ts : terms_val en (map (fun t => (fst t,sorted order (snd t))) ts) = terms_val en ts.
Proof.
  induction ts as [|t ts IH]; cbn [map]; [reflexivity|]. unfold terms_val in *; cbn [fold_right fst snd]. now rewrite IH,sorted_mono.
Qed.
Lemma product_val m : number (product m) = mono_val en m.
Proof.
  destruct m as [|a m]; [reflexivity|]. unfold product.
  assert (G: forall m e, number (fold_left (fun e b => Op Mul e b) m e) = number e * mono_val en m).
  { clear. intros m. induction m as [|b m IH]; intros e; cbn [fold_left]; [unfold mono_val; cbn; ring|].
    rewrite IH. unfold mono_val; cbn [fold_right eval num compute]. ring. }
  rewrite G. reflexivity.
Qed.
Lemma times_number_val c m : number (times_number c m) = c * mono_val en m.
Proof.
  unfold times_number. destruct (Z.eqb_spec c 1) as [->|]; [rewrite product_val; ring|].
  cbn [eval num compute]. now rewrite product_val.
Qed.
Lemma plus_number_val e z : number (plus_number e z) = number e + z.
Proof.
  unfold plus_number. destruct (Z.eqb_spec z 0) as [->|]; [ring|]. destruct (z <? 0); cbn [eval num compute]; ring.
Qed.
Lemma added_val ts : forall e, number (fold_left (fun e t => Op Add e (times_number (fst t) (snd t))) ts e) = number e + terms_val en ts.
Proof.
  induction ts as [|t ts IH]; intros e; cbn [fold_left]; [unfold terms_val; cbn; ring|]. rewrite IH.
  cbn [eval num compute]. rewrite times_number_val. unfold terms_val; cbn [fold_right]. ring.
Qed.
Lemma taken_val ts : forall e, number (fold_left (fun e t => Op Sub e (times_number (- fst t) (snd t))) ts e) = number e + terms_val en ts.
Proof.
  induction ts as [|t ts IH]; intros e; cbn [fold_left]; [unfold terms_val; cbn; ring|]. rewrite IH.
  cbn [eval num compute]. rewrite times_number_val. unfold terms_val; cbn [fold_right]. ring.
Qed.
Lemma partition_terms f ts : terms_val en (fst (partition f ts)) + terms_val en (snd (partition f ts)) = terms_val en ts.
Proof.
  induction ts as [|t ts IH]; cbn [partition]; [reflexivity|]. destruct (partition f ts) as [a b]. cbn [fst snd] in IH.
  unfold terms_val in *. destruct (f t); cbn [fst snd fold_right]; rewrite <-IH; ring.
Qed.
Lemma written_val p : number (written p) = poly_val en p.
Proof.
  unfold written,poly_val. set (ts := sorted _ _).
  assert (T: terms_val en ts = terms_val en (snd p)) by (unfold ts; now rewrite sorted_terms,sorted_inside).
  rewrite <-T,<-(partition_terms (fun t => 0 <? fst t) ts). destruct (partition _ ts) as [[|t more] less]; cbn [fst snd]; cbv zeta.
  - rewrite taken_val. unfold terms_val at 2; cbn. ring.
  - rewrite plus_number_val,taken_val,added_val,times_number_val. unfold terms_val at 3; cbn [fold_right]. unfold terms_val. ring.
Qed.
End Written.
Lemma shortest_sound en w e : sat en w -> is_int (eval en e) = true -> eval en (shortest w e) = eval en e.
Proof.
  intros S I. pose proof (linear_val en e) as L. unfold shortest.
  assert (G: forall x, is_int (eval en x) = true -> num (eval en x) = num (eval en e) -> eval en x = eval en e).
  { intros x X N. destruct (eval en x),(eval en e); try discriminate. cbn in N. now rewrite N. }
  assert (O: forall p, poly_val en p = num (eval en e) ->
      eval en (match written p with Op o a b => Op o a b | _ => e end) = eval en e).
  { intros p P. pose proof (written_val en p) as W. destruct (written p); auto. apply G; [reflexivity|]. now rewrite W. }
  destruct (linear e) as [z ts]. destruct ts as [|[c m] ts].
  - replace (match z with 0%Z | _ => Const z end) with (Const z) by now destruct z. apply G; auto.
    unfold poly_val,terms_val in L; cbn in *. lia.
  - destruct z; auto. destruct c as [|[]|]; auto. destruct m as [|x [|]]; auto. destruct ts; auto.
    destruct (surely_int w x) as [[]|] eqn:X; auto. apply (surely_int_sound _ _ _ _ S) in X.
    unfold poly_val,terms_val,mono_val in L; cbn [fold_right fst snd] in L. apply G; auto. lia.
Qed.
Lemma join_sound en a : forall b, is_tuple (eval en b) = true ->
  eval en (join a b) = Tup (items (eval en a) ++ items (eval en b)).
Proof.
  induction a; intros b B; try reflexivity.
  - destruct es as [|x xs]; [cbn; destruct (eval en b); [discriminate|now destruct b|discriminate]|].
    destruct b; try reflexivity.
    + cbn [join eval items]. now rewrite map_app.
    + destruct b1; try reflexivity. cbn [join eval items]. rewrite map_app. cbn [map app]. now rewrite app_assoc.
  - change (join (Join a1 a2) b) with (join a1 (join a2 b)).
    rewrite IHa1 by now rewrite IHa2. rewrite IHa2 by auto. cbn [eval items]. now rewrite app_assoc.
Qed.
Lemma neat_sound en w e : sat en w -> eval en (neat w e) = eval en e.
Proof.
  intros S. destruct e; try reflexivity. destruct e1; try reflexivity. destruct es; try reflexivity. cbn [neat].
  destruct (surely_tuple w e2) eqn:I; [|reflexivity]. apply (surely_tuple_sound _ _ _ S) in I.
  cbn. now destruct (eval en e2).
Qed.
Lemma joined_sound en w a b : sat en w -> eval en (joined w a b) = eval en (Join a b).
Proof.
  intros S. assert (G: eval en (if surely_tuple w b then neat w (join a b) else Join a b) = eval en (Join a b)).
  { destruct (surely_tuple w b) eqn:I; [|reflexivity]. apply (surely_tuple_sound _ _ _ S) in I.
    rewrite (neat_sound _ _ _ S). exact (join_sound en a b I). }
  unfold joined. destruct b; try exact G. destruct es; [|exact G].
  destruct (surely_tuple w a) eqn:I; [|reflexivity]. apply (surely_tuple_sound _ _ _ S) in I.
  cbn [eval map items]. rewrite app_nil_r. now destruct (eval en a).
Qed.
Lemma item_in_eval en w i : sat en w -> forall e, eval en (item_in w e i) = at_index (items (eval en e)) (num (eval en i)).
Proof.
  intros S e. induction e; try exact (item_of_eval en _ i).
  assert (G: forall z, i = Const z -> eval en (if (0 <=? z) && has_at_least w e1 (z + 1) then item_in w e1 i else item_of (Join e1 e2) i)
      = at_index (items (eval en (Join e1 e2))) (num (eval en i))).
  { intros z ->. destruct ((0 <=? z) && has_at_least w e1 (z + 1)) eqn:B; [|exact (item_of_eval en _ _)].
    apply andb_true_iff in B as [Z L]. apply (has_at_least_sound _ _ _ S) in L. rewrite IHe1. cbn [eval items num]. unfold at_index. rewrite Z.
    apply Z.leb_le in Z. rewrite app_nth1; [reflexivity|]. lia. }
  destruct e1; try exact (item_of_eval en _ i); (destruct i; try exact (item_of_eval en _ _); exact (G _ eq_refl)).
Qed.
Lemma rest_in_eval en w e : sat en w -> eval en (rest_in w e) = Tup (tl (items (eval en e))).
Proof.
  intros S. assert (N: eval en (neat w (rest_of e)) = Tup (tl (items (eval en e)))) by now rewrite (neat_sound _ _ _ S),rest_of_eval.
  destruct e; try exact N.
  assert (G: eval en (if has_at_least w e1 1 then joined w (rest_of e1) e2 else rest_of (Join e1 e2)) = Tup (tl (items (eval en (Join e1 e2))))).
  { destruct (has_at_least w e1 1) eqn:L; [|apply rest_of_eval]. apply (has_at_least_sound _ _ _ S) in L.
    rewrite (joined_sound _ _ _ _ S). cbn [eval items]. rewrite rest_of_eval. cbn [items].
    destruct (items (eval en e1)); [cbn in L; lia|reflexivity]. }
  destruct e1; try exact G; exact N.
Qed.
Lemma without_first_sound xs : forall ys zs, without_first xs ys = Some zs -> ys = xs ++ zs.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] zs H; cbn [without_first] in H; try discriminate; try (now injection H as <-).
  destruct (exp_eqb x y) eqn:E; [|discriminate]. apply exp_eqb_true in E as <-. cbn [app]. f_equal. now apply IH.
Qed.
Lemma after_sound en l : forall e c, after l e = Some c -> eval en e = Tup (items (eval en l) ++ items (eval en c)).
Proof.
  assert (A: forall l e c, match e with Join x c => if exp_eqb l x then Some c else None | _ => None end = Some c ->
    eval en e = Tup (items (eval en l) ++ items (eval en c))).
  { intros k e c H. destruct e as [| | | | | | |e1 e2| | |]; try discriminate. destruct (exp_eqb k e1) eqn:E; [|discriminate].
    apply exp_eqb_true in E as <-. injection H as <-. reflexivity. }
  induction l; intros e d H; try exact (A _ _ _ H).
  - cbn [after] in H. destruct e as [| | | | | | |e1 e2| | |]; try discriminate. destruct e1; try discriminate.
    destruct (without_first _ _) as [zs|] eqn:F; [|discriminate]. apply without_first_sound in F as ->.
    cbn [eval items]. rewrite map_app. destruct zs; injection H as <-; cbn [eval items map app]; now rewrite <-?app_assoc,?app_nil_r.
  - cbn [after] in H. destruct (after l1 e) as [m|] eqn:F; [|discriminate]. rewrite (IHl1 _ _ F),(IHl2 _ _ H). cbn [eval items].
    now rewrite app_assoc.
Qed.
Section Rules.
Variable en : env.
Definition valid (rules:list rule) := forall r, In r rules -> eval en (fst (fst r)) = eval en (fst (snd r)).

Lemma rewrite_top_eval rules e : valid rules -> eval en (fst (rewrite_top rules e)) = eval en (fst e).
Proof.
  intros V. unfold rewrite_top.
  enough (G: eval en (fst (match find (fun r => Z.eqb (snd (fst r)) (snd e) && exp_eqb (fst (fst r)) (fst e)) rules with Some r => snd r | None => e end)) = eval en (fst e))
    by (destruct e as [x h]; cbn [fst snd] in *; destruct x; auto).
  match goal with |- context [match ?found with _ => _ end] => destruct found as [r|] eqn:F; [|reflexivity] end.
  apply find_some in F as [I E]. apply andb_true_iff in E as [_ E]. apply exp_eqb_true in E. rewrite <-E. symmetry. now apply V.
Qed.
Section World.
Variable w : world.
Hypothesis S : sat en w.
Lemma rewrite_front_eval rules e : valid rules -> eval en (rewrite_front w rules e) = eval en e.
Proof.
  intros V. induction rules as [|r rules IH]; [reflexivity|]. cbn [rewrite_front].
  assert (G: eval en (rewrite_front w rules e) = eval en e) by (apply IH; intros q Q; apply V; now right).
  assert (E := V r (or_introl eq_refl)). destruct (fst (fst r)) as [| | | | | | |x y| | |]; try exact G.
  destruct (after (Join x y) e) as [c|] eqn:F; [|exact G]. rewrite (joined_sound _ _ _ _ S). cbn [eval].
  rewrite <-E. symmetry. exact (after_sound _ _ _ _ F).
Qed.
Lemma rewrite_once_eval rules e : valid rules -> eval en (fst (rewrite_once w rules e)) = eval en e.
Proof.
  intros V. induction e using exp_all; cbn [rewrite_once]; rewrite (rewrite_top_eval _ _ V); cbn [eval fst]; auto.
  - f_equal. rewrite !map_map. induction H; simpl; f_equal; auto.
  - now rewrite (item_in_eval _ _ _ S),IHe1,IHe2.
  - destruct (rewrite_once w rules e) as [a h]. cbn [fst eval] in *. now rewrite IHe.
  - destruct (rewrite_once w rules e) as [a h]. cbn [fst eval] in *. now rewrite IHe.
  - rewrite (rewrite_front_eval _ _ V),(joined_sound _ _ _ _ S). cbn [eval]. now rewrite IHe1,IHe2.
  - now rewrite (rest_in_eval _ _ _ S),IHe.
  - rewrite (shortest_sound _ _ _ S) by reflexivity. cbn [eval]. now rewrite IHe1,IHe2.
  - do 3 f_equal. rewrite !map_map. induction H; simpl; auto. f_equal; auto. destruct x; simpl; f_equal; auto.
Qed.
Lemma simplest_eval rules e : valid rules -> eval en (simplest w rules e) = eval en e.
Proof.
  intros V. unfold simplest,simplest_weighed. generalize 8%nat. intros n; revert e; induction n as [|n IH]; intros e; [reflexivity|].
  cbn [rewrite]. cbv zeta. destruct (exp_eqb e _); [now apply rewrite_once_eval|]. now rewrite IH,rewrite_once_eval.
Qed.
Lemma add_rule_valid rules p : valid rules -> eval en (fst p) = eval en (snd p) -> valid (add_rule w rules p).
Proof.
  intros V E. unfold add_rule. cbv zeta. destruct (exp_eqb _ _); [exact V|].
  assert (A: eval en (simplest w rules (fst p)) = eval en (simplest w rules (snd p))) by now rewrite !(simplest_eval _ _ V).
  unfold simplest in A.
  destruct (then_by _ _); intros r I; destruct I as [I|I]; try (now apply V); rewrite <-I; cbn [fst snd]; congruence.
Qed.
End World.
Lemma spelled_out_eval w e n : sat en w -> surely_tuple w e = true -> eval en (Len e) = Int n ->
  eval en e = eval en (spelled_out e n).
Proof.
  intros S I L. apply (surely_tuple_sound _ _ _ S) in I. cbn [eval] in L. injection L as <-. unfold spelled_out. rewrite Nat2Z.id.
  destruct (eval en e) as [|vs|] eqn:E; [discriminate| |discriminate]. cbn [eval items]. f_equal. rewrite map_map.
  rewrite <-(map_nth_seq_items vs) at 1. apply map_ext. intros k. rewrite item_of_eval,E. cbn [eval num items]. unfold at_index.
  now rewrite (proj2 (Z.leb_le _ _) (Nat2Z.is_nonneg k)),Nat2Z.id.
Qed.
Lemma rest_after_eval n e : is_tuple (eval en e) = true -> eval en (rest_after n e) = Tup (skipn n (items (eval en e))).
Proof.
  intros T. induction n as [|n IH]; cbn [rest_after].
  - destruct (eval en e); [discriminate|reflexivity|discriminate].
  - rewrite rest_of_eval,IH. cbn [items]. f_equal. generalize (items (eval en e)). clear. induction n as [|n IH]; intros [|v vs]; auto. exact (IH vs).
Qed.
Lemma taken_apart_eval w e n : sat en w -> surely_tuple w e = true -> (Z.of_nat n <= Z.of_nat (length (items (eval en e))))%Z ->
  eval en e = eval en (taken_apart e n).
Proof.
  intros S I L. apply (surely_tuple_sound _ _ _ S) in I. unfold taken_apart,spelled_out. cbn [eval]. rewrite (rest_after_eval _ _ I),Nat2Z.id. cbn [items].
  destruct (eval en e) as [|vs|] eqn:E; [discriminate| |discriminate]. cbn [items] in *. f_equal. rewrite <-(firstn_skipn n vs) at 1. f_equal.
  rewrite map_map. rewrite <-(map_nth_seq_items (firstn n vs)). rewrite firstn_length_le by lia.
  apply map_ext_in. intros k K. apply in_seq in K. rewrite item_of_eval,E. cbn [eval num items]. unfold at_index.
  rewrite (proj2 (Z.leb_le _ _) (Nat2Z.is_nonneg k)),Nat2Z.id. rewrite <-(firstn_skipn n vs) at 2. rewrite app_nth1; [reflexivity|]. rewrite firstn_length_le; lia.
Qed.
Lemma rest_after_same n a b : eval en a = eval en b -> eval en (rest_after n a) = eval en (rest_after n b).
Proof. intros E. induction n as [|n IH]; cbn [rest_after]; [exact E|]. now rewrite !rest_of_eval,IH. Qed.
Lemma by_items_valid w a b : sat en w -> eval en a = eval en b -> forall p, In p (by_items w a b) -> eval en (fst p) = eval en (snd p).
Proof.
  intros S E p I. unfold by_items in I. cbv zeta in I. destruct (_ || _); [destruct I|]. apply in_app_or in I as [I|[<-|[]]].
  - apply in_map_iff in I as (k&<-&_). cbn [fst snd]. now rewrite !item_of_eval,E.
  - cbn [fst snd]. rewrite !(neat_sound _ _ _ S). now apply rest_after_same.
Qed.
Lemma by_length_valid w f : sat en w -> In f w -> forall p, In p (by_length w f) -> eval en (fst p) = eval en (snd p).
Proof.
  intros S F p I. pose proof S as S'. unfold sat in S'. rewrite forallb_forall in S'. specialize (S' _ F). unfold fact_holds in S'.
  assert (G: forall e, In p (if surely_tuple w e then map (fun n => (e,taken_apart e n)) (filter (fun n => has_at_least w e (Z.of_nat n)) [1;2]%nat) else []) ->
      eval en (fst p) = eval en (snd p)).
  { intros e G. destruct (surely_tuple w e) eqn:K; [|destruct G]. apply in_map_iff in G as (n&<-&G). apply filter_In in G as [_ G].
    apply (taken_apart_eval w); auto. now apply (has_at_least_sound _ _ _ S). }
  destruct f as [q b]. unfold by_length in I.
  destruct q as [| |a c|a c| | |]; try destruct I; destruct a; try destruct I.
  - destruct b; [|destruct c; exact (G _ I)]. destruct c; try destruct I. destruct (surely_tuple w a) eqn:K; [|destruct I]. cbn [andb] in I.
    destruct (Z.leb_spec z 0); [|destruct I]. destruct I as [<-|[]]. cbn [fst snd holds eval num] in *. apply eqb_prop,Z.leb_le in S'.
    apply (surely_tuple_sound _ _ _ S) in K. destruct (eval en a) as [|[|v vs]|]; try discriminate; [reflexivity|]. cbn [items length] in S'. lia.
  - destruct c; try destruct I. destruct z; try destruct I. destruct b; [destruct I|exact (G _ I)].
Qed.
Lemma equations_valid w : sat en w -> forall p, In p (equations_of w) -> eval en (fst p) = eval en (snd p).
Proof.
  intros S p I. unfold equations_of in I. apply in_flat_map in I as ([q t]&F&I).
  apply in_app_or in I as [I|I]; [|exact (by_length_valid w _ S F p I)].
  destruct q as [| | |a b| | |]; try destruct I. destruct t; [|destruct I].
  assert (E: eval en a = eval en b).
  { unfold sat in S. rewrite forallb_forall in S. specialize (S _ F). unfold fact_holds in S. cbn [fst snd holds] in S.
    apply eqb_prop in S. now apply val_eqb_true. }
  apply in_app_or in I as [I|I]; [destruct (_ || _); [destruct I|destruct I as [<-|I]; [exact E|exact (by_items_valid w a b S E p I)]]|]. destruct a; try destruct I. destruct b; try destruct I.
  destruct (surely_tuple w a) eqn:K; [|destruct I]. cbn [andb] in I. destruct (_ <=? _)%Z; [|destruct I]. destruct I as [<-|[]].
  exact (spelled_out_eval w a z S K E).
Qed.
Lemma overlaps_sound k l p : In p (overlaps k l) ->
  Tup (items (eval en k) ++ items (eval en (snd p))) = Tup (items (eval en (fst p)) ++ items (eval en l)).
Proof.
  revert p. induction k; intros p I; try destruct I. cbn [overlaps] in I. apply in_app_or in I as [I|I].
  - destruct (after k2 l) as [z|] eqn:F; [|destruct I]. destruct I as [<-|[]]. apply (after_sound en) in F.
    cbn [fst snd eval items]. rewrite F. cbn [items]. now rewrite app_assoc.
  - apply in_map_iff in I as (q&<-&I). apply IHk2 in I. injection I as I. cbn [fst snd eval items].
    now rewrite <-!app_assoc,I.
Qed.
Lemma crossed_valid w most rules : sat en w -> valid rules -> forall p, In p (crossed w most rules) -> eval en (fst p) = eval en (snd p).
Proof.
  intros S V p I. unfold crossed in I. cbv zeta in I. destruct (_ <? _)%nat; [destruct I|]. apply filter_In in I as [I _]. apply in_flat_map in I as (r&R&I). apply in_flat_map in I as (s&T&I).
  apply in_map_iff in I as (q&<-&I). apply filter_In in R as [R _]. apply filter_In in T as [T _]. apply overlaps_sound in I.
  cbn [fst snd]. rewrite !(joined_sound _ _ _ _ S). cbn [eval]. apply V in R. apply V in T. destruct r as [[]],s as [[]]. cbn [fst snd] in *. rewrite R,T in I. exact I.
Qed.
Lemma rules_valid w : sat en w -> valid (rules_of w).
Proof.
  intros S. unfold rules_of. cbv zeta. pose proof (equations_valid w S) as E. revert E. generalize (equations_of w). intros all E. generalize (fold_right (fun p most => Z.max (heft (fst p)) (Z.max (heft (snd p)) most)) 0%Z all). intros most.
  assert (G: forall ps rules, (forall p, In p ps -> eval en (fst p) = eval en (snd p)) -> valid rules -> valid (fold_left (add_rule w) ps rules)).
  { intros ps. induction ps as [|p ps IH]; intros rules I V; [exact V|]. cbn [fold_left]. apply IH; [intros; apply I; now right|].
    apply (add_rule_valid w S); [exact V|]. apply I. now left. }
  assert (V: valid []) by (intros r []). revert V. generalize (@nil rule). generalize 8%nat. intros n. induction n as [|n IH]; intros rules V; [exact V|].
  cbn [all_rules]. cbv zeta. destruct (_ =? _)%nat; [exact V|]. apply IH,G; auto.
  intros p I. apply in_app_or in I as [I|I]; [now apply E|exact (crossed_valid w most rules S V p I)].
Qed.
Lemma simplest_query_holds w rules q : sat en w -> valid rules -> holds en (simplest_query w rules q) = holds en q.
Proof.
  intros S V. destruct q; cbn [simplest_query holds]; rewrite ?(simplest_eval _ S _ _ V); auto.
  - rewrite map_map. rewrite (map_ext _ (option_map (eval en))); [reflexivity|].
    intros [e|]; cbn [option_map]; [|reflexivity]. now rewrite (simplest_eval _ S _ _ V).
  - rewrite map_map. f_equal. apply map_ext. intros e. exact (simplest_eval _ S _ _ V).
Qed.
Lemma simplified_sat w : sat en w -> sat en (simplified w).
Proof.
  intros S. pose proof (rules_valid w S) as V. pose proof S as W. unfold sat,simplified in S |- *. cbv zeta. rewrite forallb_forall in *.
  intros f I. apply in_map_iff in I as (g&<-&G). unfold fact_holds. cbn [fst snd]. rewrite (simplest_query_holds _ _ _ W V). exact (S _ G).
Qed.
End Rules.
