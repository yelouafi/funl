(* Compute count intervals on one concrete request using only the visible
   tuple patterns and the numeric interfaces. Even a diagnostic never
   evaluates a private body. *)
Require Export TupleRecursion.
Import ListNotations.

Definition plusProduct b h t :=
  plus b (both (fun l u m v => Bounds (l*m) (product u v)) h t).
Fixpoint countRequest ds d w (xs y:list nat) : result :=
  let env := visibleValues ds in
  match xs with
  | [] => inspectTuple ds (baseCase d) w env (baseInput w y)
  | a::rest =>
      plusProduct (inspectStops ds d w env xs)
        (inspectTuple ds (headCase d) w env [a])
        (countRequest ds d w rest y)
  end.
Definition estimate ds d q :=
  match q with
  | Join xs y => countRequest ds d Forward xs y
  | Split zs => countRequest ds d Backward zs []
  end.

Lemma plusProduct_sound base head tail b h t :
  describes base b -> describes head h -> describes tail t ->
  describes (plusProduct base head tail) (b + h*t).
Proof.
  destruct base as [bl bu|],head as [hl hu|],tail as [tl tu|]; try exact (fun _ _ _ => I).
  intros [L B] [M H] [K T]. split; [nia|].
  destruct bu,hu as [[|]|],tu as [[|]|]; cbn [within product onUpper] in *; auto; nia.
Qed.
Lemma count_request_sound ds d w xs y : components ds d w ->
  describes (countRequest ds d w xs y) (total ds d w xs y).
Proof.
  intro C. induction xs as [|a xs IH].
  - rewrite empty_total. apply inspect_concrete,C.
  - rewrite step_total by exact C. cbn [countRequest].
    apply plusProduct_sound; [|apply inspect_concrete,C|exact IH].
    destruct w; [split;exact (le_n 0)|apply inspect_concrete,C].
Qed.
Theorem estimate_sound ds d q : components ds d (wayOf q) ->
  describes (estimate ds d q) (length (runRecursive ds d q)).
Proof. destruct q; apply count_request_sound. Qed.
Lemma count_request_exact ds d w xs y : clearLib ds -> components ds d w ->
  countRequest ds d w xs y = exact (total ds d w xs y).
Proof.
  intros V C. induction xs as [|a xs IH].
  - rewrite empty_total. apply inspect_exact; auto. apply C.
  - rewrite step_total by exact C. cbn [countRequest]. rewrite IH,
      (stops_exact _ _ _ _ _ V C), (inspect_exact _ _ _ _ _ V (proj2 C)).
    unfold plusProduct,exact. cbn [plus both onUpper].
    unfold heads. destruct (answers ds (headCase d) w [a]), (total ds d w xs y); cbn [product]; try rewrite !Nat.mul_0_r; reflexivity.
Qed.
Theorem estimate_exact ds d q : clearLib ds -> components ds d (wayOf q) ->
  estimate ds d q = exact (length (runRecursive ds d q)).
Proof. destruct q; apply count_request_exact. Qed.

(* An interval disjoint from the promise refutes it. Overlap or an
   incomplete estimate cannot disprove anything. *)
Definition refutes r n b :=
  match b with
  | Problem _ => false
  | Bounds l u => below u (atSize (minimum r) n) || below (upperAt r n) l
  end.
Definition disproves ds d r q :=
  refutes r (sizeOfCall q) (estimate ds d q).
Definition violation ds d r q :=
  ~ inside r (sizeOfCall q) (length (runRecursive ds d q)).
Lemma refutes_sound r n b k :
  describes b k -> refutes r n b = true -> ~inside r n k.
Proof.
  destruct b as [l u|]; [|discriminate].
  intros [A B] E [L U]. cbn [refutes] in E. apply orb_true_iff in E.
  destruct E as [D|D]; [destruct u|destruct (upperAt r n)]; try discriminate;
    cbn [within below] in *; apply Nat.ltb_lt in D; lia.
Qed.
Theorem disproves_sound ds d r q : components ds d (wayOf q) ->
  disproves ds d r q = true -> violation ds d r q.
Proof. intro C. eapply refutes_sound. now apply estimate_sound. Qed.
Theorem disproves_exact ds d r q : clearLib ds -> components ds d (wayOf q) ->
  (disproves ds d r q = true <-> violation ds d r q).
Proof.
  intros V C. split; [apply disproves_sound,C|].
  unfold disproves,violation,inside,boundsFor. rewrite (estimate_exact _ _ _ V C).
  cbn [refutes exact describes]. rewrite orb_true_iff.
  destruct (upperAt r (sizeOfCall q)); cbn [within below]; rewrite ?Nat.ltb_lt; intuition lia.
Qed.

Print Assumptions estimate_sound.
Print Assumptions disproves_sound.
Print Assumptions disproves_exact.

(* Check a caller-provided witness, including inputs beyond the default
   search. False conveys no evidence either way. *)
Definition against ds d q :=
  match claimFor d (wayOf q) with
  | Some r => disproves ds d r q
  | None => false
  end.
Definition rejectAt ds d q := ok (prerequisites ds d) && against ds d q.
Theorem reject_at_sound ds d q : rejectAt ds d q = true ->
  Forall (validSolution (wayOf q)) (runRecursive ds d q) /\
  exists r, claimFor d (wayOf q) = Some r /\ violation ds d r q.
Proof.
  unfold rejectAt,against. destruct (ok (prerequisites ds d)) eqn:P; [|discriminate].
  destruct (claimFor d (wayOf q)) as [r|] eqn:M; [|discriminate].
  pose proof (proj2 (permitted _ _ _ _ P M)) as C. intro H. split.
  - destruct q; apply safe_from_components; apply C.
  - exists r. split; auto. apply disproves_sound; auto.
Qed.
Theorem transparent_rejection ds d q r :
  clearLib ds -> ok (prerequisites ds d) = true ->
  claimFor d (wayOf q) = Some r ->
  (rejectAt ds d q = true <-> violation ds d r q).
Proof.
  intros V P M. unfold rejectAt,against. rewrite P,M. apply disproves_exact; auto.
  exact (proj2 (permitted _ _ _ _ P M)).
Qed.
Print Assumptions reject_at_sound.
Print Assumptions transparent_rejection.

(* The budget is the ordered list itself. Build a small default using
   the equality cases already used for tuples, with a fixed support and
   depth chosen independently of the library and both clauses. *)
Definition sampleRequests depth symbols :=
  let inputs := map (@snd _ _) (samples depth symbols) in
  let joins := fun ys => Join [] ys ::
    flat_map (fun a => [Join [a] ys; Join [a;a] ys]) (choices symbols) in
  flat_map joins inputs ++ map Split inputs.
Definition defaultRequests := sampleRequests 2 [0;1].

(* Hoist the prerequisite check out of the loop. A component problem,
   including an inconclusive component, never yields a recursive witness. *)
Definition search tests ds d :=
  if ok (prerequisites ds d) then find (against ds d) tests else None.
Lemma search_spec tests ds d :
  search tests ds d = find (rejectAt ds d) tests.
Proof.
  unfold search,rejectAt. destruct (ok (prerequisites ds d)); [reflexivity|].
  induction tests; auto.
Qed.
Definition diagnoseWith tests h ds d : result * option request :=
  match certifyWith h ds d with
  | Problem Inconclusive =>
      match search tests ds d with
      | Some q => (Problem CountViolation,Some q)
      | None => (Problem Inconclusive,None)
      end
  | c => (c,None)
  end.
Definition diagnoseOn tests := diagnoseWith tests noHints.
Definition diagnoseRecursive := diagnoseOn defaultRequests.
Definition recursiveConflict ds d := snd (diagnoseRecursive ds d).

Theorem diagnostic_acceptance tests h ds d :
  ok (fst (diagnoseWith tests h ds d)) = ok (certifyWith h ds d).
Proof.
  unfold diagnoseWith. destruct (certifyWith h ds d) as [|[]]; try reflexivity.
  destruct (search tests ds d); reflexivity.
Qed.
(* Even a bad private hypothesis can neither cause nor conceal a public
   counterexample. Successful proofs need not run the search at all. *)
Lemma certified_no_witness h ds d q :
  ok (certifyWith h ds d) = true -> rejectAt ds d q = false.
Proof.
  intro C. destruct (rejectAt ds d q) eqn:E; [|reflexivity].
  destruct (reject_at_sound _ _ _ E) as [_ [r [M N]]].
  pose proof (published_safe h ds d q) as G. unfold inferWith in G.
  rewrite (published_interface _ _ _ _ _ C), M in G.
  exfalso. apply N. exact (proj2 G).
Qed.
Theorem first_witness tests h ds d :
  snd (diagnoseWith tests h ds d) = find (rejectAt ds d) tests.
Proof.
  rewrite <- search_spec. unfold diagnoseWith.
  destruct (ok (prerequisites ds d)) eqn:P.
  - destruct (bothProved h ds d) eqn:B.
    + assert (C : ok (certifyWith h ds d) = true) by (apply verified_modes;auto).
      rewrite search_spec.
      assert (F : find (rejectAt ds d) tests = None).
      { induction tests; [reflexivity|]. cbn [find].
        now rewrite (certified_no_witness _ _ _ _ C). }
      rewrite F. destruct (certifyWith h ds d) as [|[]];reflexivity.
    + assert (C:certifyWith h ds d = Problem Inconclusive).
      { unfold certifyWith. rewrite B. destruct (prerequisites ds d); [reflexivity|discriminate]. }
      rewrite C. destruct (search tests ds d); reflexivity.
  - unfold search. rewrite P. destruct (certifyWith h ds d) as [|[]];reflexivity.
Qed.
Print Assumptions first_witness.

Theorem witness_sound tests h ds d q :
  snd (diagnoseWith tests h ds d) = Some q ->
  diagnoseWith tests h ds d = (Problem CountViolation,Some q) /\
  In q tests /\ Forall (validSolution (wayOf q)) (runRecursive ds d q) /\
  exists r, claimFor d (wayOf q) = Some r /\ violation ds d r q.
Proof.
  unfold diagnoseWith. destruct (certifyWith h ds d) as [|[]]; try discriminate.
  rewrite search_spec. destruct (find _ _) as [p|] eqn:F; [|discriminate].
  intros [= <-]. apply find_some in F as [I R].
  split; [reflexivity|]. split; [exact I|apply reject_at_sound,R].
Qed.
Theorem counterexample tests h ds d :
  ok (prerequisites ds d) = true ->
  fst (diagnoseWith tests h ds d) = Problem CountViolation ->
  exists q, snd (diagnoseWith tests h ds d) = Some q /\
    exists r, claimFor d (wayOf q) = Some r /\ violation ds d r q.
Proof.
  intros P E. assert (H:exists q, snd (diagnoseWith tests h ds d) = Some q).
  { unfold diagnoseWith,certifyWith in *. destruct (prerequisites ds d); [|discriminate].
    destruct (bothProved h ds d); [discriminate|].
    destruct (search tests ds d); [eexists;reflexivity|discriminate]. }
  destruct H as [q H]. exists q. split; auto.
  exact (proj2 (proj2 (proj2 (witness_sound _ _ _ _ _ H)))).
Qed.
Corollary recursive_witness ds d q :
  recursiveConflict ds d = Some q ->
  diagnoseRecursive ds d = (Problem CountViolation,Some q) /\
  exists r, claimFor d (wayOf q) = Some r /\
    Forall (validSolution (wayOf q)) (runRecursive ds d q) /\ violation ds d r q.
Proof.
  intro H. destruct (witness_sound defaultRequests noHints ds d q H)
    as [E [_ [T [r [M V]]]]]. split; [exact E|exists r;auto].
Qed.
Corollary recursive_counterexample ds d :
  ok (prerequisites ds d) = true ->
  fst (diagnoseRecursive ds d) = Problem CountViolation ->
  exists q, recursiveConflict ds d = Some q /\
    exists r, claimFor d (wayOf q) = Some r /\ violation ds d r q.
Proof. apply counterexample. Qed.
Print Assumptions diagnostic_acceptance.
Print Assumptions witness_sound.
Print Assumptions counterexample.
