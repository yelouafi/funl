(* Compute count intervals on one concrete request using only the visible
   tuple patterns and the numeric interfaces. Even a diagnostic never
   evaluates a private body. *)
Require Export TupleInduction.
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

(* A finite default search only changes the diagnostic for failed
   induction. The caller can also submit an arbitrary concrete request.
   Try every sampled base input with zero to two copies of a head.
   For splits include every pair of visible head classes and cover the
   base's lookahead. The last sample may carry a sentinel suffix. *)
Definition probes ds d w :=
  let env := visibleValues ds in
  match w with
  | Forward =>
      flat_map (fun z => Join [] (snd z) ::
        flat_map (fun a => [Join [a] (snd z); Join [a;a] (snd z)]) (choices env))
        (casesFor ds Forward (rules (baseCase d)))
  | Backward =>
      map (fun z => Split (snd z))
        (samples (Nat.max 2 (widest Backward (rules (baseCase d)))) env)
  end.
Lemma probe_direction ds d w q : In q (probes ds d w) -> wayOf q = w.
Proof.
  destruct w; cbn [probes]; intro H.
  - apply in_flat_map in H as [z [_ [<-|H]]]; auto.
    apply in_flat_map in H as [a [_ [<-|[<-|[]]]]]; auto.
  - apply in_map_iff in H as [z [<- _]]. reflexivity.
Qed.
Print Assumptions estimate_sound.
Print Assumptions disproves_sound.
Print Assumptions disproves_exact.
