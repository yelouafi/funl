Require Export TupleStarts TupleQueryShape.
Import ListNotations.

(* A library may mix the original certificates with a finite start.
   The latter supplies counts from zero up to a private cutoff in each
   mode, followed by the declared interval. *)
Inductive plan :=
| Ordinary (f:tupleEntry)
| Started (ds:list definition) (d:recursive) (js ss:list nat).
Definition entry p :=
  match p with
  | Ordinary f => f
  | Started ds d _ _ => Implement ds d noHints
  end.
Definition offer p :=
  match p with
  | Ordinary f => publish f
  | Started ds d js ss =>
    if certifyStarts ds d js ss then
      Modes (exportWay (entry p) Forward) (exportWay (entry p) Backward)
    else Modes (Unavailable Inconclusive) (Unavailable Inconclusive)
  end.
Theorem offers_justified ps :
  justifies (map offer ps) (map runEntry (map entry ps)).
Proof.
  intros i q r keep. unfold lookupWay,dispatch. rewrite !nth_error_map.
  destruct (nth_error ps i) as [[f|ds d js ss]|]; [| |discriminate].
  - exact (lookup_sound [f] 0 q r keep).
  - cbn [option_map offer entry].
    destruct (certifyStarts ds d js ss) eqn:C; [|destruct (wayOf q); discriminate].
    set (f:=Implement ds d noHints).
    replace (match wayOf q with
             | Forward => joins (Modes (exportWay f Forward) (exportWay f Backward))
             | Backward => splitsInto (Modes (exportWay f Forward) (exportWay f Backward))
             end) with (exportWay f (wayOf q)) by (destruct (wayOf q);reflexivity).
    unfold exportWay. cbn [f numeric relationCode].
    destruct (claimFor d (wayOf q)) as [s|] eqn:M; [|discriminate].
    intros [= <- <-]. split.
    + exact (starts_public ds d js ss q s C M).
    + unfold certifyStarts in C. rewrite !andb_true_iff in C.
      destruct (permitted _ _ _ _ (proj1 (proj1 C)) M) as [W B].
      intro K. exact (length_sound _ _ _ B W K q eq_refl).
Qed.
Definition checkPlans ps p n :=
  match shapeError (length ps) Forward p with
  | Some e => faultSummary e
  | None => analyzeQuery (map offer ps) p n
  end.
Theorem plans_sound ps p xs :
  respectsSummary (checkPlans ps p (length xs)) (runQuery (map entry ps) p xs).
Proof.
  unfold checkPlans. destruct (shapeError _ _ _); [exact I|].
  apply pipeline_sound. exact (offers_justified ps).
Qed.
Theorem ordinary_plans fs p n :
  checkPlans (map Ordinary fs) p n = checkQuery fs p n.
Proof.
  unfold checkPlans,checkQuery,inferQuery. rewrite map_length,map_map. reflexivity.
Qed.
Print Assumptions offers_justified.
Print Assumptions plans_sound.
Print Assumptions ordinary_plans.
