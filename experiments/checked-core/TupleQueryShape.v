Require Export TupleCompositionSound.
Import ListNotations.

(* A well-formed pipeline has the right operand layout and an existing
   table entry at each instruction, even on a path that returns no rows.
   Mode permissions still depend on reachability. *)
Fixpoint shapeError (entries:nat) (w:way) (p:query) : option issue :=
  match p with
  | [] => None
  | Exchange::rest =>
      match w with Forward => Some WrongShape | Backward => shapeError entries w rest end
  | Invoke i v::rest =>
      if i <? entries then
        match v,w with
        | Forward,Backward | Backward,Forward => shapeError entries v rest
        | _,_ => Some WrongShape
        end
      else Some Outside
  end.
Definition checkQuery fs p n :=
  match shapeError (length fs) Forward p with
  | None => inferQuery fs p n
  | Some e => faultSummary e
  end.
Theorem check_query_sound fs p xs :
  respectsSummary (checkQuery fs p (length xs)) (runQuery fs p xs).
Proof.
  unfold checkQuery. destruct (shapeError _ _ _); [exact I|apply query_sound].
Qed.
Theorem malformed_independent fs gs p n m e :
  length fs = length gs -> shapeError (length fs) Forward p = Some e ->
  checkQuery fs p n = faultSummary e /\ checkQuery gs p m = faultSummary e.
Proof. unfold checkQuery. intros <- H. rewrite H. auto. Qed.
Theorem checked_interface_only fs gs p n :
  map publish fs = map publish gs -> checkQuery fs p n = checkQuery gs p n.
Proof.
  intro E. pose proof (f_equal (@length _) E) as L. rewrite !map_length in L.
  unfold checkQuery. rewrite L, (interface_only fs gs p n E). reflexivity.
Qed.
Print Assumptions check_query_sound.
Print Assumptions malformed_independent.
Print Assumptions checked_interface_only.
