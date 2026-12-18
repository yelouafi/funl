(* A finite sequence of calls on ground tuples. Each row holds either
   one whole (Forward) or two parts (Backward). The two parts always
   travel together. Exchange changes their order within a row. *)
Require Export TupleLengths.
Import ListNotations.

Record tupleEntry := Implement {
  numeric : list definition;
  relationCode : recursive;
  proofHints : hints
}.
Inductive instruction := Invoke (index:nat) (mode:way) | Exchange.
Definition query := list instruction.

Fixpoint readTuple (xs:frame) : option (list nat) :=
  match xs with
  | [] => Some []
  | Some a :: rest => option_map (cons a) (readTuple rest)
  | None :: _ => None
  end.
Lemma read_ground xs : readTuple (ground xs) = Some xs.
Proof. induction xs; simpl; [reflexivity|now rewrite IHxs]. Qed.
Lemma full_ground r : full r = true -> exists xs, r = ground xs.
Proof.
  induction r as [|[a|] t IH]; [exists []; reflexivity| |discriminate].
  intro F. destruct (IH F) as [xs ->]. exists (a::xs). reflexivity.
Qed.

(* The evaluator receives only functions on requests. No mode table or
   proof annotation is inspected by a call. Preserve faults explicitly. *)
Definition runEntry f := runRecursive (numeric f) (relationCode f).
Definition dispatch (lib:list (request -> list solution)) i q :=
  match nth_error lib i with Some run => run q | None => [Broken Outside] end.
Definition send lib op a :=
  match op,a with
  | _,Broken e => [Broken e]
  | Exchange,Parts x y => [Parts y x]
  | Invoke i Backward,Built z =>
      match readTuple z with
      | Some zs => dispatch lib i (Split zs)
      | None => [Broken BadRead]
      end
  | Invoke i Forward,Parts x y =>
      match readTuple x,readTuple y with
      | Some xs,Some ys => dispatch lib i (Join xs ys)
      | _,_ => [Broken BadRead]
      end
  | _,_ => [Broken WrongShape]
  end.
Definition runRows lib (p:query) t :=
  fold_left (fun rows op => flat_map (send lib op) rows) p t.
Definition runQuery fs p xs := runRows (map runEntry fs) p [Built (ground xs)].

(* The interface carries only the public count and the optional length
   equation. An absent equation forgets the length, never safety. *)
Inductive modeOffer := Available (counts:range) (preserves:bool) | Unavailable (why:issue).
Record interface := Modes { joins:modeOffer; splitsInto:modeOffer }.
Definition exportWay f w :=
  match claimFor (relationCode f) w with
  | None => Unavailable MissingMode
  | Some r => Available r (preservesLength (numeric f) (relationCode f) w)
  end.
Definition publish f :=
  match certifyWith (proofHints f) (numeric f) (relationCode f) with
  | Problem e => Modes (Unavailable e) (Unavailable e)
  | _ => Modes (exportWay f Forward) (exportWay f Backward)
  end.
Definition lookupWay (table:list interface) i w :=
  match nth_error table i with
  | Some m => match w with Forward => joins m | Backward => splitsInto m end
  | None => Unavailable Outside
  end.

(* The size of a row is the total number of elements. Split consumes
   the whole. Join consumes only the first part, of size 0 through n.
   Without a known total, constant upper bounds are still usable. *)
Definition lowerSize w total :=
  match w,total with Backward,Some n => n | _,_ => 0 end.
Definition upperCount r total :=
  match maximum r,total with
  | None,_ => None
  | Some u,Some n => Some (atSize u n)
  | Some u,None =>
      match slope u with 0 => Some (intercept u) | S _ => None end
  end.
Definition countFor w total r :=
  Bounds (atSize (minimum r) (lowerSize w total)) (upperCount r total).

Record summary := Flow {
  layout : way;
  size : option nat;
  multiplicity : result
}.
Definition faultSummary e := Flow Forward None (Problem e).
Definition callSummary table i w total :=
  match lookupWay table i w with
  | Unavailable e => faultSummary e
  | Available r keep =>
      Flow w (if keep then total else None) (countFor w total r)
  end.
Definition singleStep table op form total :=
  match op,form with
  | Exchange,Backward => Flow Backward total (exact 1)
  | Invoke i Forward,Backward => callSummary table i Forward total
  | Invoke i Backward,Forward => callSummary table i Backward total
  | _,_ => faultSummary WrongShape
  end.
Definition advance table s op :=
  match multiplicity s with
  | Problem _ => s
  | Bounds l u =>
      let next := singleStep table op (layout s) (size s) in
      Flow (layout next) (size next) (repeatBounds l u (multiplicity next))
  end.
Definition analyzeRows table p s := fold_left (advance table) p s.
Definition analyzeQuery table p n := analyzeRows table p (Flow Forward (Some n) (exact 1)).
Definition inferQuery fs p n := analyzeQuery (map publish fs) p n.

(* A client can substitute another certified implementation with the
   same interface, even if its order and actual multiplicities differ. *)
Theorem interface_only fs gs p n :
  map publish fs = map publish gs -> inferQuery fs p n = inferQuery gs p n.
Proof. unfold inferQuery. now intros ->. Qed.
Theorem run_sequence lib p q t :
  runRows lib (p++q) t = runRows lib q (runRows lib p t).
Proof. apply fold_left_app. Qed.
Theorem analyze_sequence table p q s :
  analyzeRows table (p++q) s = analyzeRows table q (analyzeRows table p s).
Proof. apply fold_left_app. Qed.

(* Exact factors remain exact even for zero and repeated answers. *)
Lemma advance_exact table op w n v m k j :
  singleStep table op w n = Flow v m (exact j) ->
  advance table (Flow w n (exact k)) op = Flow v m (exact (k*j)).
Proof.
  intro H. unfold advance. cbn [multiplicity layout size exact]. rewrite H.
  destruct k,j; try reflexivity.
  cbn [multiplicity layout size repeatBounds scale exact product]. now rewrite Nat.mul_0_r.
Qed.
Theorem branch_isolation lib p t u :
  runRows lib p (t++u) = runRows lib p t ++ runRows lib p u.
Proof.
  revert t u. induction p as [|op p IH]; intros; [reflexivity|].
  cbn [runRows fold_left]. rewrite flat_map_app. apply IH.
Qed.
Theorem continue_each lib p t :
  runRows lib p t = flat_map (fun a => runRows lib p [a]) t.
Proof.
  induction t as [|a t IH].
  - induction p; [reflexivity|]. exact IHp.
  - change (a::t) with ([a]++t).
    now rewrite branch_isolation, IH.
Qed.
Print Assumptions interface_only.
Print Assumptions run_sequence.
Print Assumptions analyze_sequence.
Print Assumptions branch_isolation.
Print Assumptions continue_each.

(* As for single recursive calls, changing even invalid annotations
   cannot alter the sequence of answers or mask a fault. *)
Definition sameEntry f g :=
  map body (numeric f) = map body (numeric g) /\
  rules (baseCase (relationCode f)) = rules (baseCase (relationCode g)) /\
  rules (headCase (relationCode f)) = rules (headCase (relationCode g)).
Lemma dispatch_erasure fs gs i q : Forall2 sameEntry fs gs ->
  dispatch (map runEntry fs) i q = dispatch (map runEntry gs) i q.
Proof.
  intro H. revert i. induction H as [|f g fs gs [B [L R]] T IH]; intros [|i];
    try reflexivity; [apply recursive_erasure;assumption|apply IH].
Qed.
Theorem query_erasure fs gs p xs : Forall2 sameEntry fs gs ->
  runQuery fs p xs = runQuery gs p xs.
Proof.
  intro E.
  assert (A: forall op rows, flat_map (send (map runEntry fs) op) rows =
                           flat_map (send (map runEntry gs) op) rows).
  { intros op rows. apply flat_map_ext. intros a.
    destruct op as [i [|]|],a; cbn [send]; try reflexivity;
      repeat match goal with |- context [readTuple ?t] => destruct (readTuple t) end;
      try reflexivity; apply dispatch_erasure,E. }
  unfold runQuery,runRows. generalize [Built (ground xs)].
  induction p; intros t; [reflexivity|]. cbn [fold_left]. rewrite A. apply IHp.
Qed.
Print Assumptions query_erasure.
