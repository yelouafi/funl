Require Export ModeCases.
Import ListNotations.

(* Choose the mode at the call on each path. A consumer receives the
   set of reserved values and a frame. No body is available through 'opaque'. *)
Definition action := support -> frame -> consumer -> result.
Definition signatures := nat -> action.
Definition forward (t:trace) n (k:consumer) :=
  match t with
  | [] => exact 0
  | [Give r] => k n r
  | Fault e::_ => Problem e
  | _ => Problem Outside
  end.
Fixpoint inspect (lib:signatures) g : action :=
  match g with
  | Skip => fun n s k => k n s
  | Fail => fun _ _ _ => exact 0
  | Invalid e => fun _ _ _ => Problem (issueOf e)
  | Read x => fun n s k => forward (readSlot s x) n k
  | Eq x y => fun n s k => forward (equate s x y) n k
  | Or a b => fun n s k => plus (inspect lib a n s k) (inspect lib b n s k)
  | Then a b => fun n s k => inspect lib a n s (fun m r => inspect lib b m r k)
  | Local a => fun n s k => inspect lib a n (None::s) (fun m r => k m (tl r))
  | Call i ts => fun n s k =>
      if allowed s ts then
        lib i (n ++ held s) (load s ts) (fun m r => k m (save s ts r))
      else Problem Aliased
  end.
Definition checkedBody lib d : action := fun n s k =>
  inspect lib (body d) n s (fun m r => if full r then k m r else Problem OpenReturn).
Definition opaque c : action := fun n s k =>
  repeatBounds (lower c) (upper c)
    (visit (@foldCases possible nat) (fill s) (n ++ held s) k).
Definition exportMode (declared:contract -> action) lib d : action := fun n s k =>
  match lookup (modes d) s with
  | None => Problem MissingMode
  | Some c => match visible d with
    | Declared => declared c n s k
    | Transparent => checkedBody lib d n s k
    end
  end.
Fixpoint interfacesUsing (declared:contract -> action) (ds:list definition) : signatures :=
  match ds with
  | [] => fun _ _ _ _ => Problem MissingMode
  | d::ds => fun i => match i with
    | 0 => exportMode declared (interfacesUsing declared ds) d
    | S j => interfacesUsing declared ds j end
  end.

Definition interfaces := interfacesUsing opaque.

Definition termValues (t:term) := match t with Lit n => [n] | Slot _ => [] end.
Definition argValues ts := flat_map termValues ts.
Fixpoint literals g :=
  match g with
  | Or a b | Then a b => literals a ++ literals b
  | Eq x y => termValues x ++ termValues y
  | Read x => termValues x
  | Call _ ts => argValues ts
  | Local a => literals a
  | _ => [] end.
(* A private literal is needed while checking its own definition,
   but a client should not even enumerate it. *)
Definition exposed d :=
  match visible d with Transparent => literals (body d) | Declared => [] end.
Fixpoint visibleValues (ds:list definition) :=
  match ds with
  | [] => []
  | d::ds => exposed d ++ visibleValues ds end.

Definition count : consumer := fun _ _ => exact 1.
Definition trial lib d c n s := assess c (checkedBody lib d n s count).
Definition checkMode L lib d c :=
  enumerate (inputs (directions c)) L (trial lib d c).
Fixpoint wellFormed arity (ms:list contract) :=
  match ms with
  | [] => true
  | c::ms =>
    (length (directions c) =? arity) && upto (Some (lower c)) (upper c) &&
    negb (existsb (fun b => sameMode (directions c) (directions b)) ms) &&
    wellFormed arity ms
  end.
Definition checkDef lib L d :=
  match modes d with
  | [] => Problem MissingMode
  | c::_ => if wellFormed (length (directions c)) (modes d)
            then choose (modes d) (checkMode L lib d)
            else Problem Outside
  end.
Definition basis d ds := literals (body d) ++ visibleValues ds.
Definition require prior next :=
  match prior with Problem e => Problem e | _ => next end.
Fixpoint certify (ds:list definition) :=
  match ds with
  | [] => exact 0
  | d::rest => require (certify rest)
      (checkDef (interfaces rest) (basis d rest) d)
  end.
(* Only certified libraries can give a positive public answer. *)
Definition infer ds g s :=
  match certify ds with
  | Problem e => Problem e
  | _ => inspect (interfaces ds) g (visibleValues ds ++ literals g) s count
  end.
Inductive report := Accepted | Reject | Unsupported | Unproved.
Definition verdict b :=
  match b with
  | Bounds _ _ => Accepted
  | Problem (Inconclusive | UncertainPath) => Unproved
  | Problem (BadRead | WrongShape | OpenReturn | CountViolation) => Reject
  | Problem _ => Unsupported end.

(* Inspect one listed mode of a definition with certified dependencies.
   This is diagnostic data only. The entry points are certify and infer. *)
Definition countConflicts d earlier c :=
  visit (fun xs f => flat_map f xs) (inputs (directions c)) (basis d earlier)
    (fun n s =>
       let b := checkedBody (interfaces earlier) d n s count in
       match assess c b with
       | Problem CountViolation => [(s,b)]
       | _ => []
       end).

(* Explanations are a second fold over the same cases, only on request.
   Keep a high priority cause even if only one possible completion reaches
   it. A call with maximum zero still has no continuation. Never consult
   the body behind a declared interface. *)
Definition possibleCause c : action := fun n s k =>
  match upper c with
  | Some 0 => exact 0
  | u => scale (lower c) u (enumerate (fill s) (n ++ held s) k)
  end.
Definition diagnosticInterfaces := interfacesUsing possibleCause.

(* The ordinary result is authoritative. A hint describes an abstract
   path, which need not occur in any implementation. *)
Definition explain b (diagnose:Datatypes.unit -> result) :=
  (b, match b with
      | Problem UncertainPath =>
          match diagnose tt with Problem e => Some e | _ => None end
      | _ => None end).
Fixpoint diagnoseLibrary ds :=
  match ds with
  | [] => exact 0
  | d::rest =>
      if ok (certify rest)
      then checkDef (diagnosticInterfaces rest) (basis d rest) d
      else diagnoseLibrary rest
  end.
Definition explainQuery ds g s :=
  explain (infer ds g s) (fun _ =>
    if ok (certify ds)
    then inspect (diagnosticInterfaces ds) g (visibleValues ds ++ literals g) s count
    else diagnoseLibrary ds).
Definition explainLibrary ds :=
  explain (certify ds) (fun _ => diagnoseLibrary ds).
Theorem explanation_result ds g s : fst (explainQuery ds g s) = infer ds g s.
Proof. reflexivity. Qed.
