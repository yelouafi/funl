Require Export ModeCases.
Import ListNotations.

(* Choose the mode at the call on each path. A consumer receives the
   next unused code and a frame. No body is available through 'opaque'. *)
Definition action := nat -> frame -> consumer -> result.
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
        lib i (Nat.max n (limit s)) (load s ts) (fun m r => k m (save s ts r))
      else Problem Aliased
  end.
Definition checkedBody lib d : action := fun n s k =>
  inspect lib (body d) n s (fun m r => if full r then k m r else Problem OpenReturn).
Definition opaque c : action := fun n s k =>
  repeatBounds (lower c) (upper c)
    (visit (@foldCases possible nat) (fill s) (Nat.max n (limit s)) k).
Definition exportMode lib d : action := fun n s k =>
  match lookup (modes d) s with
  | None => Problem MissingMode
  | Some c => match visible d with
    | Declared => opaque c n s k
    | Transparent => checkedBody lib d n s k
    end
  end.
Fixpoint interfaces (ds:list definition) : signatures :=
  match ds with
  | [] => fun _ _ _ _ => Problem MissingMode
  | d::ds => fun i => match i with
    | 0 => exportMode (interfaces ds) d
    | S j => interfaces ds j end
  end.

Definition litLimit (t:term) := match t with Lit n => S n | Slot _ => 0 end.
Definition argLimit ts := fold_right Nat.max 0 (map litLimit ts).
Fixpoint literals g :=
  match g with
  | Or a b | Then a b => Nat.max (literals a) (literals b)
  | Eq x y => Nat.max (litLimit x) (litLimit y)
  | Read x => litLimit x
  | Call _ ts => argLimit ts
  | Local a => literals a
  | _ => 0 end.
(* A private literal is needed while checking its own definition,
   but a client should not even enumerate it. *)
Definition exposed d :=
  match visible d with Transparent => literals (body d) | Declared => 0 end.
Fixpoint ceiling (ds:list definition) :=
  match ds with
  | [] => 0
  | d::ds => Nat.max (exposed d) (ceiling ds) end.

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
Definition budget d ds := Nat.max (literals (body d)) (ceiling ds).
Definition require prior next :=
  match prior with Problem e => Problem e | _ => next end.
Fixpoint certify (ds:list definition) :=
  match ds with
  | [] => exact 0
  | d::rest => require (certify rest)
      (checkDef (interfaces rest) (budget d rest) d)
  end.
(* Only certified libraries can give a positive public answer. *)
Definition infer ds g s :=
  match certify ds with
  | Problem e => Problem e
  | _ => inspect (interfaces ds) g (Nat.max (ceiling ds) (literals g)) s count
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
  visit (fun xs f => flat_map f xs) (inputs (directions c)) (budget d earlier)
    (fun n s =>
       let b := checkedBody (interfaces earlier) d n s count in
       match assess c b with
       | Problem CountViolation => [(s,b)]
       | _ => []
       end).
