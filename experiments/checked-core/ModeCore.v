(* A finite numeric fragment. Slot zero is the nearest binder.
   Calls have their own frame. A definition refers only to earlier ones. *)
From Coq Require Export List Bool Arith Lia.
Import ListNotations.

Definition cell := option nat.
Definition frame := list cell.
Inductive term := Slot (i:nat) | Lit (n:nat).
Definition get (s:frame) t : cell :=
  match t with Slot i => nth i s None | Lit n => Some n end.
Fixpoint put (i:nat) (a:cell) (s:frame) : frame :=
  match i,s with
  | _,[] => []
  | 0,_::r => a::r
  | S j,b::r => b::put j a r
  end.
Definition write s t a :=
  match t with Lit _ => s | Slot i => put i a s end.
Definition load s ts := map (get s) ts.
Fixpoint save (s:frame) ts (r:frame) :=
  match ts,r with
  | t::ts',a::r' => save (write s t a) ts' r'
  | _,_ => s
  end.
Definition present (x:cell) := match x with Some _ => true | None => false end.
Definition mode s := map present s. (* true = in, false = out *)
Definition full s := forallb present s.
Definition validTerm (s:frame) t :=
  match t with Lit _ => true | Slot i => i <? length s end.
Fixpoint distinct (l:list nat) :=
  match l with
  | [] => true
  | n::ns => negb (existsb (Nat.eqb n) ns) && distinct ns
  end.
Definition outputs s ts :=
  flat_map (fun t => match t with
    | Slot i => if present (get s t) then [] else [i]
    | Lit _ => [] end) ts.
Definition allowed s ts := forallb (validTerm s) ts && distinct (outputs s ts).

Inductive issue := Outside | MissingMode | Aliased | FreshLink
  | BadRead | WrongShape | OpenReturn | CountViolation | Inconclusive | UncertainPath.
Definition issueEq : forall a b:issue, {a=b}+{a<>b}. decide equality. Defined.
Inductive answer := Give (s:frame) | Fault (why:issue).
Definition trace := list answer.
Definition unit s := [Give s].
Definition error e := [Fault e].
Definition follow (k:frame -> trace) a :=
  match a with Give s => k s | Fault e => error e end.
Definition bind (r:trace) k := flat_map (follow k) r.
Definition equate s x y :=
  if validTerm s x && validTerm s y then
    match x,y with
    | Lit _, Lit _ => error Outside
    | _,_ =>
      match get s x,get s y with
      | None,None => error FreshLink
      | Some a,Some b => if a =? b then unit s else []
      | Some a,None => unit (write s y (Some a))
      | None,Some b => unit (write s x (Some b))
      end
    end
  else error BadRead.
Definition readSlot s x := if present (get s x) then unit s else error BadRead.
Definition finish s := if full s then unit s else error OpenReturn.

(* The model has no tuple values, arithmetic solver or comparisons.
   Expose their boundaries without allowing arbitrary injected reports. *)
Inductive excluded := TupleAsNumber | ComputedArgument | Comparison.
Definition issueOf form :=
  match form with TupleAsNumber => WrongShape | _ => Outside end.
Inductive goal :=
| Skip | Fail | Eq (x y:term) | Read (x:term)
| Or (a b:goal) | Then (a b:goal) | Local (body:goal)
| Call (id:nat) (args:list term)
| Invalid (form:excluded).
Record contract := Spec { directions:list bool; lower:nat; upper:option nat }.
Inductive visibility := Transparent | Declared.
Record definition := Def { visible:visibility; modes:list contract; body:goal }.

Fixpoint sameMode (xs ys:list bool) :=
  match xs,ys with
  | [],[] => true
  | x::xs',y::ys' => Bool.eqb x y && sameMode xs' ys'
  | _,_ => false
  end.
Definition lookup ms s := find (fun c => sameMode (directions c) (mode s)) ms.

(* The operational semantics is parameterised by the bodies of callees. *)
Definition implementation := nat -> frame -> trace.
Definition invoke (f:implementation) id ts s :=
  if allowed s ts then bind (f id (load s ts)) (fun r => unit (save s ts r))
  else error Aliased.
Fixpoint run (f:implementation) g (s:frame) : trace :=
  match g with
  | Skip => unit s | Fail => []
  | Eq x y => equate s x y
  | Read x => readSlot s x
  | Invalid e => error (issueOf e)
  | Or a b => run f a s ++ run f b s
  | Then a b => bind (run f a s) (run f b)
  | Local a => bind (run f a (None::s)) (fun r => unit (tl r))
  | Call id ts => invoke f id ts s
  end.
(* The public evaluator sees only goals. Neither mode lookup nor an
   output contract can change the answers of a program. *)
Fixpoint bare (bs:list goal) : implementation :=
  match bs with
  | [] => fun _ _ => error MissingMode
  | g::rest => fun i => match i with
    | 0 => run (bare rest) g
    | S j => bare rest j end
  end.

Definition program ds := bare (map body ds).

Theorem same_bodies ds ds' :
  map body ds = map body ds' -> program ds = program ds'.
Proof. unfold program. intros ->. reflexivity. Qed.

(* Instrumentation for checking. A monitor records a missing direction
   or incomplete return even if the enclosing goal subsequently fails. *)
Definition execute f d s :=
  match lookup (modes d) s with
  | None => error MissingMode
  | Some _ => bind (run f (body d) s) finish
  end.
Fixpoint monitored (ds:list definition) : implementation :=
  match ds with
  | [] => fun _ _ => error MissingMode
  | d::rest => fun i => match i with
    | 0 => execute (monitored rest) d
    | S j => monitored rest j end
  end.

Theorem branch_isolation f a b s :
  run f (Or a b) s = run f a s ++ run f b s.
Proof. reflexivity. Qed.
Theorem resume_each f a b s :
  run f (Then a b) s =
  flat_map (fun v => match v with Give r => run f b r | Fault e => error e end)
    (run f a s).
Proof. reflexivity. Qed.
Theorem fail_first f a s : run f (Then Fail a) s = [].
Proof. reflexivity. Qed.
Example fail_last : run (program []) (Then (Read (Slot 0)) Fail) [None] = error BadRead.
Proof. reflexivity. Qed.
