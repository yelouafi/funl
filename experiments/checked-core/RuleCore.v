(* Rules whose equations wait. An equation that cannot run yet is parked
   and runs as soon as its values are known. Calls and choices keep the
   order in which they are written, so the order of answers does too.
   The evaluator receives code alone. Values, frames and traces are those
   of FirstOrderCore. *)
Require Export FirstOrderBindings.
Import ListNotations.

Inductive equation :=
| Same (x y:nat)                (* x = y *)
| Is (x:nat) (v:value)          (* x = v *)
| Cell (whole head tail:nat)    (* whole = head :: tail *)
| Sum (x y z:nat)               (* z = x + y *)
| Zero (x:nat) (yes:bool).      (* x = 0, or x > 0 *)
Inductive rule :=
| Yes | No | Tell (e:equation)
| Or (left right:rule) | And (first next:rule)
| Use (who:target) (args:list nat).

Definition known {X} (s:frame X) i := negb (fresh s i).
(* Whether an equation can run depends on which variables are known,
   never on their values. The checker therefore parks the same ones. *)
Definition ready {X} (s:frame X) e :=
  match e with
  | Same x y => known s x || known s y
  | Is _ _ => true
  | Cell z h t => known s z || (known s h && known s t)
  | Sum x y _ => known s x && known s y
  | Zero x _ => known s x
  end.
Definition enact e (s:frame value) : trace (frame value) :=
  match e with
  | Same x y => equate s x y
  | Is x v => setVar s x v
  | Cell z h t =>
      match s z with
      | Some (Tup []) => []
      | Some (Tup (a::xs)) => bind (setVar s h (Num a)) (fun r => setVar r t (Tup xs))
      | Some (Num _) => []
      | None => match s h,s t with
                | Some (Num a),Some (Tup xs) => setVar s z (Tup (a::xs))
                | _,_ => [Fault]
                end
      end
  | Sum x y z =>
      match s x,s y with
      | Some (Num m),Some (Num n) => setVar s z (Num (m+n))
      | _,_ => [Fault]
      end
  | Zero x yes =>
      match s x with
      | Some (Num n) => if Bool.eqb (n =? 0) yes then ret s else []
      | _ => [Fault]
      end
  end.

(* Bindings and the equations still waiting, oldest first. *)
Definition state X := (frame X * list equation)%type.
Fixpoint pick {X} (s:frame X) es : option (equation * list equation) :=
  match es with
  | [] => None
  | e::rest => if ready s e then Some (e,rest)
               else match pick s rest with
                    | Some (a,others) => Some (a,e::others)
                    | None => None
                    end
  end.
(* Each round removes one equation, so their number is enough fuel. *)
Fixpoint settle fuel (s:frame value) es : trace (state value) :=
  match fuel with
  | 0 => ret (s,es)
  | S k => match pick s es with
           | None => ret (s,es)
           | Some (e,rest) => bind (enact e s) (fun u => settle k u rest)
           end
  end.
Definition wake s es := settle (length es) s es.

Definition ask (self:proc) lib who args (st:state value) : trace (state value) :=
  let (s,es) := st in
  match select self lib who with
  | None => [Fault]
  | Some f => if separated s args
              then bind (f (load s args)) (fun r => wake (save s args r) es)
              else [Fault]
  end.
Fixpoint solve self lib g (st:state value) : trace (state value) :=
  match g with
  | Yes => ret st | No => []
  | Tell e => let (s,es) := st in wake s (es ++ [e])
  | Or a b => solve self lib a st ++ solve self lib b st
  | And a b => bind (solve self lib a st) (solve self lib b)
  | Use who args => ask self lib who args st
  end.
(* An equation still waiting at the end would be stuck. *)
Definition leave n (st:state value) : trace row :=
  match snd st with [] => complete (fst st) n | _ => [Fault] end.
Fixpoint attempt lib g fuel : proc :=
  match fuel with
  | 0 => fun _ => [Limit]
  | S k => fun xs => bind (solve (attempt lib g k) lib g (enter xs,[]))
                          (leave (length xs))
  end.
(* The size of a value: a number itself, or the length of a tuple. *)
Definition size v := match v with Num n => n | Tup xs => length xs end.
Fixpoint biggest (xs:row) : nat :=
  match xs with
  | [] => 0
  | Some v::rest => Nat.max (size v) (biggest rest)
  | None::rest => biggest rest
  end.
Definition answer lib g : proc := fun xs => attempt lib g (S (biggest xs)) xs.
Fixpoint connect (bodies:list rule) : list proc :=
  match bodies with
  | [] => []
  | g::gs => let lib := connect gs in answer lib g :: lib
  end.
Definition request bodies i := nth i (connect bodies) missing.
