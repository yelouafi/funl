(* First-order, flat tuples and naturals. The evaluator receives code
   alone. Each invocation allocates a new frame. Keys past the argument
   vector are fresh local variables. *)
From Coq Require Export List Arith Lia Bool.
Import ListNotations.

Inductive value := Num (n:nat) | Tup (xs:list nat).
Definition valueEq : forall v w:value, {v=w}+{v<>w}.
Proof. decide equality; [apply Nat.eq_dec|apply list_eq_dec, Nat.eq_dec]. Defined.
Definition frame X := nat -> option X.
Definition enter {X} (xs:list (option X)) : frame X := fun i => nth i xs None.
Definition write {X} (s:frame X) i x : frame X :=
  fun j => if Nat.eqb i j then Some x else s j.
Definition load {X} (s:frame X) ids := map s ids.
Definition params n := seq 0 n.
Definition fresh {X} (s:frame X) i := match s i with None => true | _ => false end.
Fixpoint distinct (ids:list nat) :=
  match ids with
  | [] => true
  | i::rest => negb (existsb (Nat.eqb i) rest) && distinct rest
  end.
Definition separated {X} (s:frame X) ids := distinct (filter (fresh s) ids).

(* A failed match produces no answers. A fault and an exhausted
   unfolding budget both persist even across a failing continuation. *)
Inductive event X := Answer (x:X) | Fault | Limit.
Arguments Answer {X}. Arguments Fault {X}. Arguments Limit {X}.
Definition trace X := list (event X).
Definition ret {X} (x:X) : trace X := [Answer x].
Definition bind {X Y} (t:trace X) (f:X -> trace Y) : trace Y :=
  flat_map (fun e => match e with Answer x => f x | Fault => [Fault] | Limit => [Limit] end) t.
Definition setVar (s:frame value) i v : trace (frame value) :=
  match s i with
  | None => ret (write s i v)
  | Some w => if valueEq w v then ret s else []
  end.
Definition equate (s:frame value) i j : trace (frame value) :=
  match s i, s j with
  | Some x,_ => setVar s j x
  | _,Some y => setVar s i y
  | _,_ => [Fault]
  end.

(* A scoped cons equation inspects a known tuple on entry. With a
   fresh whole, its two components must be available on exit. This
   single binder works in either direction. It never links open cells. *)
Definition expose (s:frame value) z h t : trace (frame value) :=
  match s z with
  | Some (Tup []) => []
  | Some (Tup (a::xs)) => bind (setVar s h (Num a)) (fun r => setVar r t (Tup xs))
  | Some (Num _) => [Fault]
  | None => ret s
  end.
Definition build (s:frame value) z h t : trace (frame value) :=
  match s h, s t with
  | Some (Num a), Some (Tup xs) => setVar s z (Tup (a::xs))
  | _,_ => [Fault]
  end.

Inductive atom :=
| Equal (x y:nat) | Literal (x:nat) (v:value)
| Plus (x y z:nat) | IsZero (x:nat) (yes:bool).
Definition perform a (s:frame value) : trace (frame value) :=
  match a with
  | Equal x y => equate s x y
  | Literal x v => setVar s x v
  | Plus x y z =>
      match s x, s y with
      | Some (Num m),Some (Num n) => setVar s z (Num (m+n))
      | _,_ => [Fault]
      end
  | IsZero x yes =>
      match s x with
      | Some (Num n) => if Bool.eqb (n =? 0) yes then ret s else []
      | _ => [Fault]
      end
  end.

Inductive target := Self | Earlier (index:nat).
Inductive goal :=
| Done | Fail | Do (a:atom)
| Either (left right:goal) | Then (first next:goal)
| Cons (whole head tail:nat) (body:goal)
| Call (who:target) (args:list nat).

Definition row := list (option value).
Definition proc := row -> trace row.
Definition missing : proc := fun _ => [Fault].
Definition select {X:Type} (self:X) (lib:list X) (ref:target) : option X :=
  match ref with Self => Some self | Earlier i => nth_error lib i end.
(* Preserve existing bindings. Only distinct fresh outputs are installed. *)
Fixpoint save {X} (s:frame X) ids (r:list (option X)) : frame X :=
  match ids,r with
  | i::is, Some v::vs => save (if fresh s i then write s i v else s) is vs
  | _::is, None::vs => save s is vs
  | _,_ => s
  end.
Definition invoke (self:proc) lib who args (s:frame value) : trace (frame value) :=
  match select self lib who with
  | None => [Fault]
  | Some f => if separated s args
              then bind (f (load s args)) (fun r => ret (save s args r))
              else [Fault]
  end.
Fixpoint run self lib g s : trace (frame value) :=
  match g with
  | Done => ret s | Fail => [] | Do a => perform a s
  | Either a b => run self lib a s ++ run self lib b s
  | Then a b => bind (run self lib a s) (run self lib b)
  | Cons z h t a => bind (expose s z h t)
      (fun r => bind (run self lib a r) (fun u => build u z h t))
  | Call who args => invoke self lib who args s
  end.
Definition complete (s:frame value) n : trace row :=
  if existsb (fresh s) (params n) then [Fault] else ret (load s (params n)).
Fixpoint unfoldAt lib g fuel : proc :=
  match fuel with
  | 0 => fun _ => [Limit]
  | S k => fun xs => bind (run (unfoldAt lib g k) lib g (enter xs))
                         (fun s => complete s (length xs))
  end.
Fixpoint largest (xs:row) : nat :=
  match xs with
  | [] => 0
  | Some (Tup ys)::rest => Nat.max (length ys) (largest rest)
  | _::rest => largest rest
  end.
Definition execute lib g : proc := fun xs => unfoldAt lib g (S (largest xs)) xs.
(* Newest first. Earlier 0 denotes the preceding definition. *)
Fixpoint link (bodies:list goal) : list proc :=
  match bodies with
  | [] => []
  | g::gs => let lib := link gs in execute lib g :: lib
  end.
Definition query bodies i := nth i (link bodies) missing.
Theorem branch_isolation f lib a b s :
  run f lib (Either a b) s = run f lib a s ++ run f lib b s.
Proof. reflexivity. Qed.
Theorem continuation_order f lib a b s :
  run f lib (Then a b) s = bind (run f lib a s) (run f lib b).
Proof. reflexivity. Qed.
