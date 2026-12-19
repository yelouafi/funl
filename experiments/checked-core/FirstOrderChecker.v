Require Export FirstOrderCore.
Import ListNotations.

Inductive kind := Number | Tuple.
Definition typeOf v := match v with Num _ => Number | Tup _ => Tuple end.
Inductive rank := Unknown | Entry | Smaller.
Inductive tag := Numeric | Sequence (r:rank).
Definition forget v := match v with Numeric => Number | Sequence _ => Tuple end.
Definition plain k := match k with Number => Numeric | Tuple => Sequence Unknown end.
Definition kindEq : forall k l:kind, {k=l}+{k<>l}.
Proof. decide equality. Defined.
Definition kindsEq : forall a b:list (option kind), {a=b}+{a<>b}.
Proof. decide equality; decide equality; apply kindEq. Defined.
Definition view {X} (f:X -> kind) (r:list (option X)) := map (option_map f) r.
Definition context := frame tag.
Definition accept (s:context) i t : trace context :=
  match s i with
  | None => ret (write s i t)
  | Some u => if kindEq (forget u) (forget t) then ret s else [Fault]
  end.
Definition afterTail r := match r with Unknown => Unknown | _ => Smaller end.
Definition openCons (s:context) z h t : trace context :=
  match s z with
  | None => ret s
  | Some Numeric => [Fault]
  | Some (Sequence r) =>
      bind (accept s h Numeric) (fun a => accept a t (Sequence (afterTail r)))
  end.
Definition closeCons (s:context) z h t : trace context :=
  match s h,s t with
  | Some Numeric, Some (Sequence _) => accept s z (Sequence Unknown)
  | _,_ => [Fault]
  end.
Definition inspect a (s:context) : trace context :=
  match a with
  | Equal x y =>
      match s x, s y with
      | Some k,_ => accept s y k
      | _,Some k => accept s x k
      | _,_ => [Fault]
      end
  | Literal x v => accept s x (plain (typeOf v))
  | Plus x y z =>
      match s x,s y with
      | Some Numeric,Some Numeric => accept s z Numeric
      | _,_ => [Fault]
      end
  | IsZero x _ => match s x with Some Numeric => ret s | _ => [Fault] end
  end.

Inductive port := InArg (k:kind) | OutArg (k:kind).
Record mode := Mode { ports : list port; driver : option nat }.
Definition before p := match p with InArg k => Some k | _ => None end.
Definition after p := match p with InArg k | OutArg k => Some k end.
Definition inputs m := map before (ports m).
Definition outputs m := map after (ports m).
Definition declared m :=
  match driver m with
  | None => true
  | Some i => match nth_error (ports m) i with Some (InArg Tuple) => true | _ => false end
  end.
Definition initial m : context := fun i =>
  match enter (inputs m) i with
  | Some Tuple => Some (Sequence (match driver m with
          | Some j => if Nat.eqb i j then Entry else Unknown
          | None => Unknown end))
  | Some Number => Some Numeric
  | None => None
  end.
Definition signature := list mode.
Record definition := Def { modes:signature; code:goal }.
Definition recurs who := match who with Self => true | _ => false end.
Definition descent m (r:list (option tag)) :=
  match driver m with
  | None => false
  | Some i => match enter r i with Some (Sequence Smaller) => true | _ => false end
  end.
Definition matches who r m :=
  if kindsEq (view forget r) (inputs m)
  then if recurs who then descent m r else true
  else false.
Definition callCheck (self:signature) lib who args (s:context) : trace context :=
  match select self lib who with
  | None => [Fault]
  | Some ms =>
    if separated s args then
      match find (matches who (load s args)) ms with
      | Some m => ret (save s args (map (option_map plain) (outputs m)))
      | None => [Fault]
      end
    else [Fault]
  end.
(* Carry distinct postconditions into the continuation. An ordinary
   failure has no successor. Any ill-typed reachable alternative fails
   certification. Fault is internal here, not a counterexample report. *)
Fixpoint analyze self lib g s : trace context :=
  match g with
  | Done => ret s | Fail => [] | Do a => inspect a s
  | Either a b => analyze self lib a s ++ analyze self lib b s
  | Then a b => bind (analyze self lib a s) (analyze self lib b)
  | Cons z h t a => bind (openCons s z h t)
      (fun r => bind (analyze self lib a r) (fun u => closeCons u z h t))
  | Call who args => callCheck self lib who args s
  end.
Definition finished m (e:event context) :=
  match e with
  | Answer s => if kindsEq (view forget (load s (params (length (ports m)))))
                           (outputs m) then true else false
  | _ => false
  end.
(* Name and arity errors are structural, even after an empty branch.
   Direction and input facts are checked separately on reachable paths. *)
Definition arity (ms:signature) := match ms with [] => 0 | m::_ => length (ports m) end.
Fixpoint scoped (self:signature) lib g :=
  match g with
  | Then a b | Either a b => scoped self lib a && scoped self lib b
  | Cons _ _ _ a => scoped self lib a
  | Call who ids =>
      match select self lib who with
      | None => false | Some ms => Nat.eqb (length ids) (arity ms)
      end
  | _ => true
  end.
Definition checkMode self lib g m :=
  declared m && Nat.eqb (length (ports m)) (arity self) &&
  forallb (finished m) (analyze self lib g (initial m)).
Definition certify lib d :=
  match modes d with
  | [] => false
  | ms => scoped ms lib (code d) && forallb (checkMode ms lib (code d)) ms
  end.
Fixpoint check (ds:list definition) : bool :=
  match ds with
  | [] => true
  | d::rest => check rest && certify (map modes rest) d
  end.
Definition evaluate ds := query (map code ds).
Theorem erasure ds es : map code ds = map code es -> evaluate ds = evaluate es.
Proof. unfold evaluate. now intros ->. Qed.
