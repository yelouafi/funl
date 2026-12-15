(* REVIEW-18 search, adapted to compare the two ordered checkers.
   Fingerprints are tests on the listed runs and consumers only. *)
Require Import DisciplineChecks Review12Checks SetCore.
From Coq Require Import List Arith Bool.
Import ListNotations.

Fixpoint nats_beq (a b : list nat) :=
  match a,b with [],[] => true | x::r,y::t => (x =? y) && nats_beq r t | _,_ => false end.
Definition value_beq a b :=
  match a,b with Num x,Num y => x =? y | Tup x,Tup y => nats_beq x y | _,_ => false end.
Fixpoint trace_beq a b :=
  match a,b with
  | Done,Done | Cut,Cut | Wrong,Wrong => true
  | Give v r, Give w t => value_beq v w && trace_beq r t
  | _,_ => false
  end.
Definition bounds_beq a b :=
  (lo a =? lo b) && match hi a, hi b with Some x,Some y => x =? y | None,None => true | _,_ => false end.
Definition atom_beq (a b : atom) :=
  match a,b with Zero,Zero | Pos,Pos | Empty,Empty | Cons,Cons => true | _,_ => false end.
Definition shape_beq (a b : shape) :=
  match a,b with Number,Number | Tuple,Tuple | Any,Any => true | _,_ => false end.
Definition cat_beq c d :=
  match c,d with Exact a,Exact b => atom_beq a b | Group t,Group u => shape_beq t u | _,_ => false end.
Definition effect_beq p r :=
  match p,r with
  | Unproved,Unproved | Silent,Silent => true
  | Stream c a,Stream d b => cat_beq c d && bounds_beq a b
  | _,_ => false
  end.
Fixpoint list_beq {A} (f : A -> A -> bool) (a b : list A) :=
  match a,b with [],[] => true | x::r,y::t => f x y && list_beq f r t | _,_ => false end.

Definition leaves : list expr :=
  [Input; Lit (Num 0); Lit (Num 2); Lit (Tup []); Lit (Tup [1]); N; FilterNum; Inc; Each; Self;
   Var 0; AddVar 0; ConsVar 0].
Definition unary := [One; All; AssertOne].
Definition binary := [Or; Then; LetIn; Cases s; TupleCases s].
Definition level1 :=
  flat_map (fun u => map u leaves) unary ++
  flat_map (fun b => flat_map (fun x => map (b x) leaves) leaves) binary.
Definition family := leaves ++ level1.

Definition onNum (f : nat -> trace) : value -> trace :=
  fun v => match v with Num n => f n | Tup _ => Done end.
(* calls legal for (Any, many); the run fingerprint is contract-free *)
Definition calls : list (value -> trace) :=
  [ onNum (fun _ => Done); onNum (fun _ => Cut); onNum (fun n => ret (Num n));
    onNum (fun n => match n with 0 => ret (Tup [3]) | S m => Give (Num m) (Give (Num 0) Done) end);
    onNum (fun n => Give (Tup []) (Give (Num (S n)) Cut));
    (fun v => match v with Num n => ret (Num 1) | Tup _ => Wrong end) ].
Definition vals := [Num 0; Num 1; Num 2; Num 3; Tup []; Tup [0]; Tup [2;0]; Tup [1;2;3]].
Definition runsOf e : list trace :=
  flat_map (fun call => flat_map (fun l => map (fun x => evalIn call [l] e x) vals) vals) calls.
Definition atoms := [Zero;Pos;Empty;Cons].
Definition shapes := [Number;Tuple;Any].
Definition QQ : list spec := [(Any,optional);(Number,many);(Number,zero);(Number,single);(Tuple,single)].
Definition tabF : table := Table (Stream (Exact Zero) single) (Stream (Exact Pos) single) Silent Silent.
Definition tabC : table := Table Silent (Stream (Exact Pos) single) (Stream (Exact Empty) (B 2 (Some 2))) Unproved.
Fixpoint tails {A} (l : list A) : list (A * list A) :=
  match l with [] => [] | x :: r => (x,r) :: tails r end.
Definition kF : consumers := Four (tabF Zero, Hit (Exact Zero) true) (tabF Pos, Hit (Exact Pos) true) (Silent,Miss) (Silent,Miss).
Definition kC : consumers := Four (Silent,Miss) (Stream (Exact Pos) single, Hit (Exact Pos) false)
  (Stream (Exact Empty) (B 2 (Some 2)), Hit (Exact Empty) true) (Unproved,Unsafe).
Definition kons := [initial; kF; kC].
Definition ordOf e : list cell :=
  flat_map (fun q => flat_map (fun g => flat_map (fun k => map (atRow (analyze q e [g] k)) atoms) kons) atoms) QQ.
Definition opubOf e : list effect :=
  flat_map (fun q => flat_map (fun g => map (fun x => sharedSummary q [g] x e) shapes) shapes) QQ.
Definition level1b := flat_map (fun b => flat_map (fun x => map (b x) leaves) leaves) binary.
Definition family2 := family ++ map One level1b.
Definition intoViews (p : cell) := (SetAnswers.liftEffect (fst p),liftFront (snd p)).
Definition onRows k := pack (fun x => intoViews (atRow k x)).
Definition exactOf e : list views := flat_map (fun q => flat_map (fun g => flat_map
  (fun k => map (atRow (analyzeSets q e [g] (onRows k))) atoms) kons) atoms) QQ.
Definition cbeq s t := forallb (fun a => Bool.eqb (contains s a) (contains t a)) atoms.
Definition vbeq (p r : views) :=
  (match fst p,fst r with
   | SetObservations.Unknown,SetObservations.Unknown | SetObservations.Quiet,SetObservations.Quiet => true
   | Out s b, Out t c => cbeq s t && bounds_beq b c
   | _,_ => false end)
  && (match snd p,snd r with
      | Risk,Risk | Absent,Absent => true
      | Found s a, Found t b => cbeq s t && Bool.eqb a b
      | _,_ => false end).
Record comparison := Comp { ixC : nat; traces : list trace; before : list views; after : list views; changed : bool }.
Definition across := map (fun ie => let e := snd ie in
  let o := map intoViews (ordOf e) in let v := exactOf e in
  Comp (fst ie) (runsOf e) o v (negb (list_beq vbeq o v))) (List.combine (seq 0 (List.length family2)) family2).

(* A changed pair can only involve a changed member. *)
Definition flipped (a b : comparison) :=
  if (changed a || changed b) then
    if list_beq trace_beq (traces a) (traces b) then
      negb (Bool.eqb (list_beq vbeq (before a) (before b)) (list_beq vbeq (after a) (after b)))
    else false
  else false.
Definition flips := fold_left (fun acc xs => fold_left (fun acc y =>
  if flipped (fst xs) y then (ixC (fst xs),ixC y)::acc else acc) (snd xs) acc) (tails across) [].
Definition publicChanges e := negb (list_beq effect_beq (opubOf e)
  (flat_map (fun q => flat_map (fun g => map (fun x => setSummary q [g] x e) shapes) shapes) QQ)).

(* Skip pairs where neither side changed. Where one did, compare
   equality before and after on pairs with the same run fingerprint. *)
Example search_comparison :
  (List.length family2, List.length (filter changed across),
    List.length (filter publicChanges family2), flips) = (1742,79,0,[]).
Proof. vm_compute. reflexivity. Qed.
Print Assumptions search_comparison.
