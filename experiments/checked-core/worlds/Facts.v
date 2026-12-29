(* What a symbolic value means, and what a list of facts implies.

   Every procedure here is allowed to say "I don't know". A wrong "yes" or
   "no" is ruled out by the proofs in FactsSound.v. *)
Require Export Run.

Fixpoint weight (v:val) : Z :=
  match v with
  | Int _ => 1
  | Tup vs => 1 + (fix go vs := match vs with [] => 0 | v::rest => weight v + go rest end) vs
  end%Z.
Definition num v := match v with Int z => z | Tup _ => 0%Z end.
Definition items v := match v with Int _ => [] | Tup vs => vs end.
Definition nowhere := Int 0.
Definition at_index vs z := if (0 <=? z)%Z then nth (Z.to_nat z) vs nowhere else nowhere.

(* The unknowns of a run: the inputs, the answers of every call, and which
   answer is followed at each call whose answers are not counted. *)
Record env := Env { inputs_of:list val; answers:target -> row val -> list (row val); followed:nat -> nat }.
Definition position en j := match j with First => 0 | Any d => followed en d end.
Definition place (r:option (row val)) k :=
  match r with Some r => match nth k r None with Some v => v | None => nowhere end | None => nowhere end.
Fixpoint eval en (e:exp) : val :=
  match e with
  | Arg k => nth k (inputs_of en) nowhere
  | Const z => Int z
  | Tuple es => Tup (map (eval en) es)
  | Part e i => at_index (items (eval en e)) (num (eval en i))
  | Len e => Int (Z.of_nat (length (items (eval en e))))
  | Size e => Int (weight (eval en e))
  | Join a b => Tup (items (eval en a) ++ items (eval en b))
  | Op o a b => Int (compute o (num (eval en a)) (num (eval en b)))
  | Res who args j k => place (nth_error (answers en who (map (option_map (eval en)) args)) (position en j)) k
  end.
Definition is_int v := match v with Int _ => true | Tup _ => false end.
Fixpoint holds en q : bool :=
  match q with
  | IsInt e => is_int (eval en e)
  | Le a b => (num (eval en a) <=? num (eval en b))%Z
  | Eq a b => val_eqb (eval en a) (eval en b)
  | Each e q t => forallb (fun v => Bool.eqb (holds (Env [v] (answers en) (followed en)) q) t) (items (eval en e))
  | Has who args j => match nth_error (answers en who (map (option_map (eval en)) args)) (position en j) with
                      | Some _ => true | None => false end
  end.
Definition claim := (query * bool)%type.
Definition world := list claim.
Definition fact_holds en (f:claim) := Bool.eqb (holds en (fst f)) (snd f).
Definition sat en (w:world) := forallb (fact_holds en) w = true.

Fixpoint subst (row:list exp) e : exp :=
  match e with
  | Arg k => nth k row (Const 0)
  | Const z => Const z
  | Tuple es => Tuple (map (subst row) es)
  | Part e i => Part (subst row e) (subst row i)
  | Len e => Len (subst row e) | Size e => Size (subst row e)
  | Join a b => Join (subst row a) (subst row b)
  | Op o a b => Op o (subst row a) (subst row b)
  | Res f args j k => Res f (map (option_map (subst row)) args) j k
  end.
Definition subst_query row q :=
  match q with
  | IsInt e => IsInt (subst row e)
  | Le a b => Le (subst row a) (subst row b)
  | Eq a b => Eq (subst row a) (subst row b)
  | Each e q t => Each (subst row e) q t
  | Has f args j => Has f (map (option_map (subst row)) args) j
  end.

Definition op_eqb a b := match a,b with Add,Add | Sub,Sub | Mul,Mul => true | _,_ => false end.
Definition target_eqb a b := match a,b with Self,Self => true | Earlier i,Earlier j => i =? j | _,_ => false end.
Definition index_eqb a b := match a,b with First,First => true | Any i,Any j => i =? j | _,_ => false end.
Fixpoint exp_eqb (a b:exp) : bool :=
  match a,b with
  | Arg i,Arg j => i =? j
  | Const x,Const y => (x =? y)%Z
  | Tuple xs,Tuple ys => (fix go xs ys := match xs,ys with
      | [],[] => true | x::xs,y::ys => exp_eqb x y && go xs ys | _,_ => false end) xs ys
  | Part x i,Part y j | Join x i,Join y j => exp_eqb x y && exp_eqb i j
  | Len x,Len y | Size x,Size y => exp_eqb x y
  | Op o x y,Op p u v => op_eqb o p && exp_eqb x u && exp_eqb y v
  | Res f xs i k,Res g ys j l => target_eqb f g && index_eqb i j && (k =? l) &&
      (fix go xs ys := match xs,ys with
       | [],[] => true | Some x::xs,Some y::ys => exp_eqb x y && go xs ys
       | None::xs,None::ys => go xs ys | _,_ => false end) xs ys
  | _,_ => false
  end.
Definition args_eqb xs ys := exp_eqb (Res Self xs First 0) (Res Self ys First 0).
Fixpoint query_eqb p q :=
  match p,q with
  | IsInt a,IsInt b => exp_eqb a b
  | Le a b,Le c d | Eq a b,Eq c d => exp_eqb a c && exp_eqb b d
  | Each a c s,Each b d t => exp_eqb a b && query_eqb c d && Bool.eqb s t
  | Has f xs i,Has g ys j => target_eqb f g && args_eqb xs ys && index_eqb i j
  | _,_ => false
  end.
Fixpoint recall (w:world) q : option bool :=
  match w with
  | [] => None
  | (p,b)::rest => if query_eqb p q then Some b else recall rest q
  end.

(* Linear arithmetic. A polynomial is a constant and a list of coefficient
   and monomial; a monomial is a product of expressions. *)
Definition poly := (Z * list (Z * list exp))%type.
Fixpoint drop_one a (m:list exp) : option (list exp) :=
  match m with
  | [] => None
  | b::rest => if exp_eqb a b then Some rest else option_map (cons b) (drop_one a rest)
  end.
Fixpoint mono_eqb (m n:list exp) : bool :=
  match m with
  | [] => match n with [] => true | _ => false end
  | a::rest => match drop_one a n with Some n' => mono_eqb rest n' | None => false end
  end.
Fixpoint add_term c m (ts:list (Z * list exp)) :=
  match ts with
  | [] => if (c =? 0)%Z then [] else [(c,m)]
  | (d,n)::rest => if mono_eqb m n
                   then if (c+d =? 0)%Z then rest else (c+d,n)%Z::rest
                   else (d,n)::add_term c m rest
  end.
(* p + k*q *)
Definition combine (p:poly) k (q:poly) : poly :=
  ((fst p + k * fst q)%Z, fold_right (fun t ts => add_term (k * fst t)%Z (snd t) ts) (snd p) (snd q)).
Definition constant z : poly := (z,[]).
Definition times_term (c:Z) m (q:poly) : poly :=
  fold_right (fun t p => (fst p, add_term (c * fst t)%Z (m ++ snd t) (snd p)))
    (0%Z, add_term (c * fst q)%Z m []) (snd q).
Definition times (p q:poly) : poly :=
  fold_right (fun t r => combine r 1 (times_term (fst t) (snd t) q)) (combine (constant 0) (fst p) q) (snd p).
Fixpoint weigh e : poly :=
  match e with
  | Tuple es => fold_right (fun e p => combine (weigh e) 1 p) (constant 1) es
  | Const _ | Op _ _ _ | Len _ | Size _ => constant 1
  | Join a b => combine (combine (weigh a) 1 (weigh b)) 1 (constant (-1))
  | _ => (0%Z,[(1%Z,[Size e])])
  end.
Fixpoint count_items e : poly :=
  match e with
  | Tuple es => constant (Z.of_nat (length es))
  | Join a b => combine (count_items a) 1 (count_items b)
  | _ => (0%Z,[(1%Z,[Len e])])
  end.
Fixpoint linear e : poly :=
  match e with
  | Const z => constant z
  | Op Add a b => combine (linear a) 1 (linear b)
  | Op Sub a b => combine (linear a) (-1) (linear b)
  | Op Mul a b => times (linear a) (linear b)
  | Tuple _ | Join _ _ => constant 0
  | Size e => weigh e
  | Len e => count_items e
  | _ => (0%Z,[(1%Z,[e])])
  end.
Definition at_most a b := combine (linear b) (-1) (linear a).            (* 0 <= b - a *)
Definition less a b := combine (at_most a b) 1 (constant (-1)).

Definition surely_int w e :=
  match e with
  | Const _ | Op _ _ _ | Len _ | Size _ => Some true
  | Tuple _ | Join _ _ => Some false
  | _ => recall w (IsInt e)
  end.
Definition both_int w a b :=
  match surely_int w a,surely_int w b with Some true,Some true => true | _,_ => false end.
Definition stated (f:claim) : list poly :=
  match f with
  | (Le a b,true) => [at_most a b]
  | (Le a b,false) => [less b a]
  | (Eq a b,true) => [at_most a b; at_most b a; at_most (Size a) (Size b); at_most (Size b) (Size a)]
  | _ => []
  end.
(* What is always true of the sizes and lengths that a query mentions. *)
Definition around w e : list poly :=
  match e with
  | Size x =>
      at_most (Const 1) e ::
      match surely_int w x with
      | Some true => [at_most e (Const 1)]
      | _ => []
      end ++
      match x with
      | Part t (Const i) =>
          (* A part is smaller than its tuple, if there is such a part. *)
          flat_map (fun f => match f with
            | (Eq (Len u) (Const n),true) =>
                if exp_eqb t u && (0 <=? i)%Z && (i <? n)%Z then
                  let whole := fold_right (fun k p => combine (weigh (Part t (Const (Z.of_nat k)))) 1 p)
                                 (constant 1) (seq 0 (Z.to_nat n)) in
                  [combine (weigh t) (-1) whole; combine whole (-1) (weigh t)]
                else []
            | _ => [] end) w
      | _ => []
      end
  | Len _ => [at_most (Const 0) e]
  | _ => []
  end.
Definition atoms (ps:list poly) := flat_map (fun p:poly => flat_map snd (snd p)) ps.
Fixpoint unique (es:list exp) :=
  match es with
  | [] => []
  | e::rest => if existsb (exp_eqb e) rest then unique rest else e::unique rest
  end.
Definition always w ps := flat_map (around w) (unique (atoms ps)).
Definition squares (ps:list poly) : list poly :=
  flat_map (fun p:poly => flat_map (fun t => match snd t with
    | [a;b] => if exp_eqb a b then [(0%Z,[(1%Z,[a;b])])] else [] | _ => [] end) (snd p)) ps.

(* From 0 <= p and 0 <= q follows 0 <= p*q. This is tried for the products
   of two expressions that are mentioned. *)
Definition mentions a (p:poly) := existsb (fun t => match snd t with [b] => exp_eqb a b | _ => false end) (snd p).
Definition products (ps:list poly) : list poly :=
  let pairs := flat_map (fun p:poly => flat_map (fun t => match snd t with [a;b] => [(a,b)] | _ => [] end) (snd p)) ps in
  firstn 40 (flat_map (fun ab => flat_map (fun p => map (times p) (filter (mentions (snd ab)) ps))
                                  (filter (mentions (fst ab)) ps)) (firstn 2 pairs)).

(* Every polynomial in the list is at least 0. Look for a contradiction by
   removing one monomial at a time. *)
Fixpoint coefficient m (ts:list (Z * list exp)) : Z :=
  match ts with
  | [] => 0%Z | (c,n)::rest => if mono_eqb m n then c else coefficient m rest
  end.
Definition eliminate m (ps:list poly) : list poly :=
  let sign f := filter (fun p:poly => f (coefficient m (snd p))) ps in
  let up := sign (fun c => 0 <? c)%Z in
  let down := sign (fun c => c <? 0)%Z in
  sign (fun c => c =? 0)%Z ++
  (if 300 <? length up * length down then [] else
  flat_map (fun p:poly => map (fun q:poly =>
    let a := coefficient m (snd p) in let b := (- coefficient m (snd q))%Z in
    combine (combine (constant 0) b p) a q) down) up).
Fixpoint refute fuel (ps:list poly) : bool :=
  existsb (fun p:poly => match snd p with [] => (fst p <? 0)%Z | _ => false end) ps ||
  match fuel with
  | 0 => false
  | S k => match flat_map (fun p:poly => map snd (snd p)) ps with
           | [] => false | m::_ => refute k (eliminate m ps) end
  end.
Definition effort := 12.
(* x <> y between integers: once one side is impossible, use the other. *)
Definition apart w (ps:list poly) (f:claim) : list poly :=
  match f with
  | (Eq a b,false) =>
      if both_int w a b then
        if refute effort (less a b::ps) then less b a::ps
        else if refute effort (less b a::ps) then less a b::ps else ps
      else ps
  | _ => ps
  end.
Definition known_facts w (extra:list poly) :=
  let ps := extra ++ flat_map stated w in
  let more := always w ps in
  ps ++ more ++ always w more ++ squares ps ++ products ps.
Definition contradicts w extra :=
  let ps := known_facts w extra in
  refute effort ps ||
  (existsb (fun f => match f with (Eq _ _,false) => true | _ => false end) w &&
   let once := fold_left (apart w) w ps in
   refute effort (fold_left (apart w) w once)).
Definition decide_plain w q : option bool :=
  match recall w q with
  | Some b => Some b
  | None =>
      match q with
      | IsInt e => surely_int w e
      | Le a b => if contradicts w [less b a] then Some true
                  else if contradicts w [at_most a b] then Some false else None
      | Eq a b =>
          if exp_eqb a b then Some true else
          match surely_int w a,surely_int w b with
          | Some true,Some false | Some false,Some true => Some false
          | Some true,Some true =>
              if contradicts w [at_most a b;at_most b a] then Some false
              else if contradicts w [less a b] && contradicts w [less b a] then Some true else None
          | _,_ => recall w (Eq b a)
          end
      | Has _ _ _ | Each _ _ _ => None
      end
  end.

(* What is known of the items t[j] that are mentioned: an item inside its
   tuple is smaller than it, and is what every item is said to be. *)
Fixpoint parts e : list (exp * exp) :=
  match e with
  | Part t j => parts t ++ parts j ++ [(t,j)]
  | Join a b | Op _ a b => parts a ++ parts b
  | Len a | Size a => parts a
  | Tuple es => flat_map parts es
  | Arg _ | Const _ | Res _ _ _ _ => []
  end.
Definition query_parts q :=
  match q with
  | IsInt a | Each a _ _ => parts a
  | Le a b | Eq a b => parts a ++ parts b
  | Has _ args _ => flat_map (fun a => match a with Some e => parts e | None => [] end) args
  end.
Fixpoint unique_parts (ps:list (exp * exp)) :=
  match ps with
  | [] => []
  | (t,j)::rest => (t,j)::filter (fun p => negb (exp_eqb t (fst p) && exp_eqb j (snd p))) (unique_parts rest)
  end.
Definition about_item w (p:exp * exp) : world :=
  let (t,j) := p in
  match decide_plain w (Le (Const 0) j),decide_plain w (Le (Len t) j) with
  | Some true,Some false =>
      (Le (Size (Part t j)) (Op Sub (Size t) (Const 1)),true) ::
      flat_map (fun f => match f with
        | (Each u q b,true) => if exp_eqb t u then [(subst_query [Part t j] q,b)] else []
        | _ => [] end) w
  | _,_ => []
  end.
(* What is known of one side of an equation holds for the other. *)
Definition copies w a b : world :=
  match surely_int w a with Some t => [(IsInt b,t)] | None => [] end ++
  (Le (Len a) (Len b),true) ::
  flat_map (fun f => match f with
    | (Each u q t,true) => if exp_eqb a u then [(Each b q t,true)] else []
    | _ => [] end) w.
Definition across w : world :=
  flat_map (fun f => match f with
    | (Eq a b,true) => copies w a b ++ copies w b a
    | _ => [] end) w ++ w.
Definition informed w q : world :=
  fold_left (fun known p => about_item known p ++ known)
    (unique_parts (flat_map (fun f => query_parts (fst f)) w ++ query_parts q)) (across (across w)).
Definition decide w q : option bool :=
  match decide_plain w q with Some b => Some b | None => decide_plain (informed w q) q end.
