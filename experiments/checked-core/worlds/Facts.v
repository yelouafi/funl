(* What a symbolic value means, and what a list of facts implies.

   Every procedure here is allowed to say "I don't know". A wrong "yes" or
   "no" is ruled out by the proofs in FactsSound.v. *)
Require Export Run.

Fixpoint weight (v:val) : Z :=
  match v with
  | Int _ | Char _ => 1
  | Tup vs => 1 + (fix go vs := match vs with [] => 0 | v::rest => weight v + go rest end) vs
  end%Z.
Definition num v := match v with Int z => z | _ => 0%Z end.
Definition items v := match v with Tup vs => vs | _ => [] end.
Definition nowhere := Int 0.
Definition at_index vs z := if (0 <=? z)%Z then nth (Z.to_nat z) vs nowhere else nowhere.

(* The unknowns of a run: the inputs, the answers of every call, and which
   answer is followed at each call whose answers are not counted. [kinds] is
   what the program's own types accept. *)
Definition acceptance := nat -> list val -> bool.
Record env := Env { inputs_of:list val; answers:target -> row val -> list (row val); followed:nat -> nat; kinds:acceptance }.
Definition position en j := match j with First => 0 | Any d => followed en d end.
Definition place (r:option (row val)) k :=
  match r with Some r => match nth k r None with Some v => v | None => nowhere end | None => nowhere end.
Fixpoint eval en (e:exp) : val :=
  match e with
  | Arg k => nth k (inputs_of en) nowhere
  | Const z => Int z
  | Letter c => Char c
  | Tuple es => Tup (map (eval en) es)
  | Part e i => at_index (items (eval en e)) (num (eval en i))
  | Len e => Int (Z.of_nat (length (items (eval en e))))
  | Size e => Int (weight (eval en e))
  | Join a b => Tup (items (eval en a) ++ items (eval en b))
  | Rest e => Tup (tl (items (eval en e)))
  | Op o a b => Int (compute o (num (eval en a)) (num (eval en b)))
  | Res who args j k => place (nth_error (answers en who (map (option_map (eval en)) args)) (position en j)) k
  end.
Definition is_int v := match v with Int _ => true | _ => false end.
Definition is_char v := match v with Char _ => true | _ => false end.
Definition is_tuple v := match v with Tup _ => true | _ => false end.
Fixpoint holds en q : bool :=
  match q with
  | IsInt e => is_int (eval en e)
  | IsChar e => is_char (eval en e)
  | Le a b => (num (eval en a) <=? num (eval en b))%Z
  | Eq a b => val_eqb (eval en a) (eval en b)
  | Each e q t => forallb (fun v => Bool.eqb (holds (Env (v::inputs_of en) (answers en) (followed en) (kinds en)) q) t) (items (eval en e))
  | Has who args j => match nth_error (answers en who (map (option_map (eval en)) args)) (position en j) with
                      | Some _ => true | None => false end
  | Is t es => kinds en t (map (eval en) es)
  end.
Definition claim := (query * bool)%type.
Definition world := list claim.
Definition fact_holds en (f:claim) := Bool.eqb (holds en (fst f)) (snd f).
Definition sat en (w:world) := forallb (fact_holds en) w = true.

(* Item n. Of a tuple that is written out, or whose first items are, it is that item. *)
Fixpoint nth_item e n :=
  match e with
  | Tuple es => nth n es (Const 0)
  | Rest a => nth_item a (S n)
  | Join (Tuple es) b => if n <? length es then nth n es (Const 0) else nth_item b (n - length es)
  | _ => Part e (Const (Z.of_nat n))
  end.
Definition item_of e i :=
  match i with
  | Const z => if (0 <=? z)%Z then nth_item e (Z.to_nat z) else match e with Tuple _ => Const 0 | _ => Part e i end
  | _ => Part e i
  end.
Definition rest_of e :=
  match e with
  | Tuple es => Tuple (tl es)
  | Join (Tuple []) b => Rest b
  | Join (Tuple (_::es)) b => Join (Tuple es) b
  | _ => Rest e
  end.
Fixpoint subst (f:nat -> exp) e : exp :=
  match e with
  | Arg k => f k
  | Const z => Const z
  | Letter c => Letter c
  | Tuple es => Tuple (map (subst f) es)
  | Part e i => item_of (subst f e) (subst f i)
  | Len e => Len (subst f e) | Size e => Size (subst f e)
  | Join a b => Join (subst f a) (subst f b)
  | Rest e => rest_of (subst f e)
  | Op o a b => Op o (subst f a) (subst f b)
  | Res who args j k => Res who (map (option_map (subst f)) args) j k
  end.
(* The same substitution in the scope of an item. *)
Definition under (f:nat -> exp) k := match k with 0 => Arg 0 | S k => subst (fun i => Arg (S i)) (f k) end.
Fixpoint subst_query f q :=
  match q with
  | IsInt e => IsInt (subst f e)
  | IsChar e => IsChar (subst f e)
  | Le a b => Le (subst f a) (subst f b)
  | Eq a b => Eq (subst f a) (subst f b)
  | Each e q t => Each (subst f e) (subst_query (under f) q) t
  | Has who args j => Has who (map (option_map (subst f)) args) j
  | Is t es => Is t (map (subst f) es)
  end.
Definition at_places (row:list exp) k := nth k row (Const 0).
(* What q says of the item x. *)
Definition for_item x k := match k with 0 => x | S k => Arg k end.

Definition op_eqb a b := match a,b with Add,Add | Sub,Sub | Mul,Mul => true | _,_ => false end.
Fixpoint target_eqb a b :=
  match a,b with
  | Self,Self => true | Earlier i,Earlier j => i =? j
  | Listed f,Listed g | Headed f,Headed g => target_eqb f g
  | Everywhere n f,Everywhere m g => (n =? m) && target_eqb f g | _,_ => false
  end.
Definition index_eqb a b := match a,b with First,First => true | Any i,Any j => i =? j | _,_ => false end.
Fixpoint exp_eqb (a b:exp) : bool :=
  match a,b with
  | Arg i,Arg j => i =? j
  | Const x,Const y => (x =? y)%Z
  | Letter c,Letter d => letter_eqb c d
  | Tuple xs,Tuple ys => (fix go xs ys := match xs,ys with
      | [],[] => true | x::xs,y::ys => exp_eqb x y && go xs ys | _,_ => false end) xs ys
  | Part x i,Part y j => exp_eqb i j && exp_eqb x y
  | Join x i,Join y j => exp_eqb x y && exp_eqb i j
  | Len x,Len y | Size x,Size y | Rest x,Rest y => exp_eqb x y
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
  | IsInt a,IsInt b | IsChar a,IsChar b => exp_eqb a b
  | Le a b,Le c d | Eq a b,Eq c d => exp_eqb a c && exp_eqb b d
  | Each a c s,Each b d t => exp_eqb a b && query_eqb c d && Bool.eqb s t
  | Has f xs i,Has g ys j => target_eqb f g && args_eqb xs ys && index_eqb i j
  | Is t es,Is u fs => (t =? u) && exp_eqb (Tuple es) (Tuple fs)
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
  | Const _ | Letter _ | Op _ _ _ | Len _ | Size _ => constant 1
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
  | Letter _ | Tuple _ | Join _ _ | Rest _ => constant 0
  | Size e => weigh e
  | Len e => count_items e
  | _ => (0%Z,[(1%Z,[e])])
  end.
Definition at_most a b := combine (linear b) (-1) (linear a).            (* 0 <= b - a *)
Definition less a b := combine (at_most a b) 1 (constant (-1)).

Definition surely_int w e :=
  match e with
  | Const _ | Op _ _ _ | Len _ | Size _ => Some true
  | Letter _ | Tuple _ | Join _ _ | Rest _ => Some false
  | _ => match recall w (IsInt e) with
         | None => if letters then match recall w (IsChar e) with Some true => Some false | _ => None end else None
         | known => known end
  end.
Definition surely_char w e :=
  match e with
  | Letter _ => Some true
  | Const _ | Op _ _ _ | Len _ | Size _ | Tuple _ | Join _ _ | Rest _ => Some false
  | _ => match recall w (IsChar e) with
         | None => match recall w (IsInt e) with Some true => Some false | _ => None end
         | known => known end
  end.
(* What is no integer is a tuple, if there are no characters. *)
Definition surely_tuple w e :=
  match surely_int w e with
  | Some false => if letters then match surely_char w e with Some false => true | _ => false end else true
  | _ => false
  end.
Definition a_tuple e : world := (IsInt e,false)::if letters then [(IsChar e,false)] else [].
Definition both_int w a b :=
  match surely_int w a,surely_int w b with Some true,Some true => true | _,_ => false end.
Definition stated (f:claim) : list poly :=
  match f with
  | (Le a b,true) => [at_most a b]
  | (Le a b,false) => [less b a]
  | (Eq a b,true) => [at_most a b; at_most b a; at_most (Size a) (Size b); at_most (Size b) (Size a)]
  | _ => []
  end.
(* Whether a tuple is not empty, as when an index into it is known. *)
Definition not_negative (w:world) e :=
  match e with Const z => (0 <=? z)%Z | _ => match recall w (Le (Const 0) e) with Some t => t | None => false end end.
Definition says_at_least (w:world) e n :=
  existsb (fun f => match f with
    | (Le (Len a) (Const z),false) => exp_eqb e a && (n <=? z + 1)%Z
    | (Le (Len a) i,false) => exp_eqb e a && (n <=? 1)%Z && not_negative w i
    | (Eq (Len a) (Const 0),false) => exp_eqb e a && (n <=? 1)%Z
    | (Eq (Len a) (Const z),true) => exp_eqb e a && (n <=? z)%Z
    | _ => false end) w.
Fixpoint has_at_least w e n := says_at_least w e n || match e with Rest a => has_at_least w a (n + 1)%Z | _ => false end.
Definition has_item w e := has_at_least w e 1.
Definition equally a b := [at_most a b; at_most b a].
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
      | Rest t =>
          at_most e (Size t) ::
          (if has_item w t then equally e (Op Sub (Size t) (Size (item_of t (Const 0)))) else [])
      | _ => []
      end
  | Len x =>
      at_most (Const 0) e ::
      match x with
      | Rest t =>
          at_most e (Len t) :: at_most (Op Sub (Len t) (Const 1)) e ::
          (if has_item w t then [at_most e (Op Sub (Len t) (Const 1))] else [])
      | _ => []
      end
  | _ => []
  end.
Definition atoms (ps:list poly) := flat_map (fun p:poly => flat_map snd (snd p)) ps.
Fixpoint unique (es:list exp) :=
  match es with
  | [] => []
  | e::rest => if existsb (exp_eqb e) rest then unique rest else e::unique rest
  end.
Definition always w ps := flat_map (around w) (unique (atoms ps)).
(* A square is not negative. Where a*b occurs that is also said of a+b and a-b,
   as (a-b)*(a-b) is written out as a*a - 2*a*b + b*b, and where 4*a*a occurs with it, of 2*a+b.
   Where a*a occurs it is said of a+1 and a-1: so a <= a*a, between integers. *)
Definition root (c:Z) : Z := match find (fun r => (r * r =? Z.abs c)%Z) [2;3;4;5;6;7;8;9;10]%Z with Some r => r | None => 1%Z end.
Definition times_itself a (p:poly) : Z :=
  match find (fun t => mono_eqb (snd t) [a;a]) (snd p) with Some t => fst t | None => 1%Z end.
Definition squares (ps:list poly) : list poly :=
  flat_map (fun p:poly => flat_map (fun t => match snd t with
    | [a;b] => if exp_eqb a b then (0%Z,[(1%Z,[a;b])]) :: map (fun k => (1%Z,[(1%Z,[a;a]);(k,[a])])) [2%Z;(-2)%Z]
               else let r := root (times_itself a p) in let s := root (times_itself b p) in
                    map (fun k => (0%Z,[((r * r)%Z,[a;a]);((k * r * s)%Z,[a;b]);((s * s)%Z,[b;b])])) [2%Z;(-2)%Z]
    | _ => [] end) (snd p)) ps.

(* From 0 <= p and 0 <= q follows 0 <= p*q. This is tried for two products of
   two expressions that are mentioned, and for one of three. *)
Definition mentions a (p:poly) := existsb (fun t => match snd t with [b] => exp_eqb a b | _ => false end) (snd p).
Definition products (ps:list poly) : list poly :=
  let of_length n := filter (fun m => length m =? n) (flat_map (fun p:poly => map snd (snd p)) ps) in
  let with_factor a qs := firstn 40 (flat_map (fun p => map (times p) qs) (firstn 40 (filter (mentions a) ps))) in
  flat_map (fold_right with_factor [constant 1]) (firstn 2 (of_length 2) ++ firstn 1 (of_length 3)).

(* Every polynomial in the list is at least 0. Look for a contradiction by
   removing one monomial at a time. Expressions are slow to compare, so each
   monomial gets a number first. A row is a constant and the coefficients of
   the numbers in increasing order. *)
Definition row_of_numbers := (Z * list (positive * Z))%type.
Fixpoint number_from k m (ms:list (list exp)) : option nat :=
  match ms with
  | [] => None
  | n::rest => if mono_eqb m n then Some k else number_from (S k) m rest
  end.
Definition number := number_from 0.
Definition monomials (ps:list poly) : list (list exp) :=
  fold_left (fun ms t => match number (snd t) ms with Some _ => ms | None => ms ++ [snd t] end)
    (flat_map (fun p:poly => snd p) ps) [].
Fixpoint put i c (r:list (positive * Z)) :=
  match r with
  | [] => [(i,c)]
  | (j,d)::rest => match Pos.compare i j with
      | Lt => (i,c)::r
      | Datatypes.Eq => if (c+d =? 0)%Z then rest else (i,c+d)%Z::rest
      | Gt => (j,d)::put i c rest
      end
  end.
Fixpoint numbered ms (ts:list (Z * list exp)) : option (list (positive * Z)) :=
  match ts with
  | [] => Some []
  | (c,m)::rest => match number m ms,numbered ms rest with
                   | Some n,Some r => Some (put (Pos.of_succ_nat n) c r) | _,_ => None end
  end.
(* a*r + b*s *)
Fixpoint blend a (r:list (positive * Z)) b : list (positive * Z) -> list (positive * Z) :=
  fix go s :=
    match r,s with
    | [],_ => map (fun t => (fst t,b * snd t)%Z) s
    | _,[] => map (fun t => (fst t,a * snd t)%Z) r
    | (i,c)::r',(j,d)::s' => match Pos.compare i j with
        | Lt => (i,a * c)%Z::blend a r' b s
        | Gt => (j,b * d)%Z::go s'
        | Datatypes.Eq => let e := (a * c + b * d)%Z in if (e =? 0)%Z then blend a r' b s' else (i,e)::blend a r' b s'
        end
    end.
Fixpoint coefficient i (r:list (positive * Z)) : Z :=
  match r with
  | [] => 0%Z
  | (j,c)::rest => match Pos.compare i j with Datatypes.Eq => c | Lt => 0%Z | Gt => coefficient i rest end
  end.
Fixpoint sides i (rows:list row_of_numbers) :=
  match rows with
  | [] => ([],[],[])
  | r::rest => let '(up,down,without) := sides i rest in
      match coefficient i (snd r) with
      | Zpos c => ((Zpos c,r)::up,down,without) | Zneg c => (up,(Zpos c,r)::down,without)
      | Z0 => (up,down,r::without) end
  end.
(* 0 <= 5 + 2x + 4y says that 0 <= 2 + x + 2y, between integers. *)
Definition common_factor (r:list (positive * Z)) := fold_right (fun t g => Z.gcd (snd t) g) 0%Z r.
Definition tighten (r:row_of_numbers) : row_of_numbers :=
  let g := common_factor (snd r) in
  if (1 <? g)%Z then ((fst r / g)%Z,map (fun t => (fst t,snd t / g)%Z) (snd r)) else r.
Fixpoint same_entries (r s:list (positive * Z)) :=
  match r,s with
  | [],[] => true
  | (i,c)::r,(j,d)::s => Pos.eqb i j && Z.eqb c d && same_entries r s
  | _,_ => false
  end.
(* Of two rows that differ in the constant only, the smaller says more. *)
Fixpoint add_row (r:row_of_numbers) rows :=
  match rows with
  | [] => [r]
  | s::rest => if same_entries (snd r) (snd s) then (if (fst r <? fst s)%Z then r else s)::rest
               else s::add_row r rest
  end.
Definition tidy (more rows:list row_of_numbers) := fold_left (fun rows r => add_row (tighten r) rows) more rows.
Definition eliminate i rows : list row_of_numbers :=
  let '(up,down,without) := sides i rows in
  if 300 <? length up * length down then without else
  tidy (flat_map (fun p:Z * row_of_numbers => flat_map (fun q:Z * row_of_numbers =>
    let r := ((fst q * fst (snd p) + fst p * fst (snd q))%Z,blend (fst q) (snd (snd p)) (fst p) (snd (snd q))) in
    (* A constant that is not negative says nothing. *)
    match snd r with [] => if (fst r <? 0)%Z then [r] else [] | _ => [r] end) down) up) without.
(* How often each number occurs with either sign. The one whose removal
   leaves the fewest rows goes first. *)
Definition one_of (c:Z) := match c with Zpos _ => (1,0) | _ => (0,1) end.
Fixpoint tally (r:list (positive * Z)) : list (positive * (nat * nat)) -> list (positive * (nat * nat)) :=
  fix go ts :=
    match r,ts with
    | [],_ => ts
    | (i,c)::r',[] => (i,one_of c)::tally r' []
    | (i,c)::r',(j,n)::ts' => match Pos.compare i j with
        | Lt => (i,one_of c)::tally r' ts
        | Datatypes.Eq => (i,(fst (one_of c) + fst n,snd (one_of c) + snd n))::tally r' ts'
        | Gt => (j,n)::go ts'
        end
    end.
Definition easiest (rows:list row_of_numbers) : option positive :=
  let ts := fold_left (fun ts r => tally (snd r) ts) rows [] in
  let cost (n:nat * nat) := (Z.of_nat (fst n) * Z.of_nat (snd n) - Z.of_nat (fst n) - Z.of_nat (snd n))%Z in
  match ts with
  | [] => None
  | (i,n)::rest => Some (fst (fold_left (fun best t => let c := cost (snd t) in
                                 if (c <? snd best)%Z then (fst t,c) else best) rest (i,cost n)))
  end.
Fixpoint search fuel (rows:list row_of_numbers) : bool :=
  existsb (fun r => match snd r with [] => (fst r <? 0)%Z | _ => false end) rows ||
  match fuel with
  | 0 => false
  | S k => match easiest rows with None => false | Some i => search k (eliminate i rows) end
  end.
Definition effort := 60.
(* Only rows that share a number with what is asked, or with a row that does,
   can matter to it. *)
Definition touches (known:list positive) (r:row_of_numbers) :=
  match snd r with [] => true | ts => existsb (fun t => existsb (Pos.eqb (fst t)) known) ts end.
Definition numbers_of (known:list positive) (r:row_of_numbers) :=
  fold_left (fun known t => if existsb (Pos.eqb (fst t)) known then known else fst t::known) (snd r) known.
(* All numbers that a known one is connected with by rows. *)
Fixpoint connected fuel known (rows:list row_of_numbers) : list positive :=
  match fuel with
  | 0 => known
  | S k =>
      match partition (touches known) rows with
      | ([],_) => known
      | (found,rest) => connected k (fold_left numbers_of found known) rest
      end
  end.
Fixpoint near fuel known (rows:list row_of_numbers) :=
  match fuel with
  | 0 => rows
  | S k =>
      match partition (touches known) rows with
      | ([],_) => []
      | (found,rest) => found ++ near k (fold_left numbers_of found []) rest
      end
  end.
Definition refute (asked rows:list row_of_numbers) : bool :=
  match asked with
  | [] => search effort rows
  | _ => search effort (tidy asked (near effort (flat_map (fun r => map fst (snd r)) asked) rows))
  end.
(* With many facts [eliminate] has to leave some out. What follows from the facts that
   are only about the numbers in what is asked must not be lost to that, so these go first. *)
Definition only_about (asked:list row_of_numbers) (rows:list row_of_numbers) :=
  let known := fold_left numbers_of asked [] in
  filter (fun r => forallb (fun t => existsb (Pos.eqb (fst t)) known) (snd r)) rows.
Definition row_of ms (p:poly) : list row_of_numbers :=
  match numbered ms (snd p) with Some r => [tighten (fst p,r)] | None => [] end.
(* x <> y between integers: once one side is impossible, use the other. *)
Definition sides_apart w (f:claim) : list (poly * poly) :=
  match f with
  | (Eq a b,false) => if both_int w a b then [(less a b,less b a)] else []
  | _ => []
  end.
Definition apart (rows:list row_of_numbers) (sides:list row_of_numbers * list row_of_numbers) :=
  if refute (fst sides) rows then tidy (snd sides) rows
  else if refute (snd sides) rows then tidy (fst sides) rows else rows.
Definition equations (w:world) : list poly :=
  flat_map (fun f => match f with (Eq a b,true) => [combine (linear a) (-1) (linear b)] | _ => [] end) w.
(* From p = 0 follows r*p = 0. If r*n is mentioned, and n is a part of p, then that
   says something of r*n: with [x = a*b] also [k*x] is [k*a*b]. *)
Fixpoint leave_out (n m:list exp) : option (list exp) :=
  match n with
  | [] => Some m
  | a::rest => match drop_one a m with Some m => leave_out rest m | None => None end
  end.
Definition scaled (eqs ps:list poly) : list poly :=
  firstn 60 (flat_map (fun m => match m with
    | _::_::_ => flat_map (fun p:poly => flat_map (fun t => match snd t with
        | [] => []
        | n => match leave_out n m with
               | Some (a::r) => [times_term 1 (a::r) p; times_term (-1) (a::r) p]
               | _ => [] end
        end) (snd p)) eqs
    | _ => [] end) (monomials ps)).
(* Whether two expressions are equal by their form: [n + 2 - 2] is [n]. *)
Definition same_form w a b :=
  exp_eqb a b || both_int w a b && match combine (linear a) (-1) (linear b) with (0%Z,[]) => true | _ => false end.
(* The same with what is known: if m is 0 then [m + n] is [n]. This is asked
   very often, so there is no search for a contradiction: at most two known
   equations are used, or two known bounds such as [m <= n] and [n <= m]. *)
Definition is_zero (p:poly) := match p with (0%Z,[]) => true | _ => false end.
Definition touch (p q:poly) :=
  existsb (fun s => existsb (fun t => mono_eqb (snd s) (snd t)) (snd q)) (snd p).
Fixpoint vanishes n (eqs:list poly) (d:poly) : bool :=
  is_zero d ||
  match n with
  | O => false
  | S n => existsb (fun e => touch d e && (vanishes n eqs (combine d (-1) e) || vanishes n eqs (combine d 1 e))) eqs
  end.
(* Whether a known bound says at once that [0 <= d]. *)
Definition bounded (bounds:list poly) (d:poly) :=
  existsb (fun p => touch d p && match combine d (-1) p with (c,[]) => (0 <=? c)%Z | _ => false end) bounds.
(* What is needed of a world for this, as it is asked of many pairs. *)
Record numbers := { zeros : list poly; bounds : list poly }.
Definition numbers_in w := {| zeros := equations w; bounds := flat_map stated w |}.
Definition same_number w known a b :=
  exp_eqb a b ||
  let d := combine (linear a) (-1) (linear b) in
  match snd d with
  | [] => (fst d =? 0)%Z && both_int w a b
  | _ => both_int w a b &&
      (vanishes 2 (zeros known) d || bounded (bounds known) d && bounded (bounds known) (combine (linear b) (-1) (linear a)))
  end.
(* Two calls of a function with the same arguments give the same, also where these are only known to be
   the same: from n = h + m and h = 0 follows that f(n) is f(m). *)
Definition twins (same:exp -> exp -> bool) a b : bool :=
  match a,b with
  | Res f xs i k,Res g ys j l => target_eqb f g && index_eqb i j && (k =? l) &&
      (fix go xs ys := match xs,ys with
       | [],[] => true | Some x::xs,Some y::ys => same x y && go xs ys
       | None::xs,None::ys => go xs ys | _,_ => false end) xs ys
  | _,_ => false
  end.
Definition twin w known := twins (fun a b => same_number w known a b || twins (same_number w known) a b).
(* What is 0 as two of these calls are the same. *)
Fixpoint alike w known (es:list exp) : list poly :=
  match es with
  | [] => []
  | a::rest => flat_map (fun b => if twin w known a b then [combine (linear a) (-1) (linear b)] else []) rest ++ alike w known rest
  end.
Definition no_less_either (p:poly) := [p; combine (constant 0) (-1) p].
Definition known_facts w (extra:list poly) :=
  let ps := extra ++ flat_map stated w in
  let more := always w ps in
  let calls := alike w (numbers_in w) (unique (atoms ps)) in
  let eqs := equations w ++ calls in
  let once := scaled eqs ps in
  ps ++ more ++ always w more ++ squares ps ++ products ps ++ flat_map no_less_either calls ++ once ++ scaled eqs once.
(* Nearly all that is known has nothing to do with what is asked, so that is
   left out before anything slow is done. *)
Definition contradicts w extra :=
  let ps := known_facts w extra in
  let pairs := flat_map (sides_apart w) w in
  let ms := monomials (ps ++ map fst pairs) in
  let asked := flat_map (row_of ms) extra in
  let all := flat_map (row_of ms) ps in
  let numbered := map (fun p => (row_of ms (fst p),row_of ms (snd p))) pairs in
  let matters := match asked with
    | [] => fun _ => true
    | _ => touches (connected effort (fold_left numbers_of asked []) (all ++ flat_map fst numbered))
    end in
  let rows := tidy (filter matters all) [] in
  refute asked (only_about asked rows) || refute asked rows ||
  match filter (fun sides => existsb matters (fst sides)) numbered with
  | [] => false
  | numbered =>
      let once := fold_left apart numbered rows in
      refute asked (fold_left apart numbered once)
  end.
Section Same.
Variable same:exp -> exp -> bool.
Fixpoint all_same es fs :=
  match es,fs with
  | [],[] => true | e::es,f::fs => same e f && all_same es fs | _,_ => false
  end.
Fixpoint recall_type (w:world) t es : option bool :=
  match w with
  | [] => None
  | (Is u fs,b)::rest => if (t =? u) && all_same es fs then Some b else recall_type rest t es
  | _::rest => recall_type rest t es
  end.
End Same.
(* An expression that is said to be a number, such as a tag or a length, is
   that number. This answers most questions without arithmetic. *)
Fixpoint known_value (w:world) e :=
  match w with
  | [] => e
  | (Eq a (Const n),true)::rest => if exp_eqb a e then Const n else known_value rest e
  | _::rest => known_value rest e
  end.
Definition by_values w q : option bool :=
  match q with
  | Le a b => match known_value w a,known_value w b with Const x,Const y => Some (x <=? y)%Z | _,_ => None end
  | Eq a b => match known_value w a,known_value w b with Const x,Const y => Some (x =? y)%Z | _,_ => None end
  | _ => None
  end.
(* The same for characters. One is no number and no tuple, and they are not ordered. *)
Fixpoint said_letter (w:world) e : option letter :=
  match w with
  | [] => None
  | (Eq a (Letter c),true)::rest | (Eq (Letter c) a,true)::rest => if exp_eqb a e then Some c else said_letter rest e
  | _::rest => said_letter rest e
  end.
Definition known_letter w e := match e with Letter c => Some c | _ => said_letter w e end.
Definition letters_say w a b : option bool :=
  if letters then
    match known_letter w a,known_letter w b with
    | Some c,Some d => Some (letter_eqb c d)
    | _,_ => match surely_char w a,surely_char w b with
             | Some true,Some false | Some false,Some true => Some false | _,_ => None end
    end
  else None.
Definition decide_plain w q : option bool :=
  match match recall w q with Some b => Some b | None => by_values w q end with
  | Some b => Some b
  | None =>
      match q with
      | IsInt e => surely_int w e
      | IsChar e => surely_char w e
      | Le a b => if contradicts w [less b a] then Some true
                  else if contradicts w [at_most a b] then Some false else None
      | Eq a b =>
          if exp_eqb a b then Some true else
          match surely_int w a,surely_int w b with
          | Some true,Some false | Some false,Some true => Some false
          | Some true,Some true =>
              if contradicts w [at_most a b;at_most b a] then Some false
              else if contradicts w [less a b] && contradicts w [less b a] then Some true else None
          | _,_ =>
              match letters_say w a b with Some b => Some b | None =>
                if twin w (numbers_in w) a b then Some true else recall w (Eq b a) end
          end
      | Is t es =>
          match recall_type (same_form w) w t es with
          | Some b => Some b | None => recall_type (same_number w (numbers_in w)) w t es
          end
      | Has _ _ _ | Each _ _ _ => None
      end
  end.

(* Whether arithmetic says that q is b. This looks at one side only, where [decide_plain]
   has to find out which it is. *)
Definition confirms w (q:query) (b:bool) : bool :=
  match q,b with
  | Le a b,true => contradicts w [less b a]
  | Le a b,false => contradicts w [at_most a b]
  | Eq a b,true => both_int w a b && contradicts w [less a b] && contradicts w [less b a]
  | Eq a b,false => both_int w a b && contradicts w [at_most a b;at_most b a]
  | _,_ => false
  end.

(* What is known of the items t[j] that are mentioned: an item inside its
   tuple is smaller than it, and is what every item is said to be. If j is
   known, it is what that item is known to be. *)
Fixpoint parts e : list (exp * exp) :=
  match e with
  | Part t j => parts t ++ parts j ++ [(t,j)]
  | Join a b | Op _ a b => parts a ++ parts b
  | Len a | Size a | Rest a => parts a
  | Tuple es => flat_map parts es
  | Arg _ | Const _ | Letter _ | Res _ _ _ _ => []
  end.
Definition query_parts q :=
  match q with
  | IsInt a | IsChar a | Each a _ _ => parts a
  | Le a b | Eq a b => parts a ++ parts b
  | Has _ args _ => flat_map (fun a => match a with Some e => parts e | None => [] end) args
  | Is _ es => flat_map parts es
  end.
Fixpoint unique_parts (ps:list (exp * exp)) :=
  match ps with
  | [] => []
  | (t,j)::rest => (t,j)::filter (fun p => negb (exp_eqb t (fst p) && exp_eqb j (snd p))) (unique_parts rest)
  end.
(* What is known of one side of an equation holds for the other. *)
Definition swap a b e := if exp_eqb a e then b else e.
Definition copies w a b : world :=
  match surely_int w a with Some t => [(IsInt b,t)] | None => [] end ++
  (if letters then match surely_char w a with Some t => [(IsChar b,t)] | None => [] end else []) ++
  (Le (Len a) (Len b),true) :: (Le (Len b) (Len a),true) ::
  flat_map (fun f => match f with
    | (Each u q t,true) => if exp_eqb a u then [(Each b q t,true)] else []
    | (Is k es,t) => if existsb (exp_eqb a) es then [(Is k (map (swap a b) es),t)] else []
    | _ => [] end) w.
(* `known` and `other` are the same, and so is what is known of them. *)
Definition same_as w known other : world := (Eq other known,true)::copies w known other.
Definition about_item w (p:exp * exp) : world :=
  let (t,j) := p in
  match decide_plain w (Le (Const 0) j),decide_plain w (Le (Len t) j) with
  | Some true,Some false =>
      (Le (Size (Part t j)) (Op Sub (Size t) (Const 1)),true) ::
      flat_map (fun f => match f with
        | (Each u q b,true) => if exp_eqb t u then [(subst_query (for_item (Part t j)) q,b)] else []
        | (Eq a (Const k),true) =>
            if exp_eqb j a then same_as w (item_of t (Const k)) (Part t j) else []
        (* If t is a tuple (a, b), t[1] is b, and so is t[i] where i is known to be 1. *)
        | (Eq a (Tuple es),true) =>
            if exp_eqb t a then same_as w (item_of (Tuple es) (known_value w j)) (Part t j) else []
        (* Tuples that are the same have the same items. *)
        | (Eq a b,true) =>
            if exp_eqb t a then same_as w (Part b j) (Part t j)
            else if exp_eqb t b then same_as w (Part a j) (Part t j) else []
        | _ => [] end) w
  | _,_ => []
  end.
(* With i = 0, an equation with ((1, 2), (3, 4))[i] is one with (1, 2). *)
Definition at_known_place w a b : world :=
  match b with Part (Tuple es) i => [(Eq a (item_of (Tuple es) (known_value w i)),true)] | _ => [] end.
(* Add what is new. Equations copy facts back and forth, and these would add up. *)
Definition learn (news w:world) : world :=
  fold_right (fun f known => match recall known (fst f) with
    | Some b => if Bool.eqb b (snd f) then known else f::known | None => f::known end) w news.
(* The items that are written out in a value, such as x in [(x,) + ys]. *)
Fixpoint written_items e : list exp :=
  match e with Tuple es => es | Join a b => written_items a ++ written_items b | _ => [] end.
Definition across w : world :=
  learn (flat_map (fun f => match f with
    | (Eq a b,true) => at_known_place w a b ++ copies w a b ++ copies w b a
    (* What is so of every item of (a, b) is so of a and of b. *)
    | (Each a q t,true) => map (fun e => (subst_query (for_item e) q,t)) (written_items a)
    | _ => [] end) w) w.
(* A search gives an index i and x, with x = t[i]: what is known of t[i] is so of x. *)
Definition named_item w news (p:exp * exp) : world :=
  let item := Part (fst p) (snd p) in
  flat_map (fun f => match f with
    | (Eq a b,true) => if exp_eqb item b then copies news item a else if exp_eqb item a then copies news item b else []
    | _ => [] end) w.
Definition with_items ps w : world :=
  fold_left (fun known p => let news := about_item known p in
    match news with [] => known | _ => learn (named_item known news p ++ news) known end) ps w.
(* The items that facts speak of. With x = t[i], t[i] comes before the items of x. *)
Definition items_of (w:world) (more:list (exp * exp)) : list (exp * exp) :=
  let equal (f:claim) := match f with (Eq _ _,true) => true | _ => false end in
  let spoken := flat_map (fun f => query_parts (fst f)) in
  unique_parts (spoken (filter equal w) ++ spoken w ++ more).
Definition informed w q : world := with_items (items_of w (query_parts q)) (across (across w)).
Definition decide_here w q : option bool :=
  match decide_plain w q with Some b => Some b | None => decide_plain (informed w q) q end.
(* Whether each item of e is one of u. *)
Fixpoint has_part u e := exp_eqb e u || match u with Join a b => has_part a e || has_part b e | _ => false end.
Fixpoint within e u := has_part u e || match e with Rest a => within a u | _ => false end.
(* To show something of every item of e, show it of one of which nothing is
   known but what is said of all. It is Arg 0, so the others move up. *)
Definition any_item w e : world :=
  flat_map (fun f => match f with
    | (Each u q t,true) => if within e u then [(q,t)] else []
    | _ => [] end) (across w)
  ++ map (fun f => (subst_query (fun k => Arg (S k)) (fst f),snd f)) w.
(* While guesses are tried, every item may be said to be an integer and to be none. Each of the two
   is then taken as it is said, and not only the first. *)
Definition of_any w e c t :=
  let facts := any_item w e in
  existsb (fun f => query_eqb c (fst f) && Bool.eqb t (snd f)) facts ||
  match decide_here facts c with Some b => Bool.eqb b t | None => false end.
(* What is so of the first item and of every item of the rest is so of all. *)
Definition of_every w e c t :=
  of_any w e c t ||
  match decide_here w (subst_query (for_item (item_of e (Const 0))) c) with
  | Some b => Bool.eqb b t && of_any w (rest_of e) c t
  | None => false
  end.
(* A tuple of known length that is at most this is looked at item by item. *)
Definition short := 10.
Fixpoint said_length (w:world) e : option Z :=
  match w with
  | [] => None
  | (Eq a b,true)::rest =>
      match b with
      | Const n => if exp_eqb a (Len e) then Some n else said_length rest e
      | Tuple es => if exp_eqb a e then Some (Z.of_nat (length es)) else said_length rest e
      | _ => said_length rest e
      end
  | _::rest => said_length rest e
  end.
Definition known_length (w:world) e : option Z :=
  match e with Tuple es => Some (Z.of_nat (length es)) | _ => said_length w e end.
(* Where the length is known, something is so of every item if it is so of each. *)
Definition each_item w e c t : option bool :=
  match known_length w e with
  | Some n =>
      if (n <=? Z.of_nat short)%Z then
        let of_item k := decide_here w (subst_query (for_item (item_of e (Const (Z.of_nat k)))) c) in
        let says b k := match of_item k with Some a => Bool.eqb a b | None => false end in
        let places := seq 0 (Z.to_nat n) in
        if forallb (says t) places then Some true
        else if existsb (says (negb t)) places then Some false else None
      else None
  | None => None
  end.
Definition decide_as_written w q : option bool :=
  match decide_here w q,q with
  | Some b,_ => Some b
  | None,Each e c t =>
      if of_every w e c t then Some true else each_item w e c t
  | None,_ => None
  end.
(* The tuple that e is said to be, if that is written out. *)
Fixpoint written_out (w:world) e : exp :=
  match w with
  | [] => e
  | (Eq a (Tuple es),true)::rest => if exp_eqb a e then Tuple es else written_out rest e
  | _::rest => written_out rest e
  end.
(* With i = 0, [((1, (2, 3)), (4, ()))[i][1]] is [(2, 3)]. *)
Fixpoint filled_in w e : exp :=
  match e with
  | Part t j => item_of (written_out w (filled_in w t)) (known_value w j)
  | Len a => Len (filled_in w a) | Size a => Size (filled_in w a)
  | Rest a => rest_of (filled_in w a)
  | _ => e
  end.
Definition filled_query w q : query :=
  match q with
  | IsInt a => IsInt (filled_in w a)
  | IsChar a => IsChar (filled_in w a)
  | Le a b => Le (filled_in w a) (filled_in w b) | Eq a b => Eq (filled_in w a) (filled_in w b)
  | Each e c t => Each (filled_in w e) c t
  | Is t es => Is t (map (filled_in w) es)
  | Has _ _ _ => q
  end.
Definition decide w q : option bool :=
  match decide_as_written w q with
  | Some b => Some b
  | None => let filled := filled_query w q in if query_eqb q filled then None else decide_as_written w filled
  end.
