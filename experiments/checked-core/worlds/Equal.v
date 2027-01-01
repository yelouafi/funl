(* What follows from equations alone: what is equal to the same is equal, calls with
   equal arguments have equal answers, and tuples with equal items are equal.
   Every value that is known to be equal to others is written as the simplest of them. *)
Require Export Facts.

(* How complicated a value is. The simplest is a number or the empty tuple. *)
Definition sum (hs:list Z) : Z := fold_right Z.add 0%Z hs.
Fixpoint heft e : Z :=
  match e with
  | Const _ => 0
  | Arg _ => 1
  | Tuple es => sum (map heft es)
  | Len a | Size a | Rest a => 1 + heft a
  | Part a b | Join a b | Op _ a b => 1 + heft a + heft b
  | Res _ args _ _ => 2 + sum (map (fun x => match x with Some a => heft a | None => 0 end) args)
  end%Z.
(* The items that are written out come first: [((a,) + xs) + ys] is [(a,) + (xs + ys)]. *)
Fixpoint join a b :=
  match a,b with
  | Tuple [],_ => b
  | Tuple xs,Tuple ys => Tuple (xs ++ ys)
  | Tuple xs,Join (Tuple ys) c => Join (Tuple (xs ++ ys)) c
  | Join (Tuple xs) c,_ => Join (Tuple xs) (join c b)
  | _,_ => Join a b
  end.
(* A tuple with nothing before it is that tuple. *)
Definition neat w e :=
  match e with
  | Join (Tuple []) b => match surely_int w b with Some false => b | _ => e end
  | _ => e
  end.
(* [join] is for tuples, and leaves out what is before it if that is nothing. *)
Definition joined w a b := match surely_int w b with Some false => neat w (join a b) | _ => Join a b end.
(* Of two values that are as heavy, which is the simpler one has to be the same wherever they are:
   if a[1] were written as b[1], and b as a, then writing them so would never end. Any order does
   that goes by the first part that differs. *)
Definition kind_of e := match e with
  | Const _ => 0 | Arg _ => 1 | Len _ => 2 | Size _ => 3 | Rest _ => 4 | Part _ _ => 5 | Op _ _ _ => 6
  | Join _ _ => 7 | Tuple _ => 8 | Res _ _ _ _ => 9 end.
Definition then_by (c d:comparison) := match c with Datatypes.Eq => d | _ => c end.
Definition index_order i j := match i,j with
  | First,First => Datatypes.Eq | First,_ => Lt | _,First => Gt | Any m,Any n => Nat.compare m n end.
Definition operator_rank o := match o with Add => 0 | Sub => 1 | Mul => 2 end.
Definition target_rank who := match who with Self => 0 | Earlier _ => 1 | Listed _ => 2 | Headed _ => 3 | Everywhere _ _ => 4 end.
Fixpoint target_order f g := match f,g with
  | Earlier i,Earlier j => Nat.compare i j
  | Listed f,Listed g | Headed f,Headed g => target_order f g
  | Everywhere m f,Everywhere n g => then_by (Nat.compare m n) (target_order f g)
  | _,_ => Nat.compare (target_rank f) (target_rank g) end.
Fixpoint in_order (a b:exp) {struct a} : comparison :=
  let all := fix all xs ys := match xs,ys with
    | x::xs,y::ys => then_by (in_order x y) (all xs ys) | [],[] => Datatypes.Eq | [],_ => Lt | _,[] => Gt end in
  let some := fix some xs ys := match xs,ys with
    | Some x::xs,Some y::ys => then_by (in_order x y) (some xs ys)
    | None::xs,None::ys => some xs ys | [],[] => Datatypes.Eq | [],_ => Lt | _,[] => Gt | None::_,_ => Lt | _,_ => Gt end in
  match a,b with
  | Const m,Const n => Z.compare m n
  | Arg m,Arg n => Nat.compare m n
  | Len a,Len b | Size a,Size b | Rest a,Rest b => in_order a b
  | Part a i,Part b j | Join a i,Join b j => then_by (in_order a b) (in_order i j)
  | Op o a i,Op p b j => then_by (Nat.compare (operator_rank o) (operator_rank p)) (then_by (in_order a b) (in_order i j))
  | Tuple xs,Tuple ys => all xs ys
  | Res f xs i m,Res g ys j n =>
      then_by (target_order f g) (then_by (some xs ys) (then_by (Nat.compare m n) (index_order i j)))
  | _,_ => Nat.compare (kind_of a) (kind_of b)
  end.
(* Sums and products of the same value are written alike, so that the same call is seen to be
   the same: [n + m - 1] also where it was [(n - 1) + m], and [a*b] where it was [b*a]. What is
   added comes first, then what is taken away, and then the number. *)
Fixpoint insert {A} (order:A -> A -> comparison) (x:A) (xs:list A) : list A :=
  match xs with
  | [] => [x]
  | y::rest => match order x y with Gt => y::insert order x rest | _ => x::xs end
  end.
Definition sorted {A} (order:A -> A -> comparison) (xs:list A) : list A := fold_right (insert order) [] xs.
Fixpoint factors_order (m n:list exp) : comparison :=
  match m,n with
  | [],[] => Datatypes.Eq | [],_ => Lt | _,[] => Gt
  | a::m,b::n => then_by (in_order a b) (factors_order m n)
  end.
Definition product (m:list exp) : exp :=
  match m with [] => Const 1 | a::rest => fold_left (fun e b => Op Mul e b) rest a end.
Definition times_number (c:Z) m := if (c =? 1)%Z then product m else Op Mul (Const c) (product m).
Definition plus_number e (z:Z) :=
  if (z =? 0)%Z then e else if (z <? 0)%Z then Op Sub e (Const (- z)) else Op Add e (Const z).
Definition written (p:poly) : exp :=
  let terms := sorted (fun s t => factors_order (snd s) (snd t)) (map (fun t => (fst t,sorted in_order (snd t))) (snd p)) in
  let (more,less) := partition (fun t => (0 <? fst t)%Z) terms in
  let without e := fold_left (fun e t => Op Sub e (times_number (- fst t) (snd t))) less e in
  match more with
  | [] => without (Const (fst p))
  | t::rest => plus_number (without (fold_left (fun e t => Op Add e (times_number (fst t) (snd t))) rest
                                      (times_number (fst t) (snd t)))) (fst p)
  end.
(* 1 + i - 1 is i, if i is an integer. *)
Definition shortest w e :=
  match linear e with
  | (z,[]) => Const z
  | (0%Z,[(1%Z,[x])]) => match surely_int w x with Some true => x | _ => e end
  | p => match written p with Op o a b => Op o a b | _ => e end
  end.
(* A value with its heft, which tells most values apart at once. The first of a rule is to be
   written as the second. *)
Definition weighed := (exp * Z)%type.
Definition rule := (weighed * weighed)%type.
Definition rewrite_top (rules:list rule) (e:weighed) : weighed :=
  match fst e with
  | Const _ => e
  | _ => match find (fun r => Z.eqb (snd (fst r)) (snd e) && exp_eqb (fst (fst r)) (fst e)) rules with
         | Some r => snd r | None => e end
  end.
Section Rewriting.
Variable w : world.
Fixpoint rewrite_once rules e : weighed :=
  rewrite_top rules
    match e with
    | Arg _ => (e,1)
    | Const _ => (e,0)
    | Tuple es => let all := map (rewrite_once rules) es in (Tuple (map fst all),sum (map snd all))
    | Part a i =>
        let item := item_of (fst (rewrite_once rules a)) (fst (rewrite_once rules i)) in (item,heft item)
    | Rest a => let rest := neat w (rest_of (fst (rewrite_once rules a))) in (rest,heft rest)
    | Len a => let (a,h) := rewrite_once rules a in (Len a,1 + h)
    | Size a => let (a,h) := rewrite_once rules a in (Size a,1 + h)
    | Join a b => let whole := joined w (fst (rewrite_once rules a)) (fst (rewrite_once rules b)) in (whole,heft whole)
    | Op o a b => let sum := shortest w (Op o (fst (rewrite_once rules a)) (fst (rewrite_once rules b))) in (sum,heft sum)
    | Res who args j k =>
        let all := map (option_map (rewrite_once rules)) args in
        (Res who (map (option_map fst) all) j k,2 + sum (map (fun x => match x with Some a => snd a | None => 0 end) all))
    end%Z.
Fixpoint rewrite rules steps e : weighed :=
  match steps with
  | 0 => (e,heft e)
  | S n => let next := rewrite_once rules e in if exp_eqb e (fst next) then next else rewrite rules n (fst next)
  end.
Definition simplest_weighed rules := rewrite rules 8.
Definition simplest rules e := fst (simplest_weighed rules e).
Definition add_rule rules (p:exp * exp) : list rule :=
  let a := simplest_weighed rules (fst p) in let b := simplest_weighed rules (snd p) in
  if exp_eqb (fst a) (fst b) then rules else match then_by (Z.compare (snd a) (snd b)) (in_order (fst a) (fst b)) with
    | Lt => (b,a)::rules | _ => (a,b)::rules end.
End Rewriting.
(* A tuple of known length is the tuple of its items. *)
Definition spelled_out e n := Tuple (map (fun k => item_of e (Const (Z.of_nat k))) (seq 0 (Z.to_nat n))).
(* A tuple with n items or more is those items, and the rest of it after them. *)
Fixpoint rest_after n e := match n with 0 => e | S n => rest_of (rest_after n e) end.
Definition taken_apart e n := Join (spelled_out e (Z.of_nat n)) (rest_after n e).
(* Tuples are the same if and only if their items are: from a = [(x,) + b] follows that
   a[0] is x, and that the rest of a is b. *)
Definition written_first e := match e with Tuple es | Join (Tuple es) _ => length es | _ => 0 end.
Definition by_items (w:world) a b : list (exp * exp) :=
  let n := Nat.max (written_first a) (written_first b) in
  if (n =? 0) || (short <? n) then [] else
    map (fun k => (item_of a (Const (Z.of_nat k)),item_of b (Const (Z.of_nat k)))) (seq 0 n) ++
    [(neat w (rest_after n a),neat w (rest_after n b))].
(* What the length of a tuple says of the tuple itself, where that is all that is known. *)
Definition by_length (w:world) (f:claim) : list (exp * exp) :=
  match f with
  | (Le (Len e) (Const n),true) =>
      match surely_int w e with Some false => if (n <=? 0)%Z then [(e,Tuple [])] else [] | _ => [] end
  | (Le (Len e) _,false) | (Eq (Len e) (Const 0),false) =>
      match surely_int w e with
      | Some false => map (fun n => (e,taken_apart e n)) (filter (fun n => has_at_least w e (Z.of_nat n)) [1;2])
      | _ => []
      end
  | _ => []
  end.
Definition is_sum e := match e with Op _ _ _ => true | _ => false end.
(* An equation such as n = 1 + m is left for arithmetic. Written alike, its sides would say nothing. *)
Definition equations_of (w:world) : list (exp * exp) :=
  flat_map (fun f => match f with
    | (Eq a b,true) => (if is_sum a || is_sum b then [] else (a,b)::by_items w a b) ++
        match a,b with
        | Len e,Const n =>
            match surely_int w e with
            | Some false => if (n <=? Z.of_nat short)%Z then [(e,spelled_out e n)] else []
            | _ => []
            end
        | _,_ => []
        end
    | _ => [] end ++ by_length w f) w.
(* A rule can be of use to one before it, so go round until there is nothing new. *)
Fixpoint all_rules w rounds (equations:list (exp * exp)) rules : list rule :=
  match rounds with
  | 0 => rules
  | S n => let more := fold_left (add_rule w) equations rules in
           if length more =? length rules then rules else all_rules w n equations more
  end.
Definition rules_of (w:world) : list rule := all_rules w 8 (equations_of w) [].
Definition simplest_query w rules q :=
  match q with
  | IsInt a => IsInt (simplest w rules a)
  | Le a b => Le (simplest w rules a) (simplest w rules b)
  | Eq a b => Eq (simplest w rules a) (simplest w rules b)
  | Each a c t => Each (simplest w rules a) c t
  | Has who args j => Has who (map (option_map (simplest w rules)) args) j
  | Is t es => Is t (map (simplest w rules) es)
  end.
Definition simplified (w:world) : world :=
  let rules := rules_of w in map (fun f => (simplest_query w rules (fst f),snd f)) w.
