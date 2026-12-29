(* The checker: the interpreter of Core.v on symbols.

   A test that the facts do not decide stops the run with a question. The
   question splits the world in two, and the run starts again in each. *)
Require Export Facts.

(* Exactly one answer, at most one, any number, none. *)
Inductive effect := Succeeds | Decides | Iterates | Never.
(* A direction of a relation. Facts and the measure speak of its places as
   [Arg 0], [Arg 1], ...; needs and the measure may only use the inputs.
   Measures are compared like words in a dictionary. *)
Record promise := Promise { inputs:list bool; needs:world; eff:effect; gives:world; measure:list exp }.
Record relation := Relation { promises:list promise; body:goal }.

Definition filled (xs:row exp) := map (fun x => match x with Some e => e | None => Const 0 end) xs.

Section World.
Variable w:world.
(* A run only looks answers up. What it has to ask is worked out once, by
   [explore], and is then among the facts of the next run. *)
Definition find_out q : out bool :=
  match recall w q,q with
  | Some b,_ => Good b
  | None,IsInt e => match surely_int w e with Some b => Good b | None => Halt (Ask q) end
  | None,_ => Halt (Ask q)
  end.
Definition part e i :=
  match e with Tuple es => nth i es (Const 0) | _ => Part e (Const (Z.of_nat i)) end.
Definition has_length e n : out bool :=
  match e with
  | Tuple es => Good (length es =? n)
  | _ => let* int := find_out (IsInt e) in
         if int then Good false else find_out (Eq (Len e) (Const (Z.of_nat n)))
  end.
Fixpoint every {A} (f:A -> out bool) xs : out bool :=
  match xs with
  | [] => Good true
  | x::rest => let* b := f x in if b then every f rest else Good false
  end.
Fixpoint same fuel a b : out bool :=
  if exp_eqb a b then Good true else
  match fuel with
  | 0 => stop TooDeep
  | S k =>
      let parts es e :=
        let* fits := has_length e (length es) in
        if fits then every (fun p => same k (nth p es (Const 0)) (part e p)) (seq 0 (length es))
        else Good false in
      match a,b with
      | Tuple es,_ => parts es b
      | _,Tuple es => parts es a
      | _,_ => find_out (Eq a b)
      end
  end.
Definition equal := same 20.
(* For every item of a tuple that is written out, ask about the item. *)
Fixpoint truth_of fuel q : out bool :=
  match q with
  | Eq a c => equal a c
  | Each e c t =>
      match fuel with
      | 0 => stop TooDeep
      | S k =>
          let item x := let* b := truth_of k (subst_query (for_item x) c) in Good (Bool.eqb b t) in
          (fix go e := match e with
             | Tuple es => every item es
             | Join a b => let* x := go a in if x then go b else Good false
             | _ => find_out (Each e c t)
             end) e
      end
  | _ => find_out q
  end.
Definition holds_here (f:claim) : out bool :=
  let* b := truth_of 20 (fst f) in Good (Bool.eqb b (snd f)).

Definition set_sym (s:frame exp) i e : out (list (frame exp)) :=
  match s i with
  | None => Good [write s i e]
  | Some x => let* b := equal x e in Good (if b then [s] else [])
  end.
Definition integers (s:frame exp) x y (k:exp -> exp -> out (list (frame exp))) :=
  match s x,s y with
  | Some a,Some b =>
      let* i := find_out (IsInt a) in let* j := find_out (IsInt b) in
      if i && j then k a b else stop NotAnInteger
  | _,_ => stop NotAnInteger
  end.
Definition operate o a b :=
  match a,b with Const x,Const y => Const (compute o x y) | _,_ => Op o a b end.
Definition join a b := match a,b with Tuple xs,Tuple ys => Tuple (xs ++ ys) | _,_ => Join a b end.
Definition enact_sym e (s:frame exp) : out (list (frame exp)) :=
  match e with
  | Same x y => match s x,s y with
                | Some v,_ => set_sym s y v | _,Some v => set_sym s x v | _,_ => stop Waiting end
  | Lit x z => set_sym s x (Const z)
  | Pack x ids =>
      match s x with
      | Some e =>
          let* fits := has_length e (length ids) in
          if fits then set_all set_sym s ids (map (part e) (seq 0 (length ids))) else Good []
      | None => match present (load s ids) with
                | Some es => set_sym s x (Tuple es) | None => stop Waiting end
      end
  | Arith o x y z =>
      match s x,s y with
      | Some a,Some b =>
          let* i := find_out (IsInt a) in let* j := find_out (IsInt b) in
          match i,j,o with
          | true,true,_ => set_sym s z (operate o a b)
          | false,false,Add => set_sym s z (join a b)
          | _,_,_ => stop NotAnInteger
          end
      | _,_ => stop NotAnInteger
      end
  | AtMost x y => integers s x y (fun a b => let* t := find_out (Le a b) in Good (if t then [s] else []))
  | Below x y => integers s x y (fun a b => let* t := find_out (Le b a) in Good (if t then [] else [s]))
  | Number x => match s x with
                | Some e => let* t := find_out (IsInt e) in Good (if t then [s] else [])
                | None => stop Waiting end
  | Item x i y =>
      match s x,s i with
      | Some e,Some j =>
          let* t := find_out (IsInt e) in if t then stop NotATuple else
          let* t := find_out (IsInt j) in if t then
            let* low := find_out (Le (Const 0) j) in
            let* high := find_out (Le (Len e) j) in
            if low && negb high then
              set_sym s y (match e,j with
                           | Tuple es,Const z => nth (Z.to_nat z) es (Const 0) | _,_ => Part e j end)
            else Good []
          else Good []
      | _,_ => stop Waiting
      end
  end.

Variable library : list (list promise).
Variable own : list promise.
Variable current : list exp.              (* the measure of this call *)
(* What the relations that come with f promise, from what f promises. *)
Definition headed_promise p :=
  Promise (inputs p) (needs p) match eff p with Iterates => Decides | e => e end (gives p) (measure p).
Definition result_only (ins:list bool) := negb (last ins true) && forallb (fun b => b) (removelast ins).
Definition as_item n k := if k =? n then Arg 0 else Arg (S k).
Definition listed_promise p :=
  let n := pred (length (inputs p)) in
  Promise (inputs p) (needs p) Succeeds
    ((IsInt (Arg n),false)::map (fun f => (Each (Arg n) (subst_query (as_item n) (fst f)) (snd f),true)) (gives p))
    (measure p).
Fixpoint offers who :=
  match who with
  | Self => own | Earlier i => nth i library []
  | Listed f => map listed_promise (filter (fun p => result_only (inputs p)) (offers f))
  | Headed f => map headed_promise (offers f)
  end.
Definition pattern_eqb (xs:row exp) (p:promise) :=
  if list_eq_dec Bool.bool_dec (map (fun x => match x with Some _ => true | None => false end) xs) (inputs p)
  then true else false.
Fixpoint select (args:row exp) (ps:list promise) : out promise :=
  match ps with
  | [] => stop NoDirection
  | p::rest =>
      if pattern_eqb args p then
        let* ok := every (fun f => holds_here (subst_query (at_places (filled args)) (fst f),snd f)) (needs p) in
        if ok then Good p else select args rest
      else select args rest
  end.
Fixpoint descends (old new:list exp) : out unit :=
  match old,new with
  | a::old,b::new =>
      let* up := find_out (Le a b) in
      if up then let* level := find_out (Le b a) in if level then descends old new else stop NotSmaller
      else let* low := find_out (Le (Const 0) a) in if low then Good tt else stop NotSmaller
  | _,_ => stop NotSmaller
  end.
Fixpoint smaller who args p : out unit :=
  match who with
  | Earlier _ => Good tt
  | Listed f | Headed f => smaller f args p
  | Self => if length current =? length (measure p)
            then descends current (map (subst (at_places (filled args))) (measure p)) else stop NotSmaller
  end.
Definition chosen who args : out promise :=
  let* p := select args (offers who) in let* _ := smaller who args p in Good p.
Fixpoint results who (args:row exp) j k (xs:row exp) : row exp :=
  match xs with
  | [] => []
  | Some e::rest => Some e::results who args j (S k) rest
  | None::rest => Some (Res who args j k)::results who args j (S k) rest
  end.
(* Where answers are counted the callee may give at most one. Elsewhere the
   run follows any one of its answers. *)
Definition call_sym (d:bool) (t:nat) who args : out (list (row exp)) :=
  let* p := chosen who args in
  match d,eff p with
  | _,Never => Good []
  | true,Iterates => stop ManyAnswers
  | _,_ =>
      let j := if d then First else Any t in
      let* there := find_out (Has who args j) in
      Good (if there then [results who args j 0 args] else [])
  end.
Definition consequences q : world :=
  match q with
  | Has who args j =>
      match chosen who args with
      | Good p => map (fun f => (subst_query (at_places (filled (results who args j 0 args))) (fst f),snd f)) (gives p)
      | Halt _ => []
      end
  | _ => []
  end.
Definition impossible q :=
  match q with
  | Has who args First => match chosen who args with
                          | Good p => match eff p with Succeeds => true | _ => false end | Halt _ => false end
  | _ => false
  end.
End World.

Definition counting p := match eff p with Iterates => false | _ => true end.
Fixpoint arguments k (ins:list bool) : row exp :=
  match ins with
  | [] => [] | b::rest => (if b then Some (Arg k) else None)::arguments (S k) rest
  end.
Definition count_ok f n :=
  match f with Succeeds => n =? 1 | Decides => n <=? 1 | Iterates => true | Never => n =? 0 end.
Definition judge library own (g:goal) p w : out unit :=
  let* rows := invoke (enact_sym w) (call_sym w library own (measure p)) Tuple (set_sym w)
                 g (counting p) (arguments 0 (inputs p)) in
  if count_ok (eff p) (length rows) then
    let* ok := every (fun r => every (fun f => holds_here w (subst_query (at_places (filled r)) (fst f),snd f)) (gives p)) rows in
    if ok then Good tt else stop BrokenRange
  else stop BrokenEffect.

(* No values have these facts: something is and is not an integer, or the
   arithmetic is impossible. *)
Definition absurd (w:world) :=
  existsb (fun f => match f with
    | (IsInt e,b) => match surely_int w e with Some c => negb (Bool.eqb b c) | None => false end
    | _ => false end) w || contradicts w [].
(* The first world in which the run goes wrong, if there is one. [learnt] are
   the answers that follow from the facts w: they are kept apart, because more
   facts make arithmetic slower. Where an answer does not follow, the world
   splits. *)
Definition mostSplits := 40.
Fixpoint explore library own cur (f:world -> out unit) fuel splits learnt w : option (world * reason) :=
  match f (learnt ++ w) with
  | Good _ => None
  | Halt (Refuse r) => Some (w,r)
  | Halt (Ask q) =>
      match fuel,splits with
      | S k,S n =>
          match decide w q with
          | Some b => explore library own cur f k splits ((q,b)::learnt) w
          | None =>
              let enter u := if absurd u then None else explore library own cur f k n learnt u in
              let all := learnt ++ w in
              match enter ((q,true)::consequences all library own cur q ++ w) with
              | Some bad => Some bad
              | None => if impossible all library own cur q then None else enter ((q,false)::w)
              end
          end
      | _,_ => Some (w,TooDeep)
      end
  end.
Definition first_bad library own cur f w :=
  if absurd w then None else explore library own cur f 1000 mostSplits [] w.

(* Needs and the measure mention inputs only, and no answers of calls. *)
Fixpoint over_places (ok:nat -> bool) e : bool :=
  match e with
  | Arg k => ok k | Const _ => true
  | Tuple es => forallb (over_places ok) es
  | Part a b | Join a b | Op _ a b => over_places ok a && over_places ok b
  | Len a | Size a => over_places ok a
  | Res _ _ _ _ => false
  end.
Fixpoint query_over ok q : bool :=
  match q with
  | IsInt a => over_places ok a
  | Le a b | Eq a b => over_places ok a && over_places ok b
  | Each e q _ => over_places ok e && query_over (fun k => match k with 0 => true | S k => ok k end) q
  | Has _ _ _ => false
  end.
Definition fact_over ok (f:claim) := query_over ok (fst f).
Definition well_formed p :=
  let input k := nth k (inputs p) false in
  forallb (fact_over input) (needs p) && forallb (over_places input) (measure p) &&
  forallb (fact_over (fun k => k <? length (inputs p))) (gives p).
Definition complaint library r p : option (world * reason) :=
  if well_formed p then
    first_bad library (promises r) (measure p) (judge library (promises r) (body r) p) (needs p)
  else Some ([],BadName).
Fixpoint approve_all (code:list relation) : bool :=
  match code with
  | [] => true
  | r::rest => approve_all rest &&
      forallb (fun p => match complaint (map promises rest) r p with None => true | _ => false end) (promises r)
  end.
