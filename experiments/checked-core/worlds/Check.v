(* The checker: the interpreter of Core.v on symbols.

   A test that the facts do not decide stops the run with a question. The
   question splits the world in two, and the run starts again in each. *)
Require Export Equal.

(* Exactly one answer, at most one, any number, none. *)
Inductive effect := Succeeds | Decides | Iterates | Never.
(* A direction of a relation. Facts and the measure speak of its places as
   [Arg 0], [Arg 1], ...; needs and the measure may only use the inputs.
   Measures are compared like words in a dictionary. *)
Record promise := Promise { inputs:list bool; needs:world; eff:effect; gives:world; measure:list exp }.
(* A relation that is used as a type gets a fact of its own, [Is], that says
   which arguments it accepts. To check the promises of a relation such facts
   may be unfolded, if they are about values that are at most [depth] tuples
   deep in another. Calls of relations before it may be unfolded as well, if
   their arguments are less than [calls_depth] steps from known values, and so
   none if that is 0. Any depth is sound. *)
Record relation := Relation { promises:list promise; body:goal; is_type:bool; depth:nat; calls_depth:nat }.

Definition filled (xs:row exp) := map (fun x => match x with Some e => e | None => Const 0 end) xs.

(* Whether an expression speaks of these places only, and of no call. *)
Fixpoint over_places (ok:nat -> bool) e : bool :=
  match e with
  | Arg k => ok k | Const _ | Letter _ => true
  | Tuple es => forallb (over_places ok) es
  | Part a b | Join a b | Op _ a b => over_places ok a && over_places ok b
  | Len a | Size a | Rest a => over_places ok a
  | Res _ _ _ _ => false
  end.
Fixpoint query_over ok q : bool :=
  match q with
  | IsInt a | IsChar a => over_places ok a
  | Le a b | Eq a b => over_places ok a && over_places ok b
  | Each e q _ => over_places ok e && query_over (fun k => match k with 0 => true | S k => ok k end) q
  | Has _ _ _ => false
  | Is _ es => forallb (over_places ok) es
  end.
Definition fact_over ok (f:claim) := query_over ok (fst f).
(* A result that a promise says how to build from the inputs. *)
Definition says_what (ins:list bool) k (f:claim) :=
  match f with (Eq (Arg i) e,true) => (i =? k) && over_places (fun i => nth i ins false) e | _ => false end.
Definition built p k : option exp :=
  match find (says_what (inputs p) k) (gives p) with Some (Eq _ e,_) => Some e | _ => None end.
Definition trivial (f:claim) := match f with (Eq a b,_) | (Le a b,_) => exp_eqb a b | _ => false end.

Section World.
Variable w:world.
(* A run only looks answers up. What it has to ask is worked out once, by
   [explore], and is then among the facts of the next run. *)
Definition find_out q : out bool :=
  match recall w q,q with
  | Some b,_ => Good b
  | None,IsInt e => match surely_int w e with Some b => Good b | None => Halt (Ask q) end
  | None,IsChar e => match surely_char w e with Some b => Good b | None => Halt (Ask q) end
  | None,_ => Halt (Ask q)
  end.
Definition ask_tuple e : out bool :=
  let* int := find_out (IsInt e) in
  if int then Good false else
  if letters then let* char := find_out (IsChar e) in Good (negb char) else Good true.
Definition has_length e n : out bool :=
  match e with
  | Tuple es => Good (length es =? n)
  | _ => let* fits := ask_tuple e in
         if fits then find_out (Eq (Len e) (Const (Z.of_nat n))) else Good false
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
        if fits then every (fun p => same k (nth p es (Const 0)) (nth_item e p)) (seq 0 (length es))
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
  match a,b with Const x,Const y => Const (compute o x y) | _,_ => shortest w (Op o a b) end.
(* The item at an index that is not below 0. *)
Fixpoint item_at e j :=
  match j with
  | Const _ => item_in w e j
  | _ => match e with Rest a => item_at a (shortest w (Op Add j (Const 1))) | _ => Part e j end
  end.
Definition enact_sym e (s:frame exp) : out (list (frame exp)) :=
  match e with
  | Same x y => match s x,s y with
                | Some v,_ => set_sym s y v | _,Some v => set_sym s x v | _,_ => stop Waiting end
  | Lit x z => set_sym s x (Const z)
  | Spell x c => set_sym s x (Letter c)
  | Pack x ids =>
      match s x with
      | Some e =>
          let* fits := has_length e (length ids) in
          if fits then set_all set_sym s ids (map (nth_item e) (seq 0 (length ids))) else Good []
      | None => match present (load s ids) with
                | Some es => set_sym s x (Tuple es) | None => stop Waiting end
      end
  | Arith o x y z =>
      match s x,s y with
      | Some a,Some b =>
          let* i := find_out (IsInt a) in let* j := find_out (IsInt b) in
          match i,j,o with
          | true,true,_ => set_sym s z (operate o a b)
          | false,false,Add =>
              let* i := ask_tuple a in let* j := ask_tuple b in
              if i && j then set_sym s z (joined w a b) else stop NotAnInteger
          | _,_,_ => stop NotAnInteger
          end
      | _,_ => stop NotAnInteger
      end
  | AtMost x y => integers s x y (fun a b => let* t := find_out (Le a b) in Good (if t then [s] else []))
  | Below x y => integers s x y (fun a b => let* t := find_out (Le b a) in Good (if t then [] else [s]))
  | Number x => match s x with
                | Some e => let* t := find_out (IsInt e) in Good (if t then [s] else [])
                | None => stop Waiting end
  | Lettered x => match s x with
                | Some e => let* t := find_out (IsChar e) in Good (if t then [s] else [])
                | None => stop Waiting end
  | Item x i y =>
      match s x,s i with
      | Some e,Some j =>
          let* t := ask_tuple e in if negb t then stop NotATuple else
          let* t := find_out (IsInt j) in if t then
            let* low := find_out (Le (Const 0) j) in
            let* high := find_out (Le (Len e) j) in
            if low && negb high then
              set_sym s y (item_at e j)
            else Good []
          else Good []
      | _,_ => stop Waiting
      end
  | Tail x y =>
      match s x with
      | Some e => let* t := ask_tuple e in if negb t then stop NotATuple else set_sym s y (rest_in w e)
      | None => stop Waiting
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
    (a_tuple (Arg n) ++ map (fun f => (Each (Arg n) (subst_query (as_item n) (fst f)) (snd f),true)) (gives p))
    (measure p).
(* What holds for the item at place n of each call, in terms of the tuple. *)
Definition for_items n (f:claim) : claim := (Each (Arg n) (subst_query (as_item n) (fst f)) (snd f),true).
Definition without n (f:claim) := query_over (fun k => negb (k =? n)) (fst f).
Definition for_all n f := if without n f then f else for_items n f.
(* An upper bound, as an item is smaller than its tuple. *)
Definition of_item n e : option exp :=
  if exp_eqb e (Size (Arg n)) then Some (Op Sub (Size (Arg n)) (Const 1))
  else if over_places (fun k => negb (k =? n)) e then Some e else None.
Definition everywhere_promise n p : list promise :=
  let last := pred (length (inputs p)) in
  match present (map (of_item n) (measure p)),eff p with
  | Some smaller,(Succeeds | Decides) =>
      if result_only (inputs p) && (n <? last) then
        [Promise (inputs p) (a_tuple (Arg n) ++ map (for_all n) (needs p)) (eff p)
           ((Eq (Arg last) (Arg n),true)::map (for_items n) (filter (without last) (gives p))) smaller]
      else []
  | _,_ => []
  end.
(* What gets smaller matters to calls of itself only, as other functions are
   known to end. So `even`, where the number gets smaller, can test each item. *)
Fixpoint calls_self who :=
  match who with
  | Self => true | Earlier _ => false
  | Listed f | Headed f | Everywhere _ f => calls_self f
  end.
Definition as_called who p := if calls_self who then p else Promise (inputs p) (needs p) (eff p) (gives p) [].
Fixpoint offers who :=
  match who with
  | Self => own | Earlier i => nth i library []
  | Listed f => map listed_promise (filter (fun p => result_only (inputs p)) (offers f))
  | Headed f => map headed_promise (offers f)
  | Everywhere n f => flat_map (fun p => everywhere_promise n (as_called f p)) (offers f)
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
  | Listed f | Headed f | Everywhere _ f => smaller f args p
  | Self => if length current =? length (measure p)
            then descends current (map (subst (at_places (filled args))) (measure p)) else stop NotSmaller
  end.
Definition chosen who args : out promise :=
  let* p := select args (offers who) in let* _ := smaller who args p in Good p.
Fixpoint results p who (args:row exp) j k (xs:row exp) : row exp :=
  match xs with
  | [] => []
  | Some e::rest => Some e::results p who args j (S k) rest
  | None::rest =>
      Some match built p k with Some e => neat w (subst (at_places (filled args)) e) | None => Res who args j k end
      ::results p who args j (S k) rest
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
      Good (if there then [results p who args j 0 args] else [])
  end.
Definition consequences q : world :=
  match q with
  | Has who args j =>
      match chosen who args with
      | Good p => filter (fun f => negb (trivial f))
          (map (fun f => (subst_query (at_places (filled (results p who args j 0 args))) (fst f),snd f)) (gives p))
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
Definition disagree (w:world) :=
  existsb (fun f => match f with
    | (IsInt e,b) => match surely_int w e with Some c => negb (Bool.eqb b c) | None => false end
    | (IsChar e,b) => match surely_char w e with Some c => negb (Bool.eqb b c) | None => false end
    (* Nothing else sees that these three disagree with other facts. *)
    | (Eq a b,false) => exp_eqb a b
    | (Eq a b,true) => match letters_say w a b with Some t => negb t | None => false end
    | (Each e c t,false) => of_every w e c t
    (* What is said of every item is not so of one that is written out. *)
    | (Each e c t,true) => existsb (fun x => match recall w (subst_query (for_item x) c) with
        | Some b => negb (Bool.eqb b t) | None => false end) (written_items e)
    | (Is _ _,false) =>
        existsb (fun g => query_eqb (fst f) (fst g) && snd g) (with_items (unique_parts (query_parts (fst f))) w)
    | _ => false end) w.
Definition absurd (w:world) := disagree w || contradicts w [].
(* The same for a world that has just been split on q, which nothing decided, so that
   arithmetic of q alone is not impossible. That leaves what comes with an answer. *)
Definition absurd_since (more w:world) :=
  disagree w || match more with [] => false | _ => contradicts w [] end.
(* Any item of a short tuple is one of a few. So t[j] is looked at for each j,
   if the length of t is known and j is not. In a table that is written out, as the
   days of the months are, each item is known then, so it may be longer. *)
Definition longest_table := 40.
Definition which_item (w:world) (p:exp * exp) : list query :=
  let (t,j) := p in
  match j,known_length w t with
  | Const _,_ | _,None => []
  | _,Some n =>
      if (n <=? Z.of_nat (match t with Tuple _ => longest_table | _ => short end))%Z then
        match decide_plain w (Le (Const 0) j),decide_plain w (Le (Len t) j) with
        | Some true,Some false => map (fun k => Eq j (Const (Z.of_nat k))) (seq 0 (Z.to_nat n))
        | _,_ => []
        end
      else []
  end.
Fixpoint first_open (w:world) (cases:list query) : option query :=
  match cases with
  | [] => None
  | q::rest => match recall w q with Some true => None | Some false => first_open w rest | None => Some q end
  end.
Fixpoint first_some {A B} (f:A -> option B) xs : option B :=
  match xs with [] => None | x::rest => match f x with Some y => Some y | None => first_some f rest end end.
(* What is an item of a table, a tuple that is written out, is one of its rows.
   In a row all is known, so this is asked before anything else. *)
Definition which_row (w:world) : option query :=
  first_some (first_open w) (filter (fun c => match c with [] => false | _ => true end)
    (flat_map (fun f => match f with (Eq _ (Part (Tuple es) j),true) => [which_item w (Tuple es,j)] | _ => [] end) w)).
(* The same for a question about what is in a row, such as whether [plan[i][1]] is an integer.
   A number in a row is mostly compared with something unknown, and then the row settles nothing. *)
Definition asks_kind q := match q with IsInt _ | IsChar _ | Each _ _ _ | Is _ _ => true | _ => false end.
Definition row_asked (w:world) q : option query :=
  if negb (asks_kind q) then None else
  first_some (first_open w) (filter (fun c => match c with [] => false | _ => true end)
    (flat_map (fun p => match written_out w (fst p) with Tuple _ => [which_item w p] | _ => [] end) (items_of [(q,true)] []))).
Definition first_to_know w q :=
  match which_row w with Some row => row | None => match row_asked w q with Some row => row | None => q end end.
(* The first world in which the run goes wrong, if there is one. [learnt] are
   the answers that follow from the facts w: they are kept apart, because more
   facts make arithmetic slower. Only a length is a fact at once, as the size of
   a tuple is the sum of its parts where its length is known. Where an answer
   does not follow, the world splits. *)
Definition mostSplits := 150.
Definition tells_length (f:claim) := match f with (Eq (Len _) (Const _),true) => true | _ => false end.
(* The facts that a test needs, more or less: what can be left out is left out,
   half of the facts at a time. Nothing is proved of this search, as the result is
   tested again. *)
Fixpoint left_over (test:world -> bool) depth (before part after:world) : world :=
  match part with
  | [] => []
  | _ => if test (before ++ after) then [] else
      match depth,part with
      | S d,_::_::_ =>
          let half := Nat.div2 (length part) in
          let front := left_over test d before (firstn half part) (skipn half part ++ after) in
          front ++ left_over test d (before ++ front) (skipn half part) after
      | _,_ => part
      end
  end.
Definition needed (test:world -> bool) (w:world) : world :=
  let some := left_over test 9 [] w [] in if test some then some else w.
Definition fact_eqb (f g:claim) := query_eqb (fst f) (fst g) && Bool.eqb (snd f) (snd g).
Definition said_in (w:world) f := existsb (fact_eqb f) w.
Definition leaving_out w f : world := filter (fun g => negb (said_in w g)) f.
Definition both (v w:world) : world := v ++ leaving_out v w.
(* A world that is closed, with the facts that this needed, or one where the run goes wrong. *)
Inductive explored := Closed (by_:world) | Open (w:world) (r:reason).
(* Where the needed facts are all in w, the question that made this world out of w
   had nothing to do with it. Then the other answer need not be looked at. *)
Fixpoint explore library own cur (close:world -> out world) fuel splits learnt w : explored :=
  let all := learnt ++ w in
  match close all with
  | Good core => Closed core
  | Halt (Refuse r) => Open w r
  | Halt (Ask q) =>
      match fuel,splits with
      | S k,S n =>
          match decide w q with
          | Some b =>
              match (if tells_length (q,b) then explore library own cur close k splits learnt ((q,b)::w)
                     else explore library own cur close k splits ((q,b)::learnt) w) with
              | Open w r => Open w r
              | Closed core =>
                  if forallb (said_in all) core then Closed core else
                  let decides u := match decide u q with Some c => Bool.eqb b c | None => false end in
                  let why := needed (if confirms w q b then fun u => confirms u q b else decides) w in
                  Closed (both why (leaving_out [(q,b)] core))
              end
          | None =>
              let q := first_to_know all q in
              let enter more u := if absurd_since more u then Closed (needed (if disagree u then disagree else absurd) u) else explore library own cur close k n learnt u in
              let more := consequences all library own cur q in
              match enter more ((q,true)::more ++ w) with
              | Open w r => Open w r
              | Closed yes =>
                  if forallb (said_in all) yes then Closed yes else
                  let used := leaving_out all (filter (said_in yes) more) in
                  let follow u := forallb (said_in (consequences u library own cur q)) used in
                  let old := both (leaving_out ((q,true)::used) yes) (match used with [] => [] | _ => needed follow all end) in
                  if impossible all library own cur q then Closed (both old (needed (fun u => impossible u library own cur q) all))
                  else match enter [] ((q,false)::w) with
                       | Open w r => Open w r
                       | Closed no => if forallb (said_in all) no then Closed no else Closed (both old (leaving_out [(q,false)] no))
                       end
              end
          end
      | _,_ => Open w TooDeep
      end
  end.
Definition first_bad library own cur close w : option (world * reason) :=
  if absurd w then None else
  match explore library own cur close 1000 mostSplits [] w with
  | Closed core => if forallb (said_in w) core then None else Some (w,TooDeep)
  | Open w r => Some (w,r)
  end.

(* Needs and the measure mention inputs only, and no answers of calls. *)
Definition well_formed p :=
  let input k := nth k (inputs p) false in
  forallb (fact_over input) (needs p) && forallb (over_places input) (measure p) &&
  forallb (fact_over (fun k => k <? length (inputs p))) (gives p).

(* A test ends for all arguments that fit its needs, with one answer or none.
   Its needs say nothing of types, as they say where a type means something. *)
Fixpoint says_type q := match q with Is _ _ => true | Each _ q _ => says_type q | _ => false end.
Definition is_test p :=
  result_only (inputs p) && negb (existsb (fun f => says_type (fst f)) (needs p)) &&
  match eff p with Succeeds | Decides => true | _ => false end.
(* What a relation promises to those after it. By definition a type has an
   answer where [Is] holds and none elsewhere. *)
Definition asking_promises t p :=
  let args := map Arg (seq 0 (pred (length (inputs p)))) in
  if is_test p then
    [Promise (inputs p) (needs p ++ [(Is t args,true)]) Succeeds (gives p) (measure p);
     Promise (inputs p) (needs p ++ [(Is t args,false)]) Never [] (measure p)]
  else [].
(* Whether these arguments surely fit a test of the relation, so that [Is]
   means something for them. *)
Definition surely_takes w r (es:list exp) :=
  is_type r && existsb (fun p => is_test p && (length (inputs p) =? S (length es)) &&
    forallb (fun f => match decide_plain w (subst_query (at_places (es ++ [Const 0])) (fst f)) with
      | Some b => Bool.eqb b (snd f) | None => false end) (needs p)) (promises r).
(* If a test has an answer then the type accepts these arguments. *)
Definition says_accepted t p :=
  if is_test p then Promise (inputs p) (needs p) (eff p) (gives p ++ [(Is t (map Arg (seq 0 (pred (length (inputs p))))),true)]) (measure p) else p.
(* Only where a test may have no answer does anybody have to ask what it accepts.
   A caller uses the first promise that fits, so each keeps its place. *)
Definition may_reject p := is_test p && match eff p with Decides => true | _ => false end.
Definition type_promises t p := if may_reject p then asking_promises t p else [says_accepted t p].
Definition offered t r :=
  if is_type r then flat_map (type_promises t) (promises r) ++ map (says_accepted t) (promises r) else promises r.
Fixpoint library_of code :=
  match code with [] => [] | r::rest => offered (length rest) r::library_of rest end.

(* A target of the relation [Earlier i], as the current relation calls it. *)
Fixpoint seen_from i who :=
  match who with
  | Self => Earlier i | Earlier j => Earlier (S i + j)
  | Listed f => Listed (seen_from i f) | Headed f => Headed (seen_from i f)
  | Everywhere n f => Everywhere n (seen_from i f)
  end.
(* The run of an earlier relation, as the current one sees it. *)
Definition run_earlier (rest:list relation) own cur w i (r:relation) args : out (list (row exp)) :=
  invoke (enact_sym w) (fun d t who => call_sym w (library_of rest) own cur d t (seen_from i who)) Tuple (set_sym w)
    (body r) true args.
Definition try_type rest own cur w i r es := run_earlier rest own cur w i r (map Some es ++ [None]).
(* Whether the first answer to a call is what the run of its body has found.
   A result that the promise says how to build is not asked about. *)
Definition same_answer w who args p (row:row exp) : out bool :=
  every (fun k => holds_here w (Eq (Res who args First k) (nth k (filled row) (Const 0)),true))
    (filter (fun k => match nth k args None,built p k with None,None => true | _,_ => false end) (seq 0 (length args))).
(* Unfolding: run a type on arguments that it is said to accept, or not to, or a
   relation on the arguments of a call that is known to have an answer, or none.
   A world in which the run ends otherwise is not possible. The run may ask
   questions, and so finds out what the fact means. *)
Definition unfold_call (rest:list relation) own cur w i args b : out bool :=
  match nth_error rest i,chosen w (library_of rest) own cur (Earlier i) args with
  | Some r,Good p =>
      let* rows := run_earlier rest own cur w i r args in
      match rows,b with
      | [],false => Good true
      | row::_,true => same_answer w (Earlier i) args p row
      | _,_ => Good false
      end
  | _,_ => Good true
  end.
(* Why no values have the facts of a world: arithmetic of the items that they mention, or
   of the facts with equal values written alike, or a fact that isn't what a run gives. *)
Inductive impossibility := ByItems | ByEquations | ByFact (fact:claim).
(* Whether a question has two answers that may both be possible. What an unfolded call has
   to be has one, so no work is done twice after it. *)
Definition is_choice q :=
  match q with
  | Le _ _ => true
  | Eq (Res _ _ _ _) _ | Eq _ (Res _ _ _ _) => false
  | Eq _ _ => true
  | _ => false
  end.
(* [choice] is the first of these questions. It is asked when there is no other, and nothing
   that is impossible. *)
Fixpoint unfold_types rest own cur w (facts:world) (choice:option query) (otherwise:out impossibility) : out impossibility :=
  match facts with
  | [] => match choice with Some q => Halt (Ask q) | None => otherwise end
  | fact::facts =>
      let next choice := unfold_types rest own cur w facts choice otherwise in
      let ask q := if is_choice q then next (match choice with None => Some q | _ => choice end) else Halt (Ask q) in
      match fact with
      | (Is t es,b) =>
          let i := length rest - S t in
          match nth_error rest i with
          | Some r =>
              if (t <? length rest) && surely_takes w r es then
                match try_type rest own cur w i r es with
                | Good rows => if Bool.eqb (0 <? length rows) b then next choice else Good (ByFact fact)
                | Halt (Ask q) => ask q
                | Halt (Refuse _) => next choice
                end
              else next choice
          | None => next choice
          end
      | (Has (Earlier i) args First,b) =>
          match unfold_call rest own cur w i args b with
          | Good true => next choice
          | Good false => Good (ByFact fact)
          | Halt (Ask q) => ask q
          | Halt (Refuse _) => next choice
          end
      | _ => next choice
      end
  end.
(* Unfolding says most where a value has been built or taken apart already:
   the type then takes the same way through its body. *)
Definition length_known (w:world) e :=
  existsb (fun f => match f with (Eq (Len a) (Const _),_) => exp_eqb a e | _ => false end) w.
Definition shape_known w e :=
  match e with
  | Tuple _ | Const _ | Letter _ => true
  | _ => length_known w e
  end.
Definition clear_shape w es :=
  existsb (shape_known w) es &&
  forallb (fun e => shape_known w e || match surely_int w e with Some true => true | _ => false end) es.
(* The part of a part of a value is two deep in it. Without a limit the tail
   of a list would be unfolded, then its tail, and so on. *)
Fixpoint deep e :=
  match e with
  | Part a _ | Rest a => S (deep a)
  | Op _ a b | Join a b => Nat.max (deep a) (deep b)
  | _ => 0
  end.
Definition mostUnfolded := 60.
(* How many steps an argument is from known values. A loop over an index calls
   itself with i + 1, then with i + 1 + 1, and so on. What the relation's own
   calls give is known as well: unfolding others does not make more of these.
   A tuple that is written out is a step back, as a body takes it apart. A sum in it is
   no step, as a loop counts with its arguments and not with the items of a list. *)
Fixpoint steps_from e :=
  match e with
  | Part a b | Op _ a b => S (Nat.max (steps_from a) (steps_from b))
  | Rest a => S (steps_from a)
  (* What comes after an item is the rest of this tuple, so that is a step back too. *)
  | Join a b => Nat.max (steps_from a) (match a with Tuple (_::_) => pred (steps_from b) | _ => steps_from b end)
  | Tuple es => pred (list_max (map (fun e => match e with
      | Op _ a b => Nat.max (steps_from a) (steps_from b) | _ => steps_from e end) es))
  | Len a | Size a => steps_from a
  | Res who args _ _ => if calls_self who then 0 else S (list_max (map (fun x => match x with Some e => steps_from e | None => 0 end) args))
  | _ => 0
  end.
(* The values that a fact is about, if it can be unfolded. *)
Definition subjects (f:claim) :=
  match fst f with
  | Is _ es => es
  | Has _ args _ => flat_map (fun x => match x with Some e => [e] | None => [] end) args
  | _ => []
  end.
Fixpoint calls_itself (g:goal) : bool :=
  match g with
  | Use who _ => calls_self who
  | Or a b | And a b | For _ a b _ _ => calls_itself a || calls_itself b
  | If _ c a b => calls_itself c || calls_itself a || calls_itself b
  | Once _ _ g | All _ g _ _ => calls_itself g
  | Yes | No | Tell _ => false
  end.
(* The calls to unfold, the nearest first and then the oldest first. What a type
   accepts is unfolded already. Steps are only counted where a relation calls
   itself, as unfolding any other comes to an end. *)
Definition of_calls (rest:list relation) n (w:world) : world :=
  let calls := filter (fun f => match fst f with
    | Has (Earlier i) _ First => match nth_error rest i with Some r => negb (is_type r) | None => false end
    | _ => false end) (rev w) in
  let steps f := match fst f with
    | Has (Earlier i) _ _ => match nth_error rest i with
        | Some r => if calls_itself (body r) then list_max (map steps_from (subjects f)) else 0 | None => 0 end
    | _ => 0 end in
  firstn mostUnfolded (flat_map (fun k => filter (fun f => steps f =? k) calls) (seq 0 n)).
(* The facts to unfold: those of a clear shape first, and the oldest first.
   What is said of every item of a tuple is said of the items in this world. *)
Definition known_equal w a b :=
  exp_eqb a b || match recall w (Eq a b) with Some t => t | None => match recall w (Eq b a) with Some t => t | None => false end end.
(* If x = t[0], what is said of t[0] is said of x as well. It is needed once. *)
Fixpoint said_once (w:world) (seen facts:world) : world :=
  match facts with
  | [] => []
  | f::rest =>
      let again g := match fst f,fst g with
        | Is k es,Is l gs => Nat.eqb k l && Bool.eqb (snd f) (snd g) && Nat.eqb (List.length es) (List.length gs) &&
            forallb (fun p => known_equal w (fst p) (snd p)) (List.combine es gs)
        | _,_ => false end in
      if existsb again seen then said_once w seen rest else f::said_once w (f::seen) rest
  end.
(* Only a type that calls itself needs the limit. Where calls are looked into, others have none. *)
Definition of_types (rest:list relation) depth calls (w:world) : world :=
  let is_simple t := (0 <? calls) && match nth_error rest (length rest - S t) with
    | Some r => negb (calls_itself (body r)) | None => false end in
  let all := with_items (items_of w []) (across w) in
  let about b := filter (fun f => match fst f with
    | Is t es => (is_simple t || forallb (fun e => deep e <=? depth) es) && Bool.eqb (clear_shape w es) b | _ => false end) (rev all) in
  firstn mostUnfolded (said_once all [] (about true ++ about false)).
(* A value of a clear shape takes one way through a body, where others are split
   into cases. So what is about these comes first, be it a type or a call. *)
Definition to_unfold rest depth calls (w:world) : world :=
  let types := of_types rest depth calls w in let calls := of_calls rest calls w in
  let clear b := filter (fun f => Bool.eqb (clear_shape w (subjects f)) b) in
  clear true types ++ clear true calls ++ clear false types ++ clear false calls.
Definition absurd_items (w:world) := absurd (with_items (items_of w []) (across (across w))).
Definition by_cases (w:world) why : out impossibility :=
  let items := items_of w [] in
  let cases := filter (fun c => match c with [] => false | _ => true end) (map (which_item w) items) in
  match cases with
  | [] => stop why
  | _ => match first_some (first_open w) cases with
         | Some q => Halt (Ask q)
         | None => if absurd_items w then Good ByItems else stop why
         end
  end.
(* One question can lead to many thousands of worlds. In ExtractQuick.v this
   function looks at the time, and stops the search when that is over. *)
Definition next_world (w:world) := w.
(* What to ask where a run would be refused, before it is. *)
Definition absurd_equations (w:world) := absurd (simplified w).
Definition look_closer rest own cur depth calls w why : out impossibility :=
  match which_row w with
  | Some q => Halt (Ask q)
  | None =>
      let unfold facts := unfold_types rest own cur w (to_unfold rest depth calls facts) None in
      (* What follows from equations is looked at only where calls are looked into, as most checks
         need none of it, and only before a world is divided, as it takes long. *)
      match unfold w (stop why) with
      | Good how => Good how
      | Halt (Ask q) => if (0 <? calls) && is_choice q && absurd_equations w then Good ByEquations else Halt (Ask q)
      | Halt (Refuse _) =>
          if calls =? 0 then by_cases w why
          else if absurd_equations w then Good ByEquations
          else unfold (simplified w) (by_cases w why)
      end
  end.
Definition refutes rest own cur (w:world) fact :=
  (said_in w fact || said_in (with_items (items_of w []) (across w)) fact || said_in (simplified w) fact ||
    said_in (with_items (items_of (simplified w) []) (across (simplified w))) fact) &&
  match unfold_types rest own cur w [fact] None (stop TooDeep) with Good _ => true | _ => false end.
Definition is_good {A} (m:out A) := match m with Good _ => true | _ => false end.
(* Whether a world is closed, and by which facts: the run goes well, or no values have them. *)
Definition with_types rest own cur depth calls (f:world -> out unit) w : out world :=
  let closed test := let core := needed test w in if test core then Good core else stop TooDeep in
  match f (next_world w) with
  | Good _ => closed (fun u => is_good (f u))
  | Halt (Refuse why) =>
      match look_closer rest own cur depth calls w why with
      | Good ByItems => closed absurd_items
      | Good ByEquations => closed absurd_equations
      | Good (ByFact fact) => closed (fun u => refutes rest own cur u fact)
      | Halt halt => Halt halt
      end
  | Halt (Ask q) => Halt (Ask q)
  end.

Definition complaint rest r p : option (world * reason) :=
  if well_formed p then
    let library := library_of rest in
    first_bad library (promises r) (measure p)
      (with_types rest (promises r) (measure p) (depth r) (calls_depth r) (judge library (promises r) (body r) p)) (needs p)
  else Some ([],BadName).
Fixpoint approve_all (code:list relation) : bool :=
  match code with
  | [] => true
  | r::rest => approve_all rest &&
      forallb (fun p => match complaint rest r p with None => true | _ => false end) (promises r)
  end.
(* One more relation, for a program that is approved already. Many programs have most of
   their relations in common, so [scripts/worlds] remembers which it has seen. *)
Definition approve_next (r:relation) (rest:list relation) : bool :=
  forallb (fun p => match complaint rest r p with None => true | _ => false end) (promises r).
