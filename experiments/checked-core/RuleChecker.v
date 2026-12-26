(* One pass checks types, sizes and the number of answers. *)
Require Export RuleCore FirstOrderChecker.
Import ListNotations.

(* What is known about a value: its kind, whether its size is zero, and a
   distance below the size n of the measure. [Some k] means size + k <= n. *)
Inductive shape := Any | Empty | Full.
Record info := Info { sort:kind; form:shape; below:option nat }.
Definition facts := frame info.
Definition anything k := Info k Any None.
Definition describe v :=
  match size v with
  | 0 => Info (typeOf v) Empty (Some 0)
  | _ => Info (typeOf v) Full None
  end.

(* How many answers: at least [fst], at most [snd]. No range is a refusal. *)
Definition range := (nat * option nat)%type.
Definition verdict := option range.
Definition none : verdict := Some (0,Some 0).
Definition one : verdict := Some (1,Some 1).
Definition most (f:nat -> nat -> nat) (a b:option nat) :=
  match a,b with Some x,Some y => Some (f x y) | _,_ => None end.
Definition times (a b:option nat) :=
  match a,b with
  | Some 0,_ | _,Some 0 => Some 0
  | Some x,Some y => Some (x*y)
  | _,_ => None
  end.
Definition both (f:range -> range -> range) (a b:verdict) :=
  match a,b with Some x,Some y => Some (f x y) | _,_ => None end.
Definition plus := both (fun a b => (fst a + fst b,most Nat.add (snd a) (snd b))).
(* Either one or the other *)
Definition join := both (fun a b => (Nat.min (fst a) (fst b),most Nat.max (snd a) (snd b))).
Definition each (r:range) (a:verdict) :=
  match a with Some b => Some (fst r * fst b,times (snd r) (snd b)) | None => None end.
Definition maybe := join none.

(* Two facts about one value. [None] when they contradict each other. *)
Definition meetForm a b :=
  match a,b with
  | Any,c | c,Any => Some c
  | Empty,Empty => Some Empty
  | Full,Full => Some Full
  | _,_ => None
  end.
Definition meetBelow a b :=
  match a,b with
  | Some x,Some y => Some (Nat.max x y)
  | None,c | c,None => c
  end.
(* Two empty tuples, or two zeros, are equal without looking further. *)
Definition certain a b := match a,b with Empty,Empty => true | _,_ => false end.

(* The value of slot i satisfies f. A fresh slot receives it. A known one
   is compared, and what survives satisfies both facts. *)
Definition learn (s:facts) i f (k:facts -> info -> verdict) : verdict :=
  match s i with
  | None => k (write s i f) f
  | Some g =>
      if kindEq (sort g) (sort f) then
        match meetForm (form g) (form f) with
        | None => none
        | Some e =>
            let m := Info (sort f) e (meetBelow (below g) (below f)) in
            (if certain (form g) (form f) then fun v => v else maybe) (k (write s i m) m)
        end
      else None
  end.
Definition up b := match b with Some k => Some (S k) | None => None end.
Definition down b := match b with Some (S k) => Some k | _ => None end.
Definition sumForm a b :=
  match a,b with Full,_ | _,Full => Full | Empty,Empty => Empty | _,_ => Any end.
Definition foresee e (s:facts) (k:facts -> verdict) : verdict :=
  match e with
  | Same x y =>
      match s x,s y with
      (* both sides keep everything known about either *)
      | Some f,_ => learn s y f (fun u m => k (write u x m))
      | _,Some f => learn s x f (fun u _ => k u)
      | _,_ => None
      end
  | Is x v => learn s x (describe v) (fun u _ => k u)
  | Cell z h t =>
      match s z with
      | Some (Info Number _ _) => None
      | Some (Info Tuple Empty _) => none
      | Some (Info Tuple e b) =>
          (match e with Any => maybe | _ => fun v => v end)
          (learn (write s z (Info Tuple Full b)) h (anything Number) (fun u _ =>
             learn u t (Info Tuple Any (up b)) (fun w _ => k w)))
      | None =>
          match s h,s t with
          | Some (Info Number _ _),Some (Info Tuple _ b) => k (write s z (Info Tuple Full (down b)))
          | _,_ => None
          end
      end
  | Sum x y z =>
      match s x,s y with
      | Some (Info Number a _),Some (Info Number b _) =>
          learn s z (Info Number (sumForm a b) None) (fun u _ => k u)
      | _,_ => None
      end
  | Zero x yes =>
      match s x with
      | Some (Info Number e b) =>
          let want := if yes then Empty else Full in
          match meetForm e want with
          | None => none
          | Some _ => (match e with Any => maybe | _ => fun v => v end)
                        (k (write s x (Info Number want b)))
          end
      | _ => None
      end
  end.
Fixpoint settling fuel (s:facts) es (k:state info -> verdict) : verdict :=
  match fuel with
  | 0 => k (s,es)
  | S j => match pick s es with
           | None => k (s,es)
           | Some (e,rest) => foresee e s (fun u => settling j u rest k)
           end
  end.
Definition waking s es := settling (length es) s es.

(* A promise per direction. [Out f] states a fact about the answer, with
   sizes relative to the measure, the input named by [measure]. *)
Inductive effect := Succeeds | Decides | Iterates.
Inductive place := In_ (k:kind) | Out (f:info).
Record promise := Promise { places:list place; measure:option nat; gives:effect }.
Definition rangeOf e : range :=
  match e with Succeeds => (1,Some 1) | Decides => (0,Some 1) | Iterates => (0,None) end.
Definition inside (a b:range) :=
  (fst b <=? fst a) &&
  match snd a,snd b with
  | _,None => true
  | Some x,Some y => x <=? y
  | None,Some _ => false
  end.
Definition given p := match p with In_ k => Some k | Out _ => None end.
Definition wants m := map given (places m).
Definition starts m : facts := fun i =>
  match enter (wants m) i with
  | Some k => Some (Info k Any (match measure m with
                 | Some j => if i =? j then Some 0 else None
                 | None => None end))
  | None => None
  end.
Definition interface := list promise.
Record relation := Rel { promises:interface; body:rule }.

(* How far the measure of a call lies below the measure of its caller. *)
Definition distance m (r:list (option info)) :=
  match measure m with
  | None => None
  | Some i => match enter r i with Some f => below f | None => None end
  end.
Definition fits who r m :=
  if kindsEq (view sort r) (wants m)
  then if recurs who then match distance m r with Some (S _) => true | _ => false end
       else true
  else false.
(* A size the callee states below its own measure, seen by the caller. *)
Definition shift d f := Info (sort f) (form f)
  (match d,below f with Some a,Some b => Some (a+b) | _,_ => None end).
Definition results d m := map (fun p => match p with
  | In_ _ => None | Out f => Some (shift d f) end) (places m).
Definition asking (self:interface) lib who args (st:state info) (k:state info -> verdict) :=
  let (s,es) := st in
  match select self lib who with
  | None => None
  | Some ms =>
      if separated s args then
        match find (fits who (load s args)) ms with
        | Some m => each (rangeOf (gives m))
            (waking (save s args (results (distance m (load s args)) m)) es k)
        | None => None
        end
      else None
  end.

(* A choice first asks what the variables it tests look like. That is how
   x = [] and x = a :: t are seen to exclude each other. *)
Fixpoint tests g :=
  match g with
  | Tell (Is x _) | Tell (Cell x _ _) | Tell (Zero x _) => [x]
  | Or a b | And a b => tests a ++ tests b
  | _ => []
  end.
Fixpoint split xs (s:facts) (k:facts -> verdict) : verdict :=
  match xs with
  | [] => k s
  | x::rest =>
      match s x with
      | Some (Info d Any b) => join (split rest (write s x (Info d Empty b)) k)
                                    (split rest (write s x (Info d Full b)) k)
      | _ => split rest s k
      end
  end.
(* [k] judges the work after the rule, once per path. *)
Fixpoint judge self lib g (st:state info) (k:state info -> verdict) : verdict :=
  match g with
  | Yes => k st | No => none
  | Tell e => let (s,es) := st in waking s (es ++ [e]) k
  | Or a b => let (s,es) := st in
      split (tests a ++ tests b) s (fun u =>
        plus (judge self lib a (u,es) k) (judge self lib b (u,es) k))
  | And a b => judge self lib a st (fun u => judge self lib b u k)
  | Use who args => asking self lib who args st k
  end.

Definition implies f g :=
  (if kindEq (sort f) (sort g) then true else false) &&
  match form g,form f with Any,_ | Empty,Empty | Full,Full => true | _,_ => false end &&
  match below g,below f with
  | None,_ => true | Some b,Some a => b <=? a | Some _,None => false end.
Definition delivers p (f:option info) :=
  match p,f with
  | In_ _,Some _ => true
  | Out g,Some f => implies f g
  | _,None => false
  end.
Definition finish m (st:state info) : verdict :=
  match snd st with
  | [] => if forallb (fun ip => delivers (snd ip) (fst st (fst ip)))
                     (combine (params (length (places m))) (places m))
          then one else None
  | _ => None
  end.
Definition keeps self lib g m :=
  match judge self lib g (starts m,[]) (finish m) with
  | Some r => inside r (rangeOf (gives m))
  | None => false
  end.

(* A known value where the promise has an output is a test. The same body
   runs with that value known, so the checker looks at the body again. *)
Fixpoint knowing ps : list (list place) :=
  match ps with
  | [] => [[]]
  | In_ k::rest => map (cons (In_ k)) (knowing rest)
  | Out f::rest => map (cons (Out f)) (knowing rest) ++ map (cons (In_ (sort f))) (knowing rest)
  end.
Definition testing e := match e with Iterates => Iterates | _ => Decides end.
Definition derived m := map (fun ps => Promise ps (measure m) (testing (gives m)))
                            (tl (knowing (places m))).
(* Keep the tests that hold together. Losing one can lose another. *)
Fixpoint prune fuel (ms:interface) lib g extra : interface :=
  match fuel with
  | 0 => []
  | S k => let good := filter (keeps (ms ++ extra) lib g) extra in
           if length good =? length extra then extra else prune k ms lib g good
  end.
Definition withTests lib d :=
  let extra := flat_map derived (promises d) in
  promises d ++ prune (S (length extra)) (promises d) lib (body d) extra.
Definition width (ms:interface) := match ms with [] => 0 | m::_ => length (places m) end.
(* Names and arities are checked even where no path leads. The proof of
   soundness doesn't need it. *)
Fixpoint wellScoped (self:interface) lib g :=
  match g with
  | And a b | Or a b => wellScoped self lib a && wellScoped self lib b
  | Use who ids => match select self lib who with
                   | None => false | Some ms => length ids =? width ms end
  | _ => true
  end.
Definition approve lib d : option interface :=
  let ms := withTests lib d in
  if negb (width ms =? 0) && wellScoped ms lib (body d) &&
     forallb (fun m => (length (places m) =? width ms) && keeps ms lib (body d) m) ms
  then Some ms else None.
(* Newest first. The interfaces include the tests that were found. *)
Fixpoint interfaces (ds:list relation) : option (list interface) :=
  match ds with
  | [] => Some []
  | d::rest => match interfaces rest with
               | None => None
               | Some lib => match approve lib d with
                             | Some ms => Some (ms::lib) | None => None end
               end
  end.
Definition approved ds := match interfaces ds with Some _ => true | None => false end.
Definition runs ds := request (map body ds).
Theorem declarations_erased ds es : map body ds = map body es -> runs ds = runs es.
Proof. unfold runs. now intros ->. Qed.
