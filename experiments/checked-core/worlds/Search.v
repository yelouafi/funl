(* Which guesses hold, for scripts/worlds to propose promises.

   Nothing is proved about this file and nothing relies on it: a promise is
   checked by [complaint] in the end, whatever is found here. A body is
   explored once, and all guesses are tried in the worlds that this finds. *)
Require Import Check.

Section Search.
Variables (rest:list relation) (r:relation) (p:promise).
Notation library := (library_of rest).
Notation own := (promises r).
Definition run_in w := invoke (enact_sym w) (call_sym w library own (measure p)) Tuple (set_sym w)
  (body r) (counting p) (arguments 0 (inputs p)).

(* What happens in a run: it ends, or comes to a call. The facts of a world
   and what was learnt from them are kept apart, as in [explore]. *)
Inductive event := Ended (learnt w:world) (rows:list (row exp)) | Called (learnt w:world) (who:target) (args:row exp).
(* What to ask next where a run stops, if unfolding a type may help. *)
Definition asked w why := match why with
  | Ask q => Some q
  | Refuse why =>
      match look_closer rest own (measure p) (depth r) (calls_depth r) w why with
      | Halt (Ask q) => Some q | _ => None end
  end.
(* So many worlds are looked at. The most that any example needs is 154, and
   without a limit types with many cases can make it thousands. *)
Definition mostWorlds := 1000.
(* What happens, and how many more worlds may be looked at. *)
Fixpoint events fuel splits learnt w more : list event * nat :=
  match more with 0 => ([],0) | S more =>
  match run_in (next_world (learnt ++ w)) with
  | Good rows => ([Ended learnt w rows],more)
  | Halt why =>
      match asked (learnt ++ w) why with None => ([],more) | Some q =>
      match fuel,splits with
      | S k,S n =>
          let called := match q with Has who args _ => [Called learnt w who args] | _ => [] end in
          let '(after,more) := match decide w q with
          | Some b => if tells_length (q,b) then events k splits learnt ((q,b)::w) more
                      else events k splits ((q,b)::learnt) w more
          | None =>
              let q := first_to_know (learnt ++ w) q in
              let enter u more := if absurd u then ([],more) else events k n learnt u more in
              let all := learnt ++ w in
              let '(yes,more) := enter ((q,true)::consequences all library own (measure p) q ++ w) more in
              let '(no,more) := if impossible all library own (measure p) q then ([],more)
                                else enter ((q,false)::w) more in
              (yes ++ no,more)
          end in
          (called ++ after,more)
      | _,_ => ([],more)
      end end
  end end.
Definition found := if absurd (needs p) then [] else fst (events 1000 mostSplits [] (needs p) mostWorlds).
Definition follows learnt w args (f:claim) :=
  match explore library own (measure p) (with_types rest own (measure p) (depth r) (calls_depth r) (fun u =>
    let* ok := holds_here u (subst_query (at_places (filled args)) (fst f),snd f) in
    if ok then Good tt else stop BrokenRange)) 200 12 learnt w with Closed _ => true | Open _ _ => false end.

(* Which claims are true of every answer. *)
Definition true_after (claims:world) : list bool :=
  let found := found in
  map (fun f => forallb (fun e => match e with
    | Ended learnt w rows => forallb (fun args => follows learnt w args f) rows
    | Called _ _ _ _ => true end) found) claims.

Fixpoint base who := match who with Listed f | Headed f | Everywhere _ f => base f | _ => who end.
(* Which claims are true at every call of a relation, if there is one. *)
Definition true_at who (claims:world) : list bool :=
  let calls := flat_map (fun e => match e with
    | Called learnt w f args => if target_eqb (base f) who then [(learnt,w,args)] else []
    | Ended _ _ _ => [] end) found in
  match calls with
  | [] => map (fun _ => false) claims
  | _ => map (fun f => forallb (fun c => let '(learnt,w,args) := c in follows learnt w args f) calls) claims
  end.
End Search.
