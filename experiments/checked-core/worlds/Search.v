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
Definition asked w := match run_in w with
  | Good _ => None
  | Halt (Ask q) => Some q
  | Halt (Refuse why) =>
      match unfold_types rest own (measure p) w (of_types (depth r) w) (stop why) with
      | Halt (Ask q) => Some q | _ => None end
  end.
Fixpoint events fuel splits learnt w : list event :=
  match run_in (learnt ++ w) with
  | Good rows => [Ended learnt w rows]
  | Halt _ =>
      match asked (learnt ++ w) with None => [] | Some q =>
      match fuel,splits with
      | S k,S n =>
          let called := match q with Has who args _ => [Called learnt w who args] | _ => [] end in
          match decide w q with
          | Some b => called ++ (if tells_length (q,b) then events k splits learnt ((q,b)::w)
                                 else events k splits ((q,b)::learnt) w)
          | None =>
              let enter u := if absurd u then [] else events k n learnt u in
              let all := learnt ++ w in
              called ++ enter ((q,true)::consequences all library own (measure p) q ++ w) ++
              if impossible all library own (measure p) q then [] else enter ((q,false)::w)
          end
      | _,_ => []
      end end
  end.
Definition found := if absurd (needs p) then [] else events 1000 mostSplits [] (needs p).
Definition follows learnt w args (f:claim) :=
  match explore library own (measure p) (with_types rest own (measure p) (depth r) (fun u =>
    let* ok := holds_here u (subst_query (at_places (filled args)) (fst f),snd f) in
    if ok then Good tt else stop BrokenRange)) 200 12 learnt w with None => true | Some _ => false end.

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
