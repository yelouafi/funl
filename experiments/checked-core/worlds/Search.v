(* Which guesses hold, for scripts/worlds to propose promises.

   Nothing is proved about this file and nothing relies on it: a promise is
   checked by [complaint] in the end, whatever is found here. A body is
   explored once, and all guesses are tried in the worlds that this finds. *)
Require Import Check.

Section Search.
Variables (library:list (list promise)) (r:relation) (p:promise).
Notation own := (promises r).
Definition run_in w := invoke (enact_sym w) (call_sym w library own (measure p)) Tuple (set_sym w)
  (body r) (counting p) (arguments 0 (inputs p)).

(* What happens in a run: it ends, or comes to a call. *)
Inductive event := Ended (w:world) (rows:list (row exp)) | Called (w:world) (who:target) (args:row exp).
Fixpoint events fuel w : list event :=
  if absurd w then [] else
  match run_in w with
  | Good rows => [Ended w rows]
  | Halt (Refuse _) => []
  | Halt (Ask q) =>
      match fuel with
      | 0 => []
      | S k =>
          match q with Has who args _ => [Called w who args] | _ => [] end ++
          events k ((q,true)::consequences w library own (measure p) q ++ w) ++
          if impossible w library own (measure p) q then [] else events k ((q,false)::w)
      end
  end.
Definition follows w args (f:claim) :=
  match explore library own (measure p) (fun u =>
    let* ok := holds_here u (subst_query (at_places (filled args)) (fst f),snd f) in
    if ok then Good tt else stop BrokenRange) 12 w with None => true | Some _ => false end.

(* Which claims are true of every answer. *)
Definition true_after (claims:world) : list bool :=
  let found := events 40 (needs p) in
  map (fun f => forallb (fun e => match e with
    | Ended w rows => forallb (fun args => follows w args f) rows | Called _ _ _ => true end) found) claims.

Fixpoint base who := match who with Listed f | Headed f => base f | _ => who end.
(* Which claims are true at every call of a relation, if there is one. *)
Definition true_at who (claims:world) : list bool :=
  let calls := flat_map (fun e => match e with
    | Called w f args => if target_eqb (base f) who then [(w,args)] else [] | Ended _ _ => [] end) (events 40 (needs p)) in
  match calls with
  | [] => map (fun _ => false) claims
  | _ => map (fun f => forallb (fun c => follows (fst c) (snd c) f) calls) claims
  end.
End Search.
