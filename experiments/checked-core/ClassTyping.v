(* The current judgment. An internal input, local or table index is a
   single disjoint atom. A public claim must hold on every matching row. *)
Require Import Core Classes.
From Coq Require Import List.
Import ListNotations.

Definition nonempty := B 1 None.
Definition sumAtom x y :=
  match x,y with Zero,Zero => Zero | _,_ => Pos end.
Definition assigns := Forall2 matches.

Section Rules.
Variable q : spec.
Inductive Derive : list atom -> atom -> expr -> table -> effect -> Prop :=
  | DForget G x e k : Derive G x e k Unproved
  | DSub G x e k p r : Derive G x e k p -> precise p r -> Derive G x e k r
  | DInput G x (k : table) : Derive G x Input k (k x)
  | DLit G x v (k : table) : Derive G x (Lit v) k (k (classify v))
  | DFail G x t k : Derive G x (Fail t) k Silent
  | DKeep G x (k : table) : matches Number x -> Derive G x FilterNum k (k x)
  | DDrop G x k : matches Tuple x -> Derive G x FilterNum k Silent
  | DInc G x (k : table) : matches Number x -> Derive G x Inc k (k Pos)
  | DEmpty G k : Derive G Empty Each k Silent
  | DEach G k : Derive G Cons Each k (scale nonempty (over (Group Number) k))
  | DOr G x a b k p r :
      Derive G x a k p -> Derive G x b k r ->
      Derive G x (Or a b) k (together p r)
  | DThen G x a b k h p :
      Derive G x a h p -> (forall y, Derive G y b k (h y)) ->
      Derive G x (Then a b) k p
  | DOne G x a k p : Derive G x a emit p ->
      Derive G x (One a) k (feed (once p) k)
  | DAll G x a k p : Derive G x a emit p ->
      Derive G x (All a) k (feed (gather p) k)
  | DAssert G x a k p : Derive G x a emit p ->
      Derive G x (AssertOne a) k (feed (ensure p) k)
  | DZero G tag z s k p : Derive G Zero z k p ->
      Derive G Zero (Cases tag z s) k p
  | DPos G tag z s k p : (forall y, matches Number y -> Derive G y s k p) ->
      Derive G Pos (Cases tag z s) k p
  | DSelf G x k : matches Number x -> Derive G x Self k (feed (reply q) k)
  | DVar G x i y (k : table) : nth_error G i = Some y -> Derive G x (Var i) k (k y)
  | DAdd G x i y (k : table) :
      nth_error G i = Some y -> matches Number x -> matches Number y ->
      Derive G x (AddVar i) k (k (sumAtom x y))
  | DLet G x a b k h p :
      Derive G x a h p -> (forall y, Derive (y::G) x b k (h y)) ->
      Derive G x (LetIn a b) k p
  | DNil G tag z s k p : Derive G Empty z k p ->
      Derive G Empty (TupleCases tag z s) k p
  | DCons G tag z s k p :
      (forall h y, matches Number h -> matches Tuple y -> Derive (h::G) y s k p) ->
      Derive G Cons (TupleCases tag z s) k p
  | DPrepend G x i y (k : table) :
      nth_error G i = Some y -> matches Tuple x -> matches Number y ->
      Derive G x (ConsVar i) k (k Cons).

Definition Typed G x e claim :=
  forall D a, assigns G D -> matches x a -> Derive D a e emit (claimOf claim).
End Rules.
