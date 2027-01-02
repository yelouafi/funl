(* One interpreter for values and for symbols.

   A program is run on values by [run] in Run.v. The checker runs the same
   [interp] on expressions that stand for unknown values. The interpreter
   only looks at which variables are known, at the order of answers and at
   how many there are, so it is written once for both. *)
From Coq Require Export List ZArith Lia Bool Arith.
Export ListNotations.

(* Whether programs have characters. Where they have none, no value is one, and nothing has to
   be asked about that. Everything here is proved for both. *)
Parameter letters : bool.
Definition letter := {code:Z | letters = true}.
Definition letter_eqb (c d:letter) := (proj1_sig c =? proj1_sig d)%Z.
Inductive val := Int (z:Z) | Tup (vs:list val) | Char (c:letter).

Inductive operator := Add | Sub | Mul.
(* A relation that a goal can use: the one that is running, an earlier one,
   and some that every relation brings along. [Listed f] has one answer, the
   tuple of all results of f. [Headed f] has only the first answer of f.
   [Everywhere n f] takes a tuple as argument n, and has one answer, that
   tuple, if f has an answer for each item of it in that place. *)
Inductive target := Self | Earlier (i:nat) | Listed (who:target) | Headed (who:target) | Everywhere (n:nat) (who:target).
(* Which answer of a call: the first one, or any of them. *)
Inductive index := First | Any (d:nat).
(* A symbolic value. [Res] is a place of an answer of a call. *)
Inductive exp :=
| Arg (k:nat) | Const (z:Z) | Letter (c:letter) | Tuple (es:list exp)
| Part (e i:exp) | Len (e:exp) | Size (e:exp)
| Join (a b:exp)                          (* the items of a, then those of b *)
| Rest (e:exp)                            (* the items of e but the first *)
| Op (o:operator) (a b:exp)
| Res (who:target) (args:list (option exp)) (j:index) (k:nat).
(* What a run on symbols may need to know. *)
Inductive query :=
| IsInt (e:exp) | IsChar (e:exp) | Le (a b:exp) | Eq (a b:exp)
(* Every item of e makes q true, or false. In q the item is [Arg 0], and
   what is [Arg k] outside is [Arg (S k)]. *)
| Each (e:exp) (q:query) (truth:bool)
| Has (who:target) (args:list (option exp)) (j:index)
(* A function used as a type accepts these arguments. Its number is how many
   relations come before it in the program. *)
| Is (kind:nat) (es:list exp).

(* Why a run on symbols stops, or a run on values gets stuck. *)
Inductive reason :=
| Waiting            (* an equation still waits, or a result is unknown *)
| NotAnInteger       (* arithmetic or a comparison on something else *)
| NotATuple          (* indexing an integer *)
| OuterUnknown       (* a condition would have to bind an outer variable *)
| WrongCount         (* a checked expression has the wrong number of answers *)
| NoDirection        (* no promise fits the known arguments of a call *)
| NotSmaller         (* a recursive call does not get a smaller measure *)
| ManyAnswers        (* a count is needed, and the callee gives any number *)
| BrokenEffect       (* the relation has the wrong number of answers *)
| BrokenRange        (* a result is outside the declared range or sizes *)
| BadName | TooDeep.
Inductive halt := Ask (q:query) | Refuse (r:reason).
Inductive out A := Good (a:A) | Halt (h:halt).
Arguments Good {A}. Arguments Halt {A}.
Definition bind {A B} (m:out A) (f:A -> out B) : out B :=
  match m with Good a => f a | Halt h => Halt h end.
Notation "'let*' x := m 'in' k" := (bind m (fun x => k)) (at level 200, x pattern, right associativity).
Definition stop {A} r : out A := Halt (Refuse r).
(* Run the rest once per answer, and list the answers in order. *)
Fixpoint each {A B} (f:A -> out (list B)) (xs:list A) : out (list B) :=
  match xs with
  | [] => Good []
  | x::rest => let* a := f x in let* b := each f rest in Good (a ++ b)
  end.

Inductive equation :=
| Same (x y:nat)                        (* x = y *)
| Lit (x:nat) (z:Z)                     (* x = z *)
| Spell (x:nat) (c:letter)              (* x = c *)
| Pack (x:nat) (items:list nat)         (* x = (a, b, ...) *)
| Arith (o:operator) (x y z:nat)        (* z = x + y; + also joins tuples *)
| AtMost (x y:nat)                      (* x <= y *)
| Below (x y:nat)                       (* x < y *)
| Number (x:nat)                        (* int[x] *)
| Lettered (x:nat)                      (* char[x] *)
| Item (x i y:nat)                      (* y = x[i] *)
| Tail (x y:nat).                       (* y = all { i: int; i > 0; x[i] } *)
(* The number m of a construct says where its own variables start. While
   its condition runs, an unknown variable below m cannot be bound. A [For]
   forgets its own variables after each round. *)
Inductive goal :=
| Yes | No | Tell (e:equation) | Or (a b:goal) | And (a b:goal)
| Use (who:target) (args:list nat)
| If (m:nat) (c a b:goal)                (* commits to the first success of c *)
| Once (may_fail:bool) (m:nat) (g:goal)  (* check<decides>, check<succeeds> *)
| All (m:nat) (g:goal) (item whole:nat)
| For (m:nat) (c b:goal) (item whole:nat).

(* What each variable is, if it is known. The proofs only use a frame as the
   function [at_slot]. It is a list as a chain of functions, one for each
   [write], took most of the time that it takes to approve a program. *)
Record frame X := Frame { held:list (option X) }.
Arguments Frame {X}. Arguments held {X}.
Definition at_slot {X} (s:frame X) i := nth i (held s) None.
Coercion at_slot : frame >-> Funclass.
Definition enter {X} (xs:list (option X)) : frame X := Frame xs.
Fixpoint put_at {X} i (x:option X) xs :=
  match i,xs with
  | 0,_ => x::tl xs
  | S i,_ => hd None xs::put_at i x (tl xs)
  end.
Definition write {X} (s:frame X) i x : frame X := Frame (put_at i (Some x) (held s)).
Definition known {X} (s:frame X) i := match s i with Some _ => true | None => false end.
Definition load {X} (s:frame X) ids := map s ids.
(* The first m variables of s, and the others of u. *)
Fixpoint first_of {X} m (xs ys:list (option X)) :=
  match m with 0 => ys | S m => hd None xs::first_of m (tl xs) (tl ys) end.
Definition over {X} m (s u:frame X) : frame X := Frame (first_of m (held s) (held u)).

Lemma nth_tl {A} (d:A) i xs : nth i (tl xs) d = nth (S i) xs d.
Proof. destruct xs; [destruct i|]; reflexivity. Qed.
Lemma write_at {X} (s:frame X) i x j : write s i x j = if i =? j then Some x else s j.
Proof.
  destruct s as [xs]; unfold write,at_slot; cbn [held]. revert xs j.
  induction i as [|i IH]; intros xs [|j]; cbn [put_at nth Nat.eqb]; auto.
  - apply nth_tl.
  - now destruct xs.
  - rewrite IH. now rewrite nth_tl.
Qed.
Lemma over_at {X} m (s u:frame X) i : over m s u i = if i <? m then s i else u i.
Proof.
  destruct s as [xs], u as [ys]; unfold over,at_slot; cbn [held]. revert xs ys i.
  induction m as [|m IH]; intros xs ys [|i]; cbn [first_of nth]; auto.
  - now destruct xs.
  - rewrite IH,!nth_tl. reflexivity.
Qed.

Section Interp.
Context {X:Type}.
(* [floor]: variables below it cannot be bound now. [deep]: inside a
   construct that counts answers. [tick]: calls made so far on this path. *)
Record state := St { slots:frame X; parked:list equation; floor:nat; deep:bool; tick:nat }.
Definition with_slots st s := St s (parked st) (floor st) (deep st) (tick st).

Definition free (s:frame X) fl i := known s i || (fl <=? i).
Definition ready (s:frame X) fl e :=
  match e with
  | Same x y => (known s x && free s fl y) || (known s y && free s fl x)
  | Lit x _ | Spell x _ => free s fl x
  | Pack x items => (known s x && forallb (free s fl) items)
                    || (forallb (known s) items && free s fl x)
  | Arith _ x y z => known s x && known s y && free s fl z
  | AtMost x y | Below x y => known s x && known s y
  | Number x | Lettered x => known s x
  | Item x i y => known s x && known s i && free s fl y
  | Tail x y => known s x && free s fl y
  end.
Fixpoint pick (s:frame X) fl es : option (equation * list equation) :=
  match es with
  | [] => None
  | e::rest => if ready s fl e then Some (e,rest)
               else match pick s fl rest with
                    | Some (a,others) => Some (a,e::others) | None => None end
  end.

Variable enact : equation -> frame X -> out (list (frame X)).
Variable call : bool -> nat -> target -> list (option X) -> out (list (list (option X))).
Variable tuple : list X -> X.
Variable set : frame X -> nat -> X -> out (list (frame X)).

(* Each round removes one equation, so their number is enough fuel. *)
Fixpoint settle fuel st : out (list state) :=
  match fuel with
  | 0 => Good [st]
  | S k => match pick (slots st) (floor st) (parked st) with
           | None => Good [st]
           | Some (e,rest) =>
               let* us := enact e (slots st) in
               each (fun u => settle k (St u rest (floor st) (deep st) (tick st))) us
           end
  end.
Definition wake st := settle (length (parked st)) st.

Fixpoint distinct (ids:list nat) :=
  match ids with
  | [] => true
  | i::rest => negb (existsb (Nat.eqb i) rest) && distinct rest
  end.
(* Unknown arguments must be free to receive a result, each once. *)
Definition callable (s:frame X) fl ids :=
  forallb (free s fl) ids && distinct (filter (fun i => negb (known s i)) ids).
Fixpoint save (s:frame X) ids (r:list (option X)) : frame X :=
  match ids,r with
  | i::is, Some v::vs => save (if known s i then s else write s i v) is vs
  | _::is, None::vs => save s is vs
  | _,_ => s
  end.
Definition ask who args st : out (list state) :=
  if callable (slots st) (floor st) args then
    let* rows := call (deep st) (tick st) who (load (slots st) args) in
    each (fun r => wake (St (save (slots st) args r) (parked st) (floor st) (deep st) (S (tick st)))) rows
  else stop OuterUnknown.

(* A condition starts with nothing waiting and must end that way. *)
Definition inner m st := St (slots st) [] (Nat.max m (floor st)) true (tick st).
Definition settled st := match parked st with [] => true | _ => false end.
Definition collect (st:state) whole (items:list X) : out (list state) :=
  if free (slots st) (floor st) whole then
    let* us := set (slots st) whole (tuple items) in each (fun u => wake (with_slots st u)) us
  else stop OuterUnknown.
Fixpoint values item (sts:list state) : out (list X) :=
  match sts with
  | [] => Good []
  | u::rest => match settled u, slots u item with
               | true,Some v => let* vs := values item rest in Good (v::vs)
               | _,_ => stop Waiting
               end
  end.
(* One round per answer of the condition. A round may bind outer variables
   and may have several answers. *)
Fixpoint rounds (body:state -> out (list state)) m item whole (cs:list state) (done:list X) st
  : out (list state) :=
  match cs with
  | [] => collect st whole (rev done)
  | c::rest =>
      let* us := body (with_slots st (over m (slots st) (slots c))) in
      each (fun u => match settled u, slots u item with
                     | true,Some v => rounds body m item whole rest (v::done)
                         (St (over m (slots u) (slots st)) [] (floor u) (deep u) (tick u))
                     | _,_ => stop Waiting
                     end) us
  end.

Fixpoint interp g st : out (list state) :=
  match g with
  | Yes => Good [st] | No => Good []
  | Tell e => wake (St (slots st) (parked st ++ [e]) (floor st) (deep st) (tick st))
  | Or a b => let* x := interp a st in let* y := interp b st in Good (x ++ y)
  | And a b => let* us := interp a st in each (interp b) us
  | Use who args => ask who args st
  | If m c a b =>
      let* us := interp c (inner m st) in
      match us with
      | [] => interp b st
      | u::_ => if settled u then interp a (with_slots st (slots u)) else stop Waiting
      end
  | Once may_fail m g =>
      let* us := interp g (inner m st) in
      match us with
      | [] => if may_fail then Good [] else stop WrongCount
      | [u] => if settled u then Good [with_slots st (slots u)] else stop Waiting
      | _ => stop WrongCount
      end
  | All m g item whole =>
      let* us := interp g (inner m st) in let* vs := values item us in collect st whole vs
  | For m c b item whole =>
      if settled st then
        let* us := interp c (inner m st) in
        if forallb settled us then rounds (interp b) m item whole us [] st else stop Waiting
      else stop Waiting
  end.

Definition row := list (option X).
Definition start xs d := St (enter xs) [] 0 d 0.
(* The answer of a call: its first n variables, all known, nothing waiting. *)
Definition leave n st : out row :=
  if settled st && forallb (known (slots st)) (seq 0 n)
  then Good (load (slots st) (seq 0 n)) else stop Waiting.
Definition invoke g d (xs:row) : out (list row) :=
  let* us := interp g (start xs d) in each (fun u => let* r := leave (length xs) u in Good [r]) us.
End Interp.
Arguments state : clear implicits.
Arguments row : clear implicits.
