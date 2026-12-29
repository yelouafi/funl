(* Running a program on values. *)
Require Export Core.

Fixpoint val_eqb (v w:val) : bool :=
  match v,w with
  | Int a,Int b => (a =? b)%Z
  | Tup xs,Tup ys => (fix go xs ys := match xs,ys with
                      | [],[] => true | x::xs,y::ys => val_eqb x y && go xs ys | _,_ => false end) xs ys
  | _,_ => false
  end.
Definition set_val (s:frame val) i v : out (list (frame val)) :=
  match s i with
  | None => Good [write s i v]
  | Some w => Good (if val_eqb w v then [s] else [])
  end.
Fixpoint set_all {X} (set:frame X -> nat -> X -> out (list (frame X))) (s:frame X) ids vs :=
  match ids,vs with
  | i::is,v::vs => let* us := set s i v in each (fun u => set_all set u is vs) us
  | _,_ => Good [s]
  end.
Definition compute o a b :=
  match o with Add => (a+b)%Z | Sub => (a-b)%Z | Mul => (a*b)%Z end.
Fixpoint present {X} (xs:list (option X)) : option (list X) :=
  match xs with
  | [] => Some []
  | Some x::rest => option_map (cons x) (present rest)
  | None::_ => None
  end.
Definition enact_val e (s:frame val) : out (list (frame val)) :=
  match e with
  | Same x y => match s x,s y with
                | Some v,_ => set_val s y v | _,Some v => set_val s x v | _,_ => stop Waiting end
  | Lit x z => set_val s x (Int z)
  | Pack x items =>
      match s x with
      | Some (Tup vs) => if length vs =? length items then set_all set_val s items vs else Good []
      | Some (Int _) => Good []
      | None => match present (load s items) with
                | Some vs => set_val s x (Tup vs) | None => stop Waiting end
      end
  | Arith o x y z =>
      match s x,s y with
      | Some (Int a),Some (Int b) => set_val s z (Int (compute o a b))
      | Some (Tup vs),Some (Tup us) => match o with Add => set_val s z (Tup (vs ++ us)) | _ => stop NotAnInteger end
      | _,_ => stop NotAnInteger end
  | AtMost x y =>
      match s x,s y with
      | Some (Int a),Some (Int b) => Good (if (a <=? b)%Z then [s] else []) | _,_ => stop NotAnInteger end
  | Below x y =>
      match s x,s y with
      | Some (Int a),Some (Int b) => Good (if (a <? b)%Z then [s] else []) | _,_ => stop NotAnInteger end
  | Number x => match s x with
                | Some (Int _) => Good [s] | Some (Tup _) => Good [] | None => stop Waiting end
  | Item x i y =>
      match s x,s i with
      | Some (Tup vs),Some (Int z) =>
          if (0 <=? z)%Z && (z <? Z.of_nat (length vs))%Z
          then set_val s y (nth (Z.to_nat z) vs (Int 0)) else Good []
      | Some (Tup _),Some (Tup _) => Good []
      | Some (Int _),_ => stop NotATuple
      | _,_ => stop Waiting
      end
  end.

Definition proc := row val -> out (list (row val)).
Definition missing : proc := fun _ => stop BadName.
Definition reach (self:proc) (lib:list proc) who : proc :=
  match who with Self => self | Earlier i => nth i lib missing end.
Definition exact (calls:target -> proc) (d:bool) (t:nat) who := calls who.
Definition solve calls := interp enact_val (exact calls) Tup set_val.
(* Programs list the newest definition first, and [Earlier 0] is the one
   just before. One budget bounds the depth of all calls. *)
Fixpoint run n (code:list goal) : proc :=
  match n with
  | 0 => fun _ => stop TooDeep
  | S k => match code with
           | [] => missing
           | g::rest => fun xs => invoke enact_val
               (exact (fun who => match who with
                  | Self => run k code | Earlier i => run k (skipn i rest) end)) Tup set_val g false xs
           end
  end.
