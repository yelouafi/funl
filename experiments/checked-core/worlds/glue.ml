(* Text in, text out: the one part of the compiled checker that isn't proved.
   Terms are written (Constructor argument ...), lists [item ...], and an
   absent value is written as "none". *)
open Worlds

type term = Word of string | Node of term list | Items of term list
exception Bad of string

let parse text =
  let at = ref 0 and size = String.length text in
  let rec skip () = if !at < size && text.[!at] = ' ' then (incr at; skip ()) in
  let rec until close found =
    skip ();
    if !at >= size then raise (Bad "end of text")
    else if text.[!at] = close then (incr at; List.rev found)
    else let next = term () in until close (next :: found)
  and term () =
    skip ();
    match text.[!at] with
    | '(' -> incr at; Node (until ')' [])
    | '[' -> incr at; Items (until ']' [])
    | _ ->
      let start = !at in
      while !at < size && not (String.contains " ()[]" text.[!at]) do incr at done;
      if !at = start then raise (Bad "a word") else Word (String.sub text start (!at - start)) in
  let result = term () in
  skip (); if !at < size then raise (Bad "text after the end") else result

(* Integers are written in binary, sign first, so any size works. *)
let z = function
  | Word "0" -> Numbers.zero
  | Word w when String.length w > 1 && (w.[0] = '+' || w.[0] = '-') && w.[1] = '1' ->
    String.iteri (fun i digit -> if i > 0 && digit <> '0' && digit <> '1' then raise (Bad w)) w;
    Numbers.of_digits (w.[0] = '-') (String.sub w 1 (String.length w - 1))
  | _ -> raise (Bad "an integer")
let show_z = Numbers.show_z
let nat = function
  | Word w -> let n = int_of_string w in
    if n < 0 || n > 100000 then raise (Bad w) else Numbers.of_int n
  | _ -> raise (Bad "a number")
let show_nat n = string_of_int (Numbers.to_int n)
let list f = function Items xs -> List.map f xs | _ -> raise (Bad "a list")
let option f = function Word "none" -> None | x -> Some (f x)
let bool = function Word "true" -> true | Word "false" -> false | _ -> raise (Bad "true or false")
let show_list f xs = "[" ^ String.concat " " (List.map f xs) ^ "]"
let show_option f = function None -> "none" | Some x -> f x
let show_bool b = if b then "true" else "false"

(* A character is its number in Unicode. In Coq there is none where programs have no characters. *)
let letter code = if Letters.are_there then z code else raise (Bad "a program without characters")
let rec value = function
  | Items xs -> Tup (List.map value xs) | Node [Word "letter"; c] -> Char (letter c) | x -> Int (z x)
let rec show_value = function
  | Int n -> show_z n | Char c -> "(letter " ^ show_z c ^ ")" | Tup vs -> show_list show_value vs
let operator = function Word "+" -> Add | Word "-" -> Sub | Word "*" -> Mul | _ -> raise (Bad "an operator")
let show_operator = function Add -> "+" | Sub -> "-" | Mul -> "*"
let rec target = function
  | Word "self" -> Self
  | Node [Word "listed"; who] -> Listed (target who)
  | Node [Word "headed"; who] -> Headed (target who)
  | Node [Word "everywhere"; n; who] -> Everywhere (nat n, target who)
  | x -> Earlier (nat x)
let rec show_target = function
  | Self -> "self" | Earlier i -> show_nat i
  | Listed who -> "(listed " ^ show_target who ^ ")"
  | Headed who -> "(headed " ^ show_target who ^ ")"
  | Everywhere (n, who) -> "(everywhere " ^ show_nat n ^ " " ^ show_target who ^ ")"
let which = function Word "first" -> First | d -> Any (nat d)
let rec exp = function
  | Node [Word "arg"; k] -> Arg (nat k)
  | Node [Word "const"; n] -> Const (z n)
  | Node [Word "letter"; c] -> Letter (letter c)
  | Node [Word "part"; e; i] -> Part (exp e, exp i)
  | Node [Word "len"; e] -> Len (exp e)
  | Node [Word "size"; e] -> Size (exp e)
  | Node [Word "join"; a; b] -> Join (exp a, exp b)
  | Node [Word "rest"; e] -> Rest (exp e)
  | Node [Word "op"; o; a; b] -> Op (operator o, exp a, exp b)
  | Node [Word "res"; who; args; j; k] -> Res (target who, list (option exp) args, which j, nat k)
  | Items es -> Tuple (List.map exp es)
  | _ -> raise (Bad "an expression")
let rec show_exp = function
  | Arg k -> "(arg " ^ show_nat k ^ ")"
  | Const n -> "(const " ^ show_z n ^ ")"
  | Letter c -> "(letter " ^ show_z c ^ ")"
  | Tuple es -> show_list show_exp es
  | Part (e, i) -> "(part " ^ show_exp e ^ " " ^ show_exp i ^ ")"
  | Len e -> "(len " ^ show_exp e ^ ")"
  | Size e -> "(size " ^ show_exp e ^ ")"
  | Join (a, b) -> "(join " ^ show_exp a ^ " " ^ show_exp b ^ ")"
  | Rest e -> "(rest " ^ show_exp e ^ ")"
  | Op (o, a, b) -> "(op " ^ show_operator o ^ " " ^ show_exp a ^ " " ^ show_exp b ^ ")"
  | Res (who, args, j, k) -> "(res " ^ show_call who args j ^ " " ^ show_nat k ^ ")"
and show_call who args j =
  show_target who ^ " " ^ show_list (show_option show_exp) args ^ " "
  ^ (match j with First -> "first" | Any d -> show_nat d)
let rec query = function
  | Node [Word "int"; e] -> IsInt (exp e)
  | Node [Word "char"; e] -> IsChar (exp e)
  | Node [Word "le"; a; b] -> Le (exp a, exp b)
  | Node [Word "eq"; a; b] -> Eq0 (exp a, exp b)
  | Node [Word "each"; e; q; truth] -> Each (exp e, query q, bool truth)
  | Node [Word "is"; t; es] -> Is (nat t, list exp es)
  | Node [Word "has"; who; args; j] -> Has (target who, list (option exp) args, which j)
  | _ -> raise (Bad "a fact")
let claim = function Node [q; truth] -> (query q, bool truth) | _ -> raise (Bad "a fact")
let rec show_query = function
  | IsInt e -> "(int " ^ show_exp e ^ ")"
  | IsChar e -> "(char " ^ show_exp e ^ ")"
  | Le (a, b) -> "(le " ^ show_exp a ^ " " ^ show_exp b ^ ")"
  | Eq0 (a, b) -> "(eq " ^ show_exp a ^ " " ^ show_exp b ^ ")"
  | Each (e, q, truth) -> "(each " ^ show_exp e ^ " " ^ show_query q ^ " " ^ show_bool truth ^ ")"
  | Has (who, args, j) -> "(has " ^ show_call who args j ^ ")"
  | Is (t, es) -> "(is " ^ show_nat t ^ " " ^ show_list show_exp es ^ ")"
let show_claim (q, truth) = "(" ^ show_query q ^ " " ^ show_bool truth ^ ")"

let equation = function
  | Node [Word "same"; x; y] -> Same (nat x, nat y)
  | Node [Word "lit"; x; n] -> Lit (nat x, z n)
  | Node [Word "spell"; x; c] -> Spell (nat x, letter c)
  | Node [Word "pack"; x; xs] -> Pack (nat x, list nat xs)
  | Node [Word "arith"; o; x; y; r] -> Arith (operator o, nat x, nat y, nat r)
  | Node [Word "atmost"; x; y] -> AtMost (nat x, nat y)
  | Node [Word "below"; x; y] -> Below (nat x, nat y)
  | Node [Word "number"; x] -> Number (nat x)
  | Node [Word "lettered"; x] -> Lettered (nat x)
  | Node [Word "item"; x; i; y] -> Item (nat x, nat i, nat y)
  | Node [Word "tail"; x; y] -> Tail (nat x, nat y)
  | _ -> raise (Bad "an equation")
let rec goal = function
  | Word "yes" -> Yes
  | Word "no" -> No
  | Node [Word "or"; a; b] -> Or (goal a, goal b)
  | Node [Word "and"; a; b] -> And (goal a, goal b)
  | Node [Word "use"; who; args] -> Use (target who, list nat args)
  | Node [Word "if"; m; c; a; b] -> If (nat m, goal c, goal a, goal b)
  | Node [Word "once"; f; m; g] -> Once (bool f, nat m, goal g)
  | Node [Word "all"; m; g; item; whole] -> All (nat m, goal g, nat item, nat whole)
  | Node [Word "for"; m; c; b; item; whole] -> For (nat m, goal c, goal b, nat item, nat whole)
  | x -> Tell (equation x)
let effect = function
  | Word "succeeds" -> Succeeds | Word "decides" -> Decides | Word "iterates" -> Iterates
  | Word "never" -> Never | _ -> raise (Bad "an effect")
let promise = function
  | Node [inputs; needs; eff; gives; measure] ->
    { inputs = list bool inputs; needs = list claim needs; eff = effect eff;
      gives = list claim gives; measure = list exp measure }
  | _ -> raise (Bad "a promise")
let relation = function
  | Node [ps; g; is_type; depth; calls_depth] ->
    { promises = list promise ps; body = goal g; is_type = bool is_type; depth = nat depth;
      calls_depth = nat calls_depth }
  | _ -> raise (Bad "a relation")

(* Where a run is refused in a world: the way to the first step that is to
   blame, counting the parts of each goal from 0. Only messages rely on this.
   The steps before it are run without what follows; [No] keeps a run that gets
   to the end from being judged. Where a part has to give one answer, the step
   to blame is the one after which there is none, or too many. The whole body is
   such a part if the relation has to give one answer; a choice in it is then
   blamed as a whole. *)
let locate library r p world why =
  let is_whole = why = BrokenEffect in
  let why = if is_whole then WrongCount else why in
  let whole goal = if is_whole then Once (p.eff = Decides, nat (Word "0"), goal) else goal in
  let refused goal =
    match explore library r.promises p.measure
            (fun w -> match judge library r.promises (And (goal, No)) p w with
              | Good _ -> Good w | Halt halt -> Halt halt)
            (nat (Word "1000")) mostSplits [] world with
    | Open (_, found) -> found = why
    | Closed _ -> false in
  let rec find around goal way =
    let into n around part = find around part (n :: way) in
    match goal with
    | And (a, b) ->
      if refused (around a) then into 0 around a else into 1 (fun x -> around (And (a, x))) b
    | Or _ when is_whole -> way
    | Or (a, b) ->
      if refused (around a) then into 0 around a
      else if refused (around b) then into 1 around b else way
    | If (m, c, a, b) ->
      let condition x = around (If (m, x, Yes, Yes)) in
      if refused (condition c) then into 0 condition c
      else if refused (around (If (m, c, a, Yes))) then into 1 (fun x -> around (If (m, c, x, Yes))) a
      else into 2 (fun x -> around (If (m, c, Yes, x))) b
    | Once (f, m, g) ->
      let alone x = around (If (m, x, Yes, Yes)) in
      into 0 (if refused (alone g) then alone else fun x -> around (Once (f, m, x))) g
    | All (m, g, item, whole) ->
      let alone x = around (If (m, x, Yes, Yes)) in
      if refused (alone g) then into 0 alone g else way
    | For (m, c, g, item, whole) ->
      let condition x = around (If (m, x, Yes, Yes)) in
      if refused (condition c) then into 0 condition c
      else into 1 (fun x -> around (For (m, c, x, item, whole))) g
    | _ -> way in
  if refused (whole r.body) then Some (List.rev (find whole r.body [])) else None

let show_reason = function
  | Waiting -> "Waiting" | NotAnInteger -> "NotAnInteger" | NotATuple -> "NotATuple"
  | OuterUnknown -> "OuterUnknown" | WrongCount -> "WrongCount" | NoDirection -> "NoDirection"
  | NotSmaller -> "NotSmaller" | ManyAnswers -> "ManyAnswers" | BrokenEffect -> "BrokenEffect"
  | BrokenRange -> "BrokenRange" | BadName -> "BadName" | TooDeep -> "TooDeep"

let answer text =
  match parse text with
  (* Which claims hold after a run, or at the calls of a relation. *)
  | Node [Word "after"; library; r; p; claims] ->
    show_list show_bool
      (true_after (list relation library) (relation r) (promise p) (list claim claims))
  | Node [Word "at"; library; r; p; who; claims] ->
    show_list show_bool
      (true_at (list relation library) (relation r) (promise p) (target who) (list claim claims))
  (* Does the relation keep this promise, given what the others promise? *)
  | Node [Word "check"; library; r; p] ->
    (match complaint (list relation library) (relation r) (promise p) with
     | None -> "ok"
     | Some (world, why) -> "(" ^ show_reason why ^ " " ^ show_list show_claim world ^ ")")
  | Node [Word "where"; library; r; p; world; why] ->
    let library = library_of (list relation library) in
    let why = List.find (fun each -> Word (show_reason each) = why)
      [Waiting; NotAnInteger; NotATuple; OuterUnknown; WrongCount; NoDirection; NotSmaller; ManyAnswers;
       BrokenEffect] in
    show_option (show_list string_of_int)
      (locate library (relation r) (promise p) (list claim world) why)
  | Node [Word "approve"; r; rest] -> show_bool (approve_next (relation r) (list relation rest))
  | Node [Word "run"; budget; code; args] ->
    (match run (nat budget) (list goal code) (list (option value) args) with
     | Good rows -> show_list (show_list (show_option show_value)) rows
     | Halt (Refuse why) -> show_reason why
     | Halt (Ask _) -> "Ask")
  | _ -> raise (Bad "a request")

let () = Js_of_ocaml.Js.export "answer" (Js_of_ocaml.Js.wrap_callback (fun text ->
  Js_of_ocaml.Js.string (try answer (Js_of_ocaml.Js.to_string text) with
    | Bad what -> "error: expected " ^ what
    | Clock.Over -> "error: out of time"
    | Fast.Too_large -> "error: a number is too large"
    | Stack_overflow -> "error: stack overflow")));
  Js_of_ocaml.Js.export "stopWhen" (Js_of_ocaml.Js.wrap_callback (fun is_over ->
    Clock.is_over := fun () -> Js_of_ocaml.Js.to_bool (Js_of_ocaml.Js.Unsafe.fun_call is_over [||])))
