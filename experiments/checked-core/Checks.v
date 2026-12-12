(* Regression examples for the static judgments and both reviews. *)
Require Import Core Erasure Termination Productivity.
From Coq Require Import List Arith Lia.
Import ListNotations.

Definition oneNumber := (Number, single).

(* The RHS runs once per alternative, and uses of the binder share the
   chosen value. In contrast, two independent choices yield four answers. *)
Definition doubles :=
  LetIn (Or (Lit (Num 1)) (Lit (Num 2))) (Then (Var 0) (AddVar 0)).
Example doubles_total : total Any (Number, B 2 (Some 2)) doubles = true.
Proof. reflexivity. Qed.
Example doubles_trace x : run 1 doubles x = Give (Num 2) (ret (Num 4)).
Proof. reflexivity. Qed.

Definition nestedLocals :=
  LetIn Input (LetIn (Lit (Num 3)) (Then (Var 1) (AddVar 0))).
Example locals_total : total Number oneNumber nestedLocals = true.
Proof. reflexivity. Qed.
Example locals_trace n : run 1 nestedLocals (Num n) = ret (Num (n + 3)).
Proof. reflexivity. Qed.
Example unbound_rejected : accepts Number oneNumber (Var 0) = false.
Proof. reflexivity. Qed.
Example binding_does_not_escape :
  accepts Number oneNumber (Then (LetIn Input Input) (Var 0)) = false.
Proof. reflexivity. Qed.
Example wrong_operand : accepts Tuple oneNumber (LetIn Input (Then (Lit (Num 1)) (AddVar 0))) = false.
Proof. reflexivity. Qed.

(* sum(0) = 0, sum(n+1) = sum(n) + (n+1).
   The outer binder survives a recursive call that has its own locals. *)
Definition sumTo :=
  LetIn Input (Cases oneNumber (Lit (Num 0)) (Then Self (AddVar 0))).
Example sum_total : total Number oneNumber sumTo = true.
Proof. reflexivity. Qed.
Fixpoint triangular n :=
  match n with 0 => 0 | S m => triangular m + S m end.
Lemma sum_all n : run (S n) sumTo (Num n) = ret (Num (triangular n)).
Proof.
  induction n; [reflexivity|].
  change (append (bind (run (S n) sumTo (Num n))
    (evalIn (run (S n) sumTo) [Num (S n)] (AddVar 0))) Done =
    ret (Num (triangular (S n)))).
  rewrite IHn. reflexivity.
Qed.

(* The variable preserves the predecessor even though Inc changes the
   current input. Calling on the incremented input instead loops. *)
Definition throughLocal :=
  Cases oneNumber (Lit (Num 0)) (LetIn Input (Then Inc (Then (Var 0) Self))).
Example through_local_total : total Number oneNumber throughLocal = true.
Proof. reflexivity. Qed.
Definition reset := Cases oneNumber (Lit (Num 0)) (Then Inc Self).
Example reset_safe : accepts Number oneNumber reset = true.
Proof. reflexivity. Qed.
Example reset_rejected : productive Number oneNumber reset = false.
Proof. reflexivity. Qed.
Lemma reset_cut n : run n reset (Num 1) = Cut.
Proof.
  induction n; [reflexivity|].
  change (append (run n reset (Num 1)) Done = Cut). rewrite IHn. reflexivity.
Qed.
Example original_not_smaller :
  total Number oneNumber
    (LetIn Input (Cases oneNumber (Lit (Num 0)) (Then (Var 0) Self))) = false.
Proof. reflexivity. Qed.

(* Numeric inputs, tuple outputs. Recursion under All can terminate. *)
Definition nested :=
  Cases (Tuple,single) (Lit (Tup [7])) (All (Then Self Each)).
Example nested_total : total Number (Tuple,single) nested = true.
Proof. reflexivity. Qed.
Lemma nested_done n : run (S n) nested (Num n) = ret (Tup [7]).
Proof.
  induction n; [reflexivity|].
  change (collect (bind (run (S n) nested (Num n)) (eval (run (S n) nested) Each)) =
          ret (Tup [7])).
  rewrite IHn. reflexivity.
Qed.

(* Produce the input now, then continue on its successor. *)
Definition fromHere := Or Input (Then Inc Self).
Example from_productive : productive Number (Number,many) fromHere = true.
Proof. reflexivity. Qed.
Example from_not_total : total Number (Number,many) fromHere = false.
Proof. reflexivity. Qed.
Example from_prefix : run 3 fromHere (Num 4) =
  Give (Num 4) (Give (Num 5) (Give (Num 6) Cut)).
Proof. reflexivity. Qed.
Lemma from_never_exhausts n x : ~ complete (run n fromHere (Num x)).
Proof.
  revert x. induction n; intro x; [simpl; auto|].
  change (~ complete (append (run n fromHere (Num (S x))) Done)).
  specialize (IHn (S x)). revert IHn. generalize (run n fromHere (Num (S x))).
  intros s. induction s; simpl; intuition.
Qed.
Example left_loop : productive Number (Number,many) (Or Self Input) = false.
Proof. reflexivity. Qed.
Example bare_loop : productive Number oneNumber Self = false.
Proof. reflexivity. Qed.
Example consumed_answer : productive Number oneNumber (Then Input Self) = false.
Proof. reflexivity. Qed.
Example finite_guard : productive Number oneNumber (One (Or Input Self)) = true.
Proof. reflexivity. Qed.
Example finite_guard_ends x : exists n, complete (run n (One (Or Input Self)) (Num x)).
Proof. exact (bounded_productive_ends Number Number 1 1 _ finite_guard (Num x) I). Qed.

(* The strict erasure example. Removing a check can turn perpetual Cut
   into a completed answer. The checked version fails the progress test. *)
Definition delayed := One (AssertOne (Or Input (Then Self (Fail Number)))).
Example delayed_ok : accepts Number oneNumber delayed = true.
Proof. reflexivity. Qed.
Example delayed_blocked : productive Number oneNumber delayed = false.
Proof. reflexivity. Qed.
Lemma delayed_cut n x : run n delayed x = Cut.
Proof.
  revert x. induction n; intro x; [reflexivity|].
  change (first (check (Give x (bind (run n delayed x) (fun _ => Done)))) = Cut).
  rewrite IHn. reflexivity.
Qed.
Lemma erased_done n x : run (S n) (erase delayed) x = ret x.
Proof. reflexivity. Qed.

(* Count precision and consistency. *)
Example invalid_cases :
  accepts Number oneNumber (Cases (Number,B 2 (Some 1)) Self Self) = false.
Proof. reflexivity. Qed.
Example one_zero : accepts Any (Number,zero) (One (Fail Number)) = true.
Proof. reflexivity. Qed.
Example no_inputs : accepts Number oneNumber
  (AssertOne (Or Input (Then (Fail Tuple) Each))) = true.
Proof. reflexivity. Qed.
Example no_outputs : accepts Tuple (Number,zero) (Then Each (Fail Number)) = true.
Proof. reflexivity. Qed.
Example discarded_guard :
  productive Number (Number,zero) (Then (Or Input Self) (Fail Number)) = false.
Proof. reflexivity. Qed.
Example discarded_guard_safe :
  accepts Number (Number,zero) (Then (Or Input Self) (Fail Number)) = true.
Proof. reflexivity. Qed.
Example checked_local :
  total Number oneNumber (LetIn (AssertOne FilterNum) (Var 0)) = true.
Proof. reflexivity. Qed.
Example erased_local n x : x < n ->
  run n (LetIn (AssertOne FilterNum) (Var 0)) (Num x) =
  run n (erase (LetIn (AssertOne FilterNum) (Var 0))) (Num x).
Proof. intro N. exact (total_erasure _ _ _ checked_local (Num x) n I N). Qed.

(* REVIEW-2: the two progress tests can miss a productive definition.
   From x, descend to zero. Each output then takes two more unfoldings. *)
Definition NM := (Number,many).
Definition mixed := Or (Cases NM (Fail Number) Self) (Or Input (Then Inc Self)).
Example mixed_rejected : productive Number NM mixed = false.
Proof. reflexivity. Qed.
Fixpoint zeros k := match k with 0 => Cut | S m => Give (Num 0) (zeros m) end.

Lemma zeros_stop k t : append (zeros k) t = zeros k.
Proof. induction k; simpl; congruence. Qed.

Lemma descend x n k :
  run n mixed (Num 0) = zeros k ->
  run (x+n) mixed (Num x) = zeros k.
Proof.
  intro H. induction x; [exact H|].
  change (append (run (x+n) mixed (Num x))
    (Give (Num (S x)) (append (run (x+n) mixed (Num (S (S x)))) Done)) = zeros k).
  rewrite IHx. apply zeros_stop.
Qed.

Theorem mixed_exact x k : run (x + 2*k) mixed (Num x) = zeros k.
Proof.
  apply descend. induction k; [reflexivity|].
  replace (2 * S k) with (S (1 + 2*k)) by lia.
  change (Give (Num 0) (append (run (1+2*k) mixed (Num 1)) Done) = Give (Num 0) (zeros k)).
  rewrite (descend 1 _ _ IHk), zeros_stop. reflexivity.
Qed.

Theorem mixed_productive x k : exists n, k <= size (run n mixed (Num x)).
Proof.
  exists (x + 2*k). rewrite mixed_exact. induction k; simpl; lia.
Qed.

(* Every recursive call either follows an output or takes a predecessor.
   On 1 the smaller call's answers are consumed and discarded. *)
Definition trap := Cases NM (Or Input (Then Inc Self)) (Then Self (Fail Number)).
Example trap_safe : accepts Number NM trap = true.
Proof. reflexivity. Qed.
Example trap_rejected : productive Number NM trap = false.
Proof. reflexivity. Qed.
Lemma trap_pair n : run n trap (Num 1) = Cut /\
  (run n trap (Num 0) = Cut \/ run n trap (Num 0) = Give (Num 0) Cut).
Proof.
  induction n as [|n [H [F|F]]]; [split; [reflexivity|left; reflexivity]| |];
  change (bind (run n trap (Num 0)) (fun _ => Done) = Cut /\
     (Give (Num 0) (append (run n trap (Num 1)) Done) = Cut \/
      Give (Num 0) (append (run n trap (Num 1)) Done) = Give (Num 0) Cut));
  rewrite F,H; split; auto.
Qed.
Lemma trap_not_productive : ~ exists n, complete (run n trap (Num 1)) \/ 1 <= size (run n trap (Num 1)).
Proof. intros [n H]. rewrite (proj1 (trap_pair n)) in H. simpl in H. intuition lia. Qed.

Example tuple_stream : productive Tuple (Tuple,many) (Or Input Self) = true.
Proof. reflexivity. Qed.

Lemma sum_above n m : S n <= m -> run m sumTo (Num n) = ret (Num (triangular n)).
Proof.
  intro H. pose proof (more_fuel_le sumTo (S n) m (Num n) H) as E.
  rewrite sum_all in E. symmetry. apply complete_final; [exact I|exact E].
Qed.
Print Assumptions mixed_exact.
Print Assumptions trap_not_productive.
