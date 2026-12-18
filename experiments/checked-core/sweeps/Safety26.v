
(* Appended to the pool from REVIEW-26 by Review26.sh. Share certification
   across all test requests for a candidate. The test still compares the
   same inferred bounds with the uninstrumented trace, including faults. *)
Definition cached (check:result) d q :=
  match check with
  | Problem e => Problem e
  | _ => match claimFor d (wayOf q) with
         | None => Problem MissingMode
         | Some r => boundsFor r (sizeOfCall q) end
  end.
Lemma same_inference d q :
  cached (certifyRecursive lib d) d q = inferRecursive lib d q.
Proof. reflexivity. Qed.
Definition wrongWith check d w :=
  existsb (fun q => match cached check d q with
    | Problem _ => true
    | Bounds l u => let t := runRecursive lib d q in
        negb (forallb (valid w) t && inRange l u (length t))
    end) (requests w).
Definition wrong (c:recursive * way) :=
  let '(d,w) := c in wrongWith (certifyRecursive lib d) d w.
Definition accepted := filter (fun c => ok (certifyRecursive lib (fst c))) candidates.
Example no_accepted_recursive_relation_breaks_its_promise :
  let cs := accepted in
  (N.of_nat (length (certified baseRules)), N.of_nat (length (certified headRules)),
   N.of_nat (length candidates), N.of_nat (length cs),
   N.of_nat (length (filter wrong cs)))
  = (20,22,71280,5044,0)%N.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions no_accepted_recursive_relation_breaks_its_promise.
