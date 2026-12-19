(* The old breaksItsPromise re-certifies the same declaration once per
   request. Share that computation. Keep the review's request list,
   concrete runs, checks and final statement exactly as written. *)
Definition withVerdict d verdict q :=
  match verdict with
  | Problem _ => true
  | Bounds _ _ =>
    match claimFor d (wayOf q) with
    | None => true
    | Some r => let n := sizeOfCall q in
       let t := runRecursive library d q in
       forallb (bound (wayOf q)) t &&
       inRange (atSize (minimum r) n) (upperAt r n) (length t)
    end
  end.
Definition cachedBreaks (c:recursive * hints) :=
  let verdict := certifyWith (snd c) library (fst c) in
  negb (forallb (withVerdict (fst c) verdict) requests).
Lemma cached_request h d q :
  keeps h d q = withVerdict d (certifyWith h library d) q.
Proof.
  unfold keeps,inferWith,boundsWith,withVerdict.
  destruct (certifyWith h library d), (claimFor d (wayOf q)); reflexivity.
Qed.
Lemma cached_reports cs : filter breaksItsPromise cs = filter cachedBreaks cs.
Proof.
  assert (A:forall c, breaksItsPromise c = cachedBreaks c).
  { intros [d h]. unfold breaksItsPromise,cachedBreaks; cbn [fst snd]. f_equal.
    induction requests as [|q qs IH]; [reflexivity|].
    cbn [forallb]. now rewrite cached_request,IH. }
  induction cs; [reflexivity|]. cbn [filter]. now rewrite A,IHcs.
Qed.
