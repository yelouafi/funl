// A turnstile: coins unlock it, a push goes through and locks it.
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
state := type{"locked" | "open" | "broken"};
event := type{"coin" | "push" | "kick"};

moves := (
  ("locked", "coin", "open"),
  ("open", "push", "locked"),
  ("locked", "kick", "broken"),
  ("open", "kick", "broken")
);

// A pair that is not in the table changes nothing.
step(now: state, what: event): state :=
  if ((now, what, next: string) = moves[i: int]) then { next } else { now };

runTurnstile(start: state, events: array[event]): array[state] := {
  var now := start;
  for (e: events) {
    set now = step(now, e);
    now
  }
};

runTurnstile("locked", ("push", "coin", "coin", "push", "kick", "coin"))
