// A traffic light with a button for pedestrians.
light := type{"red" | "green" | "yellow"};
event := type{"tick" | "button"};
events(es: tuple)<decides> := for (e: es) { event[e] };

next(l: light, e: event): light := one {
  (l = "green"; e = "button"; "yellow") |
  (e = "button"; l) |
  (l = "red"; "green") |
  (l = "green"; "yellow") |
  "red"
};

run_light(start: light, es: events): light := {
  var now := start;
  for (e: es) { set now = next(now, e) };
  now
};

run_light("red", ("tick", "button", "button", "tick", "tick"))
