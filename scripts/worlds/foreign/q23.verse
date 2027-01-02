// Drop the tags that came before, keeping the first of each.
strings(xs: tuple)<decides> := for (x: xs) { string[x] };

contains(xs: strings, s: string)<decides> := one { s = xs[i: int]; s };

unique(tags: strings): strings := {
  var seen := ();
  for (t: tags) {
    if (contains[seen, t]) then { () } else { set seen = seen + (t,) }
  };
  seen
};

unique("red", "blue", "red", "green", "blue")
