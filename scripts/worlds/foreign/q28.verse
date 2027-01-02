// A drinks machine: put coins in, press a button, get the drink and the rest.
coin := type{5 | 10 | 20 | 50};
action(a: any)<decides> := one { coin[a] | string[a] };
actions(xs: tuple)<decides> := for (x: xs) { action[x] };
drinks := (("water", 30), ("cola", 55));

vend(xs: actions): tuple := {
  var credit := 0;
  var served := ();
  for (x: xs) {
    if (coin[x]) then { set credit = credit + x }
    else {
      if (d: drinks; d[0] = x; d[1] <= credit)
        then { set credit = credit - d[1]; set served = served + (x,) }
        else { () }
    }
  };
  (served, credit)
};

vend(20, "water", 20, "water", 50, "tea", "cola")
