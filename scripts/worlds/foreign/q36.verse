// Add up expenses by category, in the order the categories first appear.
expense := type{(category: string, amount: int)};
expenses(es: tuple)<decides> := for (e: es) { expense[e] };

add_to(totals: expenses, e: expense): expenses :=
  if (i: int; totals[i][0] = e[0])
    then {
      for (j: int; t := totals[j]) { if (j = i) then { (t[0], t[1] + e[1]) } else { t } }
    }
    else { totals + (e,) };

by_category(es: expenses): expenses := {
  var totals := ();
  for (e: es) { set totals = add_to(totals, e) };
  totals
};

by_category(("food", 12), ("rent", 800), ("food", 30), ("fun", 25), ("rent", -50))
