// Take items out of the stock; fails when there are not enough, or no such item.
nat(n: int)<decides> := { n >= 0; n };
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
item := type{(:string, :nat)};

withdraw(stock: array[item], name: string, amount: nat)<decides>: array[item] := {
  place := one { stock[i: int] = (name, _); i };
  for (stock[i: int] = (here: string, count: int)) {
    if (i = place) then {
      count >= amount;
      (here, count - amount)
    } else {
      (here, count)
    }
  }
};

shelf := (("bolt", 40), ("nut", 12), ("washer", 0));
(withdraw[shelf, "nut", 5] | withdraw[shelf, "nut", 13] | withdraw[shelf, "gear", 1])
