// Amounts in cents, one for each person: (first, (second, (..., ()))).
nat(n: any)<decides> := { int[n]; n >= 0; n };
positive(n: any)<decides> := { int[n]; n > 0; n };
ints(xs: any)<decides> := if (xs = ()) then { xs } else {
  exists h, r { xs = (h, r); int[h]; ints[r]; xs } };
nats(xs: ints)<decides> := if (xs = ()) then { xs } else { nat[xs[0]]; nats[xs[1]]; xs };
sum(xs: ints): int := if (xs = ()) then { 0 } else { xs[0] + sum(xs[1]) };
count(xs: ints): nat := if (xs = ()) then { 0 } else { 1 + count(xs[1]) };

// What all have paid together.
all_of(paid: any) := ((t: nat)<decides> => { nats[paid]; t = sum(paid); t });
total(paid: nats): all_of(paid) := if (paid = ()) then { 0 } else { paid[0] + total(paid[1]) };

// Person who (from 0) pays: what all have paid is that much more.
more(amount: any, paid: any) := ((r: nats)<decides> => { nat[amount]; nats[paid];
  sum(r) = sum(paid) + amount; count(r) = count(paid); r });
pay(who: nat, amount: nat, paid: nats where (who < count(paid))): more(amount, paid) :=
  if (who = 0) then { (paid[0] + amount, paid[1]) } else { (paid[0], pay(who - 1, amount, paid[1])) };

// Every share is low or low + 1.
close(low: int, xs: ints)<decides> := { if (xs = ()) then { 0 } else {
  low <= xs[0]; xs[0] <= low + 1; close[low, xs[1]] }; xs };
// (low, shares): n shares that add up to the total, and differ by a cent at most.
fair(total: any, n: any) := ((r: any)<decides> => { nat[total]; positive[n];
  exists low, xs { r = (low, xs); nat[low]; nats[xs]; close[low, xs]; sum(xs) = total; count(xs) = n }; r });
// n shares of 0 or 1 that add up to k.
ones(k: any, n: any) := ((r: nats)<decides> => { nat[k]; nat[n];
  sum(r) = k; count(r) = n; close[0, r]; r });
first_pay(k: nat, n: nat where (k <= n)): ones(k, n) :=
  if (n = 0) then { () } else { if (k = 0) then { (0, first_pay(0, n - 1)) } else {
    (1, first_pay(k - 1, n - 1)) } };
// One more for each. If the shares were close to low, they are close to low + 1 now.
raised(low: any, xs: any) := ((r: nats)<decides> => { int[low]; nats[xs];
  sum(r) = sum(xs) + count(xs); count(r) = count(xs);
  if (close[low, xs]) then { close[low + 1, r] } else { 1 }; r });
one_more(low: int, xs: nats): raised(low, xs) :=
  if (xs = ()) then { () } else { (xs[0] + 1, one_more(low, xs[1])) };
split(total: nat, n: positive): fair(total, n) :=
  if (total < n) then { (0, first_pay(total, n)) } else {
    s := split(total - n, n); (s[0] + 1, one_more(s[0], s[1])) };

// What each gets back (or owes, if below 0) is what they paid less their share. It adds up to 0.
even(paid: any) := ((r: ints)<decides> => { nats[paid]; sum(r) = 0; count(r) = count(paid); r });
minus(xs: any, ys: any) := ((r: ints)<decides> => { ints[xs]; ints[ys];
  sum(r) = sum(xs) - sum(ys); count(r) = count(xs); r });
less(xs: ints, ys: ints where (count(xs) = count(ys))): minus(xs, ys) :=
  if (xs = ()) then { () } else { (xs[0] - ys[0], less(xs[1], ys[1])) };
settle(paid: nats where (count(paid) > 0)): even(paid) :=
  less(paid, split(total(paid), count(paid))[1]);
0
