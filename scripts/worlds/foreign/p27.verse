// Give change with as few coins as possible; only the coins used are listed.
nat(n: int)<decides> := { n >= 0; n };
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
pile := type{(:int, :int)};
coins := (200, 100, 50, 20, 10, 5, 2, 1);

// How many coins of one value fit, and what is left then.
fit(amount: nat, coin: int, count: nat): pile :=
  if (amount < coin) then { (count, amount) } else { fit[amount - coin, coin, count + 1] };

change(amount: nat): array[pile] := {
  var left := amount;
  piles := for (coin: coins) {
    (count: int, remains: int) = fit(left, coin, 0);
    set left = remains;
    (count, coin)
  };
  for (p: piles; p[0] > 0) { p }
};

change(289)
