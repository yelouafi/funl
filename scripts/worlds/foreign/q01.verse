// Which coins to hand back, biggest first.
nat(n: int)<decides> := { n >= 0; n };
coins := (50, 20, 10, 5, 2, 1);

change(amount: nat): tuple :=
  if (c: coins; c <= amount)
    then { (c,) + change[amount - c] }
    else { () };

change(88)
