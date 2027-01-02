// Move money between two accounts; fails when it cannot be done.
pos(n: int)<decides> := { n > 0; n };
nat(n: int)<decides> := { n >= 0; n };
account := type{(owner: string, balance: nat)};

// Every owner has one account.
bank(as: tuple)<decides> := {
  for (a: as) { account[a] };
  for (i: int; a := as[i]; j: int; b := as[j]; i < j) { if (a[0] = b[0]) then { fail } else { a } };
  as
};

balance(b: bank, who: string)<decides>: nat := one { a := b[i: int]; a[0] = who; a[1] };

transfer(b: bank, from: string, to: string, amount: pos)<decides>: bank := {
  balance[b, from] >= amount;
  balance[b, to];
  if (from = to) then { fail } else { () };
  for (a: b) {
    (who: string, has: nat) = a;
    if (who = from) then { (who, has - amount) }
    else { if (who = to) then { (who, has + amount) } else { a } }
  }
};

accounts := (("ann", 100), ("bob", 20));
(transfer[accounts, "ann", "bob", 70], all { transfer[accounts, "bob", "ann", 70] })
