// A bank statement: each movement with the balance after it; an overdraft is refused.
nat(n: int)<decides> := { n >= 0; n };
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
entry := type{(:int, :string, :nat)};

statement(opening: nat, movements: array[int]): array[entry] := {
  var balance := opening;
  for (amount: movements) {
    if (next := nat[balance + amount]) then {
      set balance = next;
      (amount, "ok", next)
    } else {
      (amount, "refused", balance)
    }
  }
};

statement(100, (50, -30, -200, -120, 10))
