// How many days a month has.
month(m: int)<decides> := { 1 <= m <= 12; m };
pos(n: int)<decides> := { n > 0; n };
nat(n: int)<decides> := { n >= 0; n };

// n modulo k: take off the largest doubling of k first.
mod(n: nat, k: pos): nat :=
  if (n < k) then { n } else {
    r := mod[n, k + k];
    if (r >= k) then { r - k } else { r }
  };

leap(year: pos)<decides> :=
  if (mod(year, 100) = 0) then { mod(year, 400) = 0 } else { mod(year, 4) = 0 };

daysInMonth(year: pos, m: month): int :=
  if (m = 2) then {
    if (leap[year]) then { 29 } else { 28 }
  } else {
    if (m = (4 | 6 | 9 | 11)) then { 30 } else { 31 }
  };

(daysInMonth(2024, 2), daysInMonth(1900, 2), daysInMonth(2000, 2), daysInMonth(2023, 9), daysInMonth(2023, 12))
