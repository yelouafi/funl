// The day after a date, with dates checked against the calendar.
nat(n: int)<decides> := { n >= 0; n };
mod(n: nat, k: nat)<decides>: nat := {
  k > 0;
  if (n < k) then { n } else { r := mod[n, k + k]; if (r >= k) then { r - k } else { r } }
};
february(y: nat): int :=
  one { (mod[y, 400] = 0; 29) | (mod[y, 100] = 0; 28) | (mod[y, 4] = 0; 29) | 28 };
lastDay(y: nat, m: int)<decides>: int :=
  (31, february(y), 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)[m - 1];
date(y: nat, m: int, d: int)<decides> := { 1 <= d <= lastDay[y, m]; (y, m, d) };

nextDay(today: date): date := {
  (y: int, m: int, d: int) = today;
  if (d < lastDay[y, m]) then { (y, m, d + 1) } else {
    if (m < 12) then { (y, m + 1, 1) } else { (y + 1, 1, 1) }
  }
};

(nextDay(2024, 2, 28), nextDay(2023, 2, 28), nextDay(2023, 12, 31), nextDay(2023, 4, 30))
