// Days in a month, leap years included.
month(m: int)<decides> := { 1 <= m <= 12; m };
year(y: int)<decides> := { y >= 1; y };


// The remainder of n divided by d.
mod(n: year, d: year): int :=
  if (n < d) then { n } else {
    r := mod[n, d + d];
    if (r >= d) then { r - d } else { r }
  };

leap(y: year)<decides> := {
  mod(y, 4) = 0;
  if (mod(y, 100) = 0) then { mod(y, 400) = 0 } else { 0 };
  y
};

days_in_month(y: year, m: month): int := {
  days := (31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31);
  if (m = 2; leap[y]) then { 29 } else { days[m - 1] }
};

(days_in_month(2024, 2), days_in_month(1900, 2), days_in_month(2000, 2), days_in_month(2023, 9))
