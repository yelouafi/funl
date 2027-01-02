// The day after a date. Leap years are left out: 29 February is no date here.
month_days := (31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31);
date(y: int, m: int, d: int)<decides> := { 1 <= d; d <= month_days[m - 1]; (y, m, d) };

tomorrow(today: date): date := {
  (y: int, m: int, d: int) = today;
  if (d < month_days[m - 1]) then { (y, m, d + 1) }
  else {
    if (m = 12) then { (y + 1, 1, 1) } else { (y, m + 1, 1) }
  }
};

(tomorrow(2023, 2, 28), tomorrow(2023, 12, 31), tomorrow(2023, 7, 4))
