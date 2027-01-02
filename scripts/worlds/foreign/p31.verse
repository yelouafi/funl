// A clock time some minutes later (or earlier), around midnight.
hour(h: int)<decides> := { 0 <= h < 24; h };
minute(m: int)<decides> := { 0 <= m < 60; m };
time := type{(:hour, :minute)};

addMinutes(t: time, minutes: int): time := {
  (h: int, m: int) = t;
  total := m + minutes;
  if (total < 0) then {
    addMinutes[(if (h = 0) then { 23 } else { h - 1 }, m), minutes + 60]
  } else {
    if (total >= 60) then {
      addMinutes[(if (h = 23) then { 0 } else { h + 1 }, m), minutes - 60]
    } else {
      (h, total)
    }
  }
};

(addMinutes((9, 50), 25), addMinutes((23, 30), 45), addMinutes((0, 10), -20), addMinutes((12, 0), 1440))
