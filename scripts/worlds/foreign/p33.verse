// Drive a robot over a grid: F goes ahead, L and R turn it.
nat(n: int)<decides> := { n >= 0; n };
facing(d: int)<decides> := { 0 <= d <= 3; d };
robot := type{(:int, :int, :facing)};
ahead := ((0, 1), (1, 0), (0, -1), (-1, 0));

drive(start: robot, program: string): robot := {
  var x := start[0];
  var y := start[1];
  var d := start[2];
  for (c: program) {
    if (c = 'L') then { set d = if (d = 0) then { 3 } else { d - 1 } } else {
      if (c = 'R') then { set d = if (d = 3) then { 0 } else { d + 1 } } else {
        if (c = 'F') then { set x = x + ahead[d][0]; set y = y + ahead[d][1] } else { () }
      }
    }
  };
  (x, y, d)
};

drive((0, 0, 0), "FFRFFFRFLF")
