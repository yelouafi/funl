// Drive a robot over a floor of given size; it stops at walls.
pos(n: int)<decides> := { n > 0; n };
move := type{'U' | 'D' | 'L' | 'R'};
moves(s: string)<decides> := for (c: s) { move[c] };
step := (('U', 0, -1), ('D', 0, 1), ('L', -1, 0), ('R', 1, 0));

drive(width: pos, height: pos, path: moves): type{(:int, :int)} := {
  var x := 0;
  var y := 0;
  for (c: path) {
    if (s: step; s[0] = c; 0 <= x + s[1] < width; 0 <= y + s[2] < height)
      then { set x = x + s[1]; set y = y + s[2] }
      else { () }
  };
  (x, y)
};

drive(4, 3, "RRDLLLDDDR")
