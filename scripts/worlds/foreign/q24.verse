// Run-length encoding of a text, and back.
pos(n: int)<decides> := { n > 0; n };
run := type{(:char, :pos)};
runs(rs: tuple)<decides> := for (r: rs) { run[r] };

pack(text: string): runs := {
  var out := ();
  var last := ();
  for (c: text) {
    if (last[0] = c)
      then { set last = (c, last[1] + 1) }
      else {
        if (last[0]) then { set out = out + (last,) } else { () };
        set last = (c, 1)
      }
  };
  if (last[0]) then { out + (last,) } else { out }
};

repeat(c: char, n: int): string := if (n <= 0) then { "" } else { (c,) + repeat[c, n - 1] };

unpack(rs: runs): string := {
  var out := "";
  for (r: rs) { set out = out + repeat(r[0], r[1]) };
  out
};

packed := pack("aaabccd");
(packed, unpack(packed))
