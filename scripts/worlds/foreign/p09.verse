// Read a whole number from text, with an optional minus sign; fails otherwise.
digit(c: char)<decides>: int := { "0123456789"[i: int] = c; i };
rest(s: string): string := for (s[i: int] = (c: char); i > 0) { c };

readNat(s: string)<decides>: int := {
  s[0];
  var n := 0;
  for (c: s) { set n = n * 10 + digit[c] };
  n
};

readInt(s: string)<decides>: int :=
  if (s[0] = '-') then {
    0 - readNat[rest(s)]
  } else {
    readNat[s]
  };

for (s: ("42", "-17", "", "-", "3x", "007"); n := readInt[s]) { (s, n) }
