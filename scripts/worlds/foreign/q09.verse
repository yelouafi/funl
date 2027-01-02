// Read a whole number, with an optional minus sign.
digit(c: char)<decides>: int := { d: int; "0123456789"[d] = c; d };

parse_digits(s: string)<decides>: int := {
  s[0];
  var n := 0;
  for (c: s) { set n = n * 10 + digit[c] };
  n
};

parse_int(s: string)<decides>: int :=
  if (s[0] = '-')
    then { 0 - parse_digits[for (i: int; c := s[i]; i > 0) { c }] }
    else { parse_digits[s] };

(parse_int["1204"], parse_int["-37"], if (n := parse_int["12a"]) then { n } else { "no number" })
