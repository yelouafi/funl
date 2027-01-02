// Greatest common divisor by Euclid's method, with subtraction.
pos(n: int)<decides> := { n > 0; n };

gcd(a: pos, b: pos): pos :=
  if (a = b) then { a }
  else { if (a > b) then { gcd[a - b, b] } else { gcd[a, b - a] } };

reduce(top: pos, bottom: pos): type{(:pos, :pos)} := {
  g := gcd(top, bottom);
  (quotient(top, g), quotient(bottom, g))
};

// How often d goes into n, a multiple of d.
quotient(n: pos, d: pos): int := if (n <= d) then { 1 } else { 1 + quotient[n - d, d] };

(gcd(84, 36), reduce(84, 36))
