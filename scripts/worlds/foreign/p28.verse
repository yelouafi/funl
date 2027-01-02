// Add two fractions, and give the answer in lowest terms.
pos(n: int)<decides> := { n > 0; n };
nat(n: int)<decides> := { n >= 0; n };
fraction := type{(:int, :pos)};

divide(a: nat, b: pos): type{(:nat, :nat)} :=
  if (a < b) then { (0, a) } else {
    (q: int, r: int) = divide[a, b + b];
    if (r >= b) then { (q + q + 1, r - b) } else { (q + q, r) }
  };
gcd(a: pos, b: nat): pos := if (b = 0) then { a } else { gcd[b, divide(a, b)[1]] };

addFractions(x: fraction, y: fraction): fraction := {
  top := x[0] * y[1] + y[0] * x[1];
  bottom := x[1] * y[1];
  size := if (top < 0) then { 0 - top } else { top };
  common := gcd(bottom, size);
  small := divide(size, common)[0];
  (if (top < 0) then { 0 - small } else { small }, divide(bottom, common)[0])
};

(addFractions((1, 6), (3, 10)), addFractions((1, 2), (-3, 4)), addFractions((1, 2), (-1, 2)))
