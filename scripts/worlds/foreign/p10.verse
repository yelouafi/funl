// Show an amount of cents as dollars, with commas: $1,234,567.05
nat(n: int)<decides> := { n >= 0; n };
pair := type{(:nat, :nat)};

divide(a: nat, b: nat)<decides>: pair := {
  b > 0;
  if (a < b) then { (0, a) } else {
    (q: int, r: int) = divide[a, b + b];
    if (r >= b) then { (q + q + 1, r - b) } else { (q + q, r) }
  }
};
// The last `width` digits of n.
digits(n: nat, width: nat): string :=
  if (width = 0) then { "" } else {
    (q: int, r: int) = divide[n, 10];
    digits[q, width - 1] + ("0123456789"[r],)
  };
commas(n: nat): string :=
  if (n < 1000) then {
    digits(n, if (n < 10) then { 1 } else { if (n < 100) then { 2 } else { 3 } })
  } else {
    (q: int, r: int) = divide[n, 1000];
    commas[q] + "," + digits(r, 3)
  };

dollars(cents: nat): string := {
  (whole: int, part: int) = divide[cents, 100];
  "$" + commas(whole) + "." + digits(part, 2)
};

(dollars(123456705), dollars(99), dollars(120000))
