// Write a whole number in decimal.
nat(n: int)<decides> := { n >= 0; n };
pos(n: int)<decides> := { n > 0; n };

// Quotient and remainder.
div(n: nat, d: pos): type{(:int, :int)} :=
  if (n < d) then { (0, n) } else {
    (q: int, r: int) = div[n, d + d];
    if (r >= d) then { (q + q + 1, r - d) } else { (q + q, r) }
  };

show(n: int): string :=
  if (n < 0) then { "-" + show[0 - n] }
  else {
    (rest: int, last: int) = div(n, 10);
    digit := ("0123456789"[last],);
    if (rest = 0) then { digit } else { show[rest] + digit }
  };

(show(0), show(90210), show(-45))
