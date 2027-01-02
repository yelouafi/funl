// Income tax by brackets: each rate applies to the part inside its bracket.
nat(n: int)<decides> := { n >= 0; n };

// (from, percent), highest bracket first; the result is in cents.
brackets := ((50000, 40), (20000, 25), (10000, 10), (0, 0));

tax(income: nat): nat := {
  var left := income;
  var cents := 0;
  for (b: brackets; left > b[0]) {
    (start: int, percent: int) = b;
    set cents = cents + (left - start) * percent;
    set left = start
  };
  cents
};

(tax(8000), tax(25000), tax(60000))
