// The primes up to n, each tested against the primes before it.
ints(xs: tuple)<decides> := for (x: xs) { int[x] };

pos(n: int)<decides> := { n > 0; n };

range(lo: int, hi: int)<iterates> := { lo <= hi; lo | range[lo + 1, hi] };

divides(d: pos, n: int)<decides> := { rest(n, d) = 0; d };
rest(n: int, d: pos): int := if (n < d) then { n } else { rest[n - d, d] };

primes(n: int): ints := {
  var found := ();
  for (k := range[2, n]) {
    if (p: found; p * p <= k; divides[p, k]) then { () } else { set found = found + (k,) }
  };
  found
};

primes(30)
