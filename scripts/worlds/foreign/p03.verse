// Lowest, highest and mean (rounded down) of some scores; fails on no scores.
nat(n: int)<decides> := { n >= 0; n };
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
summary := type{(:nat, :nat, :nat)};

quotient(a: nat, b: int, guess: nat): nat :=
  if ((guess + 1) * b > a) then { guess } else { quotient[a, b, guess + 1] };

summarize(scores: array[nat])<decides>: summary := {
  var low := scores[0];
  var high := low;
  var sum := 0;
  var count := 0;
  for (s: scores) {
    if (s < low) then { set low = s } else { () };
    if (s > high) then { set high = s } else { () };
    set sum = sum + s;
    set count = count + 1
  };
  (low, high, quotient[sum, count, 0])
};

summarize[72, 95, 58, 80]
