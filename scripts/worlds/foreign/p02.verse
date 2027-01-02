// Fizz buzz up to n, as a list of strings and numbers.
upTo(lo: int, hi: int)<iterates> := (lo <= hi; lo | upTo[lo + 1, hi]);

fizzBuzz(n: int): tuple := {
  var threes := 0;
  var fives := 0;
  for (i := upTo[1, n]) {
    set threes = if (threes = 2) then { 0 } else { threes + 1 };
    set fives = if (fives = 4) then { 0 } else { fives + 1 };
    if (threes = 0, fives = 0) then { "fizzbuzz" } else {
      if (threes = 0) then { "fizz" } else {
        if (fives = 0) then { "buzz" } else { i }
      }
    }
  }
};

fizzBuzz(16)
