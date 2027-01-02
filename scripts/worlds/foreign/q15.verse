// The fizzbuzz lines from 1 to n.
fizzbuzz(n: int): tuple := {
  var three := 0;
  var five := 0;
  for (i := range[1, n]) {
    set three = if (three = 2) then { 0 } else { three + 1 };
    set five = if (five = 4) then { 0 } else { five + 1 };
    word := if (three = 0) then { "fizz" } else { "" } + if (five = 0) then { "buzz" } else { "" };
    if (word = "") then { i } else { word }
  }
};

range(lo: int, hi: int)<iterates> := { lo <= hi; lo | range[lo + 1, hi] };

fizzbuzz(15)
