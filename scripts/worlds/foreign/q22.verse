// The smallest and the largest number of a list that is not empty.
int_list(xs: tuple)<decides> := { for (x: xs) { int[x] }; xs };

extremes(xs: int_list)<decides>: type{(:int, :int)} := {
  var low := xs[0];
  var high := xs[0];
  for (x: xs) {
    if (x < low) then { set low = x } else { () };
    if (x > high) then { set high = x } else { () }
  };
  (low, high)
};

(extremes[(4, -2, 9, 0)], extremes[(7,)], all { extremes[()] })
