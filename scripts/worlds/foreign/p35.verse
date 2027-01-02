// A bar chart in text, with the labels padded to one width.
nat(n: int)<decides> := { n >= 0; n };
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
bar := type{(:string, :nat)};

size(xs: tuple): nat := { var n := 0; for (:xs) { set n = n + 1 }; n };
repeat(c: char, n: int): string := if (n <= 0) then { "" } else { (c,) + repeat[c, n - 1] };

barChart(bars: array[bar]): array[string] := {
  var width := 0;
  for (b: bars; n := size(b[0]); n > width) { set width = n };
  for ((label: string, count: int) = bars[i: int]) {
    label + repeat(' ', width - size(label)) + " | " + repeat('#', count)
  }
};

barChart(("mon", 3), ("tues", 5), ("wed", 0))
