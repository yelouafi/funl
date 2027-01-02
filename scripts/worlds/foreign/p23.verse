// Roman numerals, by taking off the largest value that fits.
romanNumber(n: int)<decides> := { 0 < n < 4000; n };
symbols := (
  (1000, "M"), (900, "CM"), (500, "D"), (400, "CD"), (100, "C"), (90, "XC"),
  (50, "L"), (40, "XL"), (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")
);

roman(n: romanNumber): string :=
  if ((value: int, symbol: string) = symbols[i: int]; value <= n) then {
    symbol + if (n = value) then { "" } else { roman[n - value] }
  } else {
    ""
  };

for (n: (1994, 2024, 4, 3999)) { roman(n) }
