// Letter grade for a test score, with a plus for the top of each band.
percent(n: int)<decides> := { 0 <= n <= 100; n };

grade(score: percent): string := {
  bands := ((90, "A"), (80, "B"), (70, "C"), (60, "D"), (0, "F"));
  if (b: bands; score >= b[0])
    then {
      plus := if (b[0] > 0; score >= b[0] + 7) then { "+" } else { "" };
      b[1] + plus
    }
    else { "?" }
};

for (s: (100, 91, 88, 70, 59, 0)) { grade(s) }
