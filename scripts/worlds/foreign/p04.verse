// The letter grade for a percentage.
percent(n: int)<decides> := { 0 <= n <= 100; n };
grades := ((90, 'A'), (80, 'B'), (70, 'C'), (60, 'D'));

letterGrade(score: percent): char :=
  if ((least: int, letter: char) = grades[i: int]; score >= least) then {
    letter
  } else {
    'F'
  };

for (s: (100, 90, 89, 71, 60, 12, 0)) { letterGrade(s) }
