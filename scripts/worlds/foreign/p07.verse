// Put a capital on each word of a text.
lower := "abcdefghijklmnopqrstuvwxyz";
upper := "ABCDEFGHIJKLMNOPQRSTUVWXYZ";

capital(c: char): char := if (lower[i: int] = c) then { upper[i] } else { c };

titleCase(text: string): string := {
  var previous := ' ';
  for (c: text) {
    shown := if (previous = ' ') then { capital(c) } else { c };
    set previous = c;
    shown
  }
};

titleCase("the old man and the sea")
