// Split a text at every separator; "a,,b" has an empty part in the middle.
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });

split(text: string, separator: char): array[string] := {
  var parts := ();
  var word := "";
  for (c: text) {
    if (c = separator) then {
      set parts = parts + (word,);
      set word = ""
    } else {
      set word = word + (c,)
    }
  };
  parts + (word,)
};

split("red,green,,blue", ',')
