// Count the words in a line; several spaces in a row count as one gap.
count_words(line: string): int := {
  var words := 0;
  var inside := 0;
  for (c: line) {
    if (c = ' ')
      then { set inside = 0 }
      else {
        if (inside = 0) then { set words = words + 1 } else { () };
        set inside = 1
      }
  };
  words
};

count_words("  the quick  brown fox ")
