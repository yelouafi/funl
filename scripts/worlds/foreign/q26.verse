// Cut a line into its fields.
split(line: string, sep: char): tuple := {
  var fields := ();
  var field := "";
  for (c: line) {
    if (c = sep)
      then { set fields = fields + (field,); set field = "" }
      else { set field = field + (c,) }
  };
  fields + (field,)
};

(split("ann;;42;", ';'), split("plain", ';'))
