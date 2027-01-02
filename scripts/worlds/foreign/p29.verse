// Do the brackets in a text match? Names the first bracket that is wrong.
pairs := (('(', ')'), ('[', ']'), ('\{', '\}'));
rest(s: string): string := for (s[i: int] = (c: char); i > 0) { c };

checkBrackets(text: string): string := {
  var expected := "";
  var problem := "";
  for (c: text; problem = "") {
    if ((c, close: char) = pairs[i: int]) then { set expected = (close,) + expected } else {
      if (pairs[i: int][1] = c) then {
        if (expected[0] = c) then { set expected = rest(expected) }
        else { set problem = "unexpected " + (c,) }
      } else { () }
    }
  };
  if (problem[0]) then { problem } else {
    if (c := expected[0]) then { "missing " + (c,) } else { "ok" }
  }
};

for (s: ("f(a[1]) \{ \}", "(]", "([1, 2)", "((x)")) { checkBrackets(s) }
