// Are the brackets in a text balanced? Gives the deepest nesting.
depth(text: string)<decides>: int := {
  var open := 0;
  var deepest := 0;
  for (c: text) {
    if (c = '(') then { set open = open + 1 } else { () };
    if (c = ')') then { open > 0; set open = open - 1 } else { () };
    if (open > deepest) then { set deepest = open } else { () }
  };
  open = 0;
  deepest
};

for (t: ("f(a, g(b))", "())(", "((", "")) {
  if (d := depth[t]) then { d } else { "unbalanced" }
}
