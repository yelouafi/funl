// Work out an arithmetic expression given as a tree: ('+', 1, ('*', 2, 3)).
operator := type{'+' | '-' | '*'};
tree(e: any)<decides> := if (int[e]) then { e } else {
  (:operator, :tree, :tree) = e;
  e
};

evaluate(e: tree): int :=
  if (n := int[e]) then { n } else {
    (op: char, left: any, right: any) = e;
    a := evaluate[left];
    b := evaluate[right];
    if (op = '+') then { a + b } else {
      if (op = '-') then { a - b } else { a * b }
    }
  };

evaluate('-', ('*', 4, ('+', 1, 2)), 5)
