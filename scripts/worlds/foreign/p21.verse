// Strip the blanks around a text, but not those inside it.
size(xs: tuple): int := { var n := 0; for (:xs) { set n = n + 1 }; n };
visible(c: char)<decides> := if (c = (' ' | '\t' | '\n')) then { fail } else { c };

trim(text: string): string := {
  inked := for (text[i: int] = (c: char); visible[c]) { i };
  if (first := inked[0]; last := inked[size(inked) - 1]) then {
    for (text[i: int] = (c: char); first <= i <= last) { c }
  } else {
    ""
  }
};

(trim("  two words \t"), trim("x"), trim("   "))
