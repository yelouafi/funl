// What is wrong with this password? An empty list means that it is fine.
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
rules := (
  ("needs a digit", "0123456789"),
  ("needs a capital", "ABCDEFGHIJKLMNOPQRSTUVWXYZ"),
  ("needs a sign", "!?#$%&*+-")
);

hasOneOf(text: string, chars: string)<decides> := one { text[i: int] = chars[j: int] };

complaints(password: string): array[string] := {
  length := if (password[7]) then { () } else { ("is too short",) };
  missing := for (
    (message: string, chars: string) = rules[i: int];
    if (hasOneOf[password, chars]) then { fail } else { () }
  ) { message };
  length + missing
};

(complaints("secret1"), complaints("Tr0ub4dor&3"))
