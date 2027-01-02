// Is this a palindrome, when blanks do not count?
reverse(s: string): string := {
  var out := "";
  for (c: s) { set out = (c,) + out };
  out
};

palindrome(text: string)<decides>: string := {
  letters := for (c: text; if (c = ' ') then { fail } else { c }) { c };
  reverse(letters) = letters;
  text
};

for (s: ("never odd or even", "hello", "noon", "a"); palindrome[s]) { s }
