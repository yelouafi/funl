// Is a text the same backwards, looking at small letters only?
letters(text: string): string :=
  for (c: text; i: int; "abcdefghijklmnopqrstuvwxyz"[i] = c) { c };

backwards(text: string): string := {
  var out := "";
  for (c: text) { set out = (c,) + out };
  out
};

palindrome(text: string)<decides>: string := {
  s := letters(text);
  s = backwards(s);
  text
};

for (t: ("never odd or even", "not this one", "a man, a plan, a canal: panama"); palindrome[t]) { t }
