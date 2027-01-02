// Join words with a separator between them, as in "a, b and c".
words(ws: tuple)<decides> := for (w: ws) { string[w] };

listing(ws: words): string := {
  var text := "";
  for (i: int; w := ws[i]) {
    gap := if (i = 0) then { "" } else { if (ws[i + 1]) then { ", " } else { " and " } };
    set text = text + gap + w
  };
  text
};

(listing("eggs", "milk", "bread"), listing("eggs", "milk"), listing("eggs",), listing())
