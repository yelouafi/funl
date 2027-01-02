// Write a list of names as English: "a, b and c".
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });

listNames(names: array[string]): string := {
  var text := "";
  for (names[i: int] = (name: string)) {
    joint := if (i = 0) then { "" } else {
      if (names[i + 1]) then { ", " } else { " and " }
    };
    set text = text + joint + name
  };
  text
};

(listNames("Ann", "Bob", "Cleo"), listNames("Ann", "Bob"), listNames("Ann",), listNames())
