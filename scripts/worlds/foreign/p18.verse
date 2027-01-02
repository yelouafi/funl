// Who is calling? Look a number up in a phone book, by number.
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
contact := type{(:string, :string)};

callerName(book: array[contact], number: string): string :=
  if ((name: string, number) = book[i: int]) then {
    name
  } else {
    "unknown (" + number + ")"
  };

book := (("Mia", "555-0101"), ("Tom", "555-0199"));
(callerName(book, "555-0199"), callerName(book, "555-0000"))
