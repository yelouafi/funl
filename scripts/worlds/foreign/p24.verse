// Insertion sort of (name, age) records by age; equal ages keep their order.
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
person := type{(:string, :int)};

insert(p: person, sorted: array[person]): array[person] :=
  for (q: sorted; q[1] <= p[1]) { q } + (p,) + for (q: sorted; q[1] > p[1]) { q };

sortByAge(people: array[person]): array[person] := {
  var sorted := ();
  for (p: people) { set sorted = insert(p, sorted) };
  sorted
};

sortByAge(("Ida", 41), ("Ben", 19), ("Kim", 33), ("Lou", 19))
