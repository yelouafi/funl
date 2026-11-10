/** A program the film figure can play, and what to watch for in it. */
export interface FilmProgram {
  readonly title: string;
  readonly source: string;
  readonly watch: string;
}

export const filmPrograms: readonly FilmProgram[] = [
  {
    title: "A sum waits, then survives a fork",
    source: `exists x, y, total {
  total = x + y;
  total = 12;
  (x, y) = ((1, 10) | (2, 10) | (2, 20));
  (x, y, total)
}`,
    watch:
      "The addition is the first task and it can't run. So it stays in the list, is copied into each alternative, and wakes up there once the tuple of that alternative gives it its operands.",
  },
  {
    title: "Alternatives in order",
    source: `x := (1 | 2 | 3);
x > 1;
x * 10`,
    watch:
      "`a | b | c` is actually a binary fork whose second child forks again. Each child owns a copy of the bindings and of the work after the choice.",
  },
  {
    title: "A search cannot bind what is outside it",
    source: `exists x, answers {
  answers = all { x = 1; 99 };
  x = 2;
  (x, answers)
}`,
    watch:
      "Inside `all`, `x = 1` has to wait: `x` is rigid there. Then the outer branch binds `x` to 2, the search is retried with that copied in, and its only branch fails. The outer branch does not.",
  },
  {
    title: "Alternatives take turns with the heap",
    source: `var n := 0;
x := (1 | 2 | 3);
set n = n + x;
n`,
    watch:
      "All 3 alternatives exist at once, but a read or a write waits until every alternative before it has finished. Then it runs on the heap that the last success left: 1, then 3, then 6.",
  },
  {
    title: "one commits and prunes",
    source: `one {
  x := (1 | 2 | 3);
  x > 1;
  x
}`,
    watch:
      "The search runs only its first unresolved alternative. When one succeeds it commits: the value moves to the enclosing branch, and the rest are pruned without ever running.",
  },
];
