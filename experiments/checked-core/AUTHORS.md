# Writing programs for the checker

`npm run prove -- FILE [SECONDS]` runs a funl program through the checker. For each function it says one of these:

- **proved**: for all arguments that its types accept, it ends, never gets stuck, and its result has the declared type.
  If it takes a function, that function has to say the same each time that it is called with the same arguments.
- **WRONG**, with a call: the types accept this call, and it goes wrong when it is run. Look at this first.
- **not proved**: no proof was found, and no call that goes wrong either. The program may still be right.

Start with `5` seconds while there may be mistakes. Give 300 or more when you want proofs. Answers are kept in `.worlds/answers.txt`, so a
second run goes on from where the first one stopped, and after a change only what it touches is asked again. Nothing relies on that file:
what is proved is always approved again at the end, so you can delete it at any time.

With `--run` at the end, a program that is proved is run as well, without the tests that the proof makes needless. Types and lemmas then cost
little or nothing, so let them say as much as you want. A call `f[x]` still tests x, as it may fail because of that. `--thorough` proves
the program once more to find the calls where it can't, and leaves out those tests too.

`--js FILE` writes a JavaScript module with your proved functions. Numbers may be given as numbers or bigints, and answers are bigints. A text is a
string, a single character is `char("a")`, and any other tuple is an array. What the types reject gives `undefined`, and what
is no value of funl, such as `null` or `1.5`, throws a `TypeError`. A function with `<iterates>` gives an array of
its answers. Functions that take functions are left out. A function that calls itself as the last thing it does can go on for as long as it
likes. Any other recursion throws a `RangeError` after some thousand calls inside each other.

## Say what a function does

A type is a function that succeeds for the values that it accepts, so it can run your own functions:

```text
ints(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; ints[r]; xs } };
total(xs: ints): int := if (xs = ()) then { 0 } else { xs[0] + total(xs[1]) };

add_last(xs: ints, x: int): type{ys: ints where total(ys) = x + total(xs)} :=
  if (xs = ()) then { (x, ()) } else { (xs[0], add_last(xs[1], x)) };
```

`add_last` is now proved to lose no number. If it did, you would get a call that shows it. What comes after `where` may use the parameters and
any function that comes before. Several conditions go in parentheses: `where (a; b)`.

If more than one function promises the same, give the type a name: `same_total(xs: ints) := ((ys: ints)<decides> => { total(ys) = total(xs); ys })`,
and then `reverse(xs: ints): same_total(xs)`.

### Text

A string is a flat tuple of characters, so `s[0]` is its first character, `"a" + t` joins, and `for (c: s) { … }` goes through it. `char` and
`string` are the types. Characters can only be compared with `=`: there is no order between them, and no number for one, so write a table:

```text
digits := ('0', '1', '2', '3', '4', '5', '6', '7', '8', '9');
value(c: char)<decides>: int := { digits[d:int] = c; d };
```

That this has one answer is found, as no character is there twice. To go through a text with a recursive function, use an index, as in
`count(s: string, i: int where i >= 0)`, or turn it into a list of pairs first, which is easier to prove things about.

### Vars

`var x := 0` and `set x = …` are fine inside one function, also in branches and loops:

```text
evens(xs: ints): ints := {
  var out := ();
  for (x: xs) { if (even[x]) then { set out = out + (x,) } else { () } };
  out };
```

What kind of value such a var has is found: a number, a pair, a list of such things, also of a type of your own if it is declared for what goes in. So is that it
only grows, or never gets below 0. If you need more, as that `out` has as many items as there were rounds, there is no place to say so. Then write the loop as a function with a parameter for what the var was, and give
that a type. Not covered are a var that a function inside uses, and one that is set beside a choice outside of a condition.

## When something is not proved

The output names the line, and often what is missing:

```text
leave: not proved
  line 33: `: left(q)`
  it could not show that waiting((reverse(q[1]), ())) = waiting(q)[1]
```

Where a function has an `if`, the output also says which ways through it are proved (`proved when xs = ()`) and which one is missing
(`missing when xs isn't ()`). The line `it could not show that …` is about the way that is missing.

Ask yourself why that is so. If it needs a fact about a whole list, or about all numbers up to n, **state that fact as a function, and call it
where it is needed**. Here `waiting` joins two lists, and the fact is that joining `()` at the end changes nothing:

```text
append_nothing(xs: ints): type{u: int where append(xs, ()) = xs} :=
  if (xs = ()) then { 0 } else { append_nothing(xs[1]) };
```

Nobody needs the result, which is any number. The function calls itself for the rest, and that is the induction. In `leave`, the call
`append_nothing(reverse(q[1]));` before the result is then all that it takes.

### Give the value that both sides are

A fact about two lists being equal is easier to prove if the function gives that list, and not any number. Then the recursion builds it
item by item, and each step says what the next one needs:

```text
glue(xs: ints, ys: ints): ints := if (xs = ()) then { ys } else { (xs[0], glue(xs[1], ys)) };

three(xs: ints, ys: ints, zs: ints):
    type{both: ints where (both = glue(glue(xs, ys), zs); both = glue(xs, glue(ys, zs)))} :=
  if (xs = ()) then { glue(ys, zs) } else { (xs[0], three(xs[1], ys, zs)) };
```

### Or let the function itself say it

If a fact is about one recursive function only, put it in the type of its result, as `add_last` does above. The recursive call then gives
the fact for the rest, and no other function is needed. But a type that says much makes everything after it slower, so keep there what the
callers need, and state the rest apart.

### For every k

A type can't say "for every k". A function of its own can: what is proved of it is so for all its arguments. So leave `sort` as it is, and say
beside it that every k is in the result as often as before:

```text
often(k: int, xs: ints): int := if (xs = ()) then { 0 } else { (if (xs[0] = k) then { 1 } else { 0 }) + often(k, xs[1]) };
sort(xs: ints): ints := if (xs = ()) then { () } else { put(xs[0], sort(xs[1])) };

sort_keeps(k: int, xs: ints): type{u: int where often(k, sort(xs)) = often(k, xs)} :=
  if (xs = ()) then { 0 } else { sort_keeps(k, xs[1]); put_keeps(k, xs[0], sort(xs[1])) };
```

It goes through its argument as `sort` does, calls itself for the rest, and then the same fact about `put`. This works for other facts too, and the types of
`sort` and `put` stay short.

## What helps

More about types that depend on other values is in [WORLDS.md](WORLDS.md#saying-what-a-function-has-to-do), and whole programs are in [`examples`](examples).

- Flat tuples and texts work as well as lists of pairs: recurse with `rest(xs: tuple): tuple := all { i: int; i > 0; xs[i] }`, and put
  things together with `+`, also in types. That `()` changes nothing, that brackets don't matter in `a + b + c`, and what the first item and
  the rest of `(x,) + xs` are is known. So don't write a `glue` of your own.
- Say what the items of a flat list are with a loop: `ints(xs: tuple)<decides> := for (x: xs) { int[x] }`.
- One small fact for each function. Two small ones are often proved where one large one isn't.
- A fact about a helper belongs to the helper: if `least(a, b) = least(b, a)` matters, state that first, and use it in what is built from `least`.
- If a loop ends because something is used up, pass that along as a parameter: `n: size_of(ns)`, where `size_of(ns)` accepts only the size of `ns`.
- If a list is built from a recursive call, and the order matters, say how its first item follows from the arguments.
- Put a `where` and each of its conditions in parentheses: `(x: int where (x > 0; x < 9))`.
- Mention a value that the proof goes through, such as `turn(xs[1]);` on a line of its own. What its type says is then known.
- A condition on several parameters goes after the last one: `f(n: int, m: int where (n >= 0, half[n] = m))`. The `where` takes all that
  follows it, so `f(a: int where (a > 0), b: int)` has one parameter.
- If a case matters, write it as an `if` in the function that states the fact. A condition that is only inside a type is used less often.
- If one way through a function is hard, make it a function of its own, with the type that it needs. The rest is then proved without it.
- A fact that is proved can be given along as a parameter: after `a: fact(xs)`, the function knows it, and the caller has to have called the lemma.
- Take a list apart in one place: `exists a, b, r { xs = ((a, b), r); … }`. For one author a proof went through with that, and not with `xs[0][1]`.
- Equations between numbers, such as how often k is in a list, go through more easily than those between lists.
- There is no `else if`. Write `else { if (…) then { … } else { … } }`.
- All functions share the time, and the output says which ones took longest. To work on one, leave out what it doesn't need. If all
  are proved alone, but not together, run the whole program again: what was found is kept.
- The type of a function can't use that function itself. State such a fact as a function that comes after it.

Conditions of a type are separated by commas, or grouped: `type{n: int where n >= 3, n <= 4}` or `type{n: int where (n >= 3; n <= 4)}`. Without the brackets `;` ends the `where`, and such a type gets stuck.

If the tool says `THE CHECKER IS WRONG`, it is: the program was proved and doesn't run like that. Please keep that program.

## What it can't do

References (`alloc`, `read`, `write`) and vars that several functions share aren't covered. Hand what they hold from function to function instead, as in
[`examples/references.verse`](examples/references.verse): a type can then say what a call changes, and what it leaves as it is. Of facts about products those are found that come from equations, such as
`power(b, n + m) = power(b, n) * power(b, m)`, and inequalities such as `a * b <= c * d` from `a <= c` and `b <= d`. Those between products
of four numbers or more have to be stated step by step. That d divides a is easiest to say with the quotient as a parameter: `a = d * m`. Numbers added up over many cases, such as
four pegs in six colours, soon take too long. More is in [WORLDS.md](WORLDS.md#what-it-covers).
