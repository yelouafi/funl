# Checking whole programs

This layer checks ordinary funl programs, with no directions, measures
or facts written by the author. For each function it shows that every
call its parameters accept **ends**, **never gets stuck** and **has as
many answers as the function declares**. If it can't, it runs the function on
small arguments and shows a call that goes wrong, if it finds one.

```sh
npm run prove -- program.verse   # or - for standard input
```

```text
fact(n: int): int := if (n = 0) then { 1 } else { n * fact[n - 1] }

fact: WRONG: fact[-1] does not end within the step limit
  nothing was found that gets smaller at every recursive call, …
```

With `nat(x: int)<decides> := { x >= 0; x }` and `fact(n: nat)` it is proved.
"WRONG" is what a run on the Machine did. "Not proved, and no small call
goes wrong" means just that: the function may well be fine.

## The idea

There is one interpreter, [`interp`](worlds/Core.v). It has choice,
failure, `if`, `one`, `all`, `for`, and equations that wait until enough is
known. It doesn't know what a value is:

- run on **values**, it is the evaluator,
- run on **symbols**, it is the checker. It then asks questions such as
  "is `n` equal to 0?", and explores both answers when what it knows doesn't
  settle them. Each combination of answers is a **world**.

A call isn't entered. It is taken by its **promise**: what it needs, how many
answers it gives, what is true of them, and what gets smaller. So
recursion ends the exploration instead of making it infinite. To check
`fact`:

| World   | What happens                        | To show                      |
| ------- | ----------------------------------- | ---------------------------- |
| `n = 0` | one answer, 1                       | 1 is an integer              |
| `n > 0` | `fact[n - 1]`, taken by its promise | `n - 1 >= 0` and `n - 1 < n` |
| `n < 0` | skipped, `nat` doesn't accept `n`   |                              |

[`approved_promises`](worlds/Approved.v) is the theorem: if the checker
approves a program, every promise holds. The call ends, isn't stuck, and gives
the promised number of answers with the promised facts. It uses no axioms, and
`coqchk` accepts it. The program that runs in `scripts/worlds/worlds.cjs`
is extracted from that same Coq code.

## Who has to be right

| Part                           | Trusted | If it is wrong                            |
| ------------------------------ | ------- | ----------------------------------------- |
| Coq, extraction, js_of_ocaml   | yes     | anything                                  |
| Translation from funl          | **yes** | something is proved about another program |
| Guesses of facts and measures  | no      | a function isn't proved                   |
| Search for useful consequences | no      | a function isn't proved                   |

The translation (`translate.ts`, `loops.ts`, `types.ts`) is the weak link. It
is tested, not proved: the proved functions run on both the Machine and
the Coq evaluator, and the answers and their order have to agree with each other and
with the promise. `scripts/worlds-corpus.ts` does this for the guide
and the catalogue, `scripts/worlds-fuzz.ts` for random programs. The fuzzer
did find a translation mistake: what the condition of an `if` had
fixed was still used in its `else`.

## Beyond first-order functions

The core has relations and nothing else. Three things turn into more of
them, when a call needs them:

- **Loops.** A `for`, or a range such as `i: int` that is found by `xs[i]`,
  becomes a recursive relation over the tuple.
- **Functions given to recursive functions.** `fold[f, …]` gets a version of
  `fold` for that `f`. If `f` mentions local values, they become more arguments.
- **Functions run backwards.** `(1, 2) = app[a, b]` calls `app` with a known
  result and unknown arguments, which is a relation of its own with its own
  promise, `app` from its result.

The last one leans on a departure that funl had already. In Verse,
`exists a, b { … = app[a, b] }` may search forever, since a choice is taken before later
equations are looked at. The Machine tries what comes later first
([Fork order](../../docs/feature-map.md)), and the translation moves those equations
in the same way. **So for these calls the proof says that funl's Machine
ends, not that Verse does.**

## Departures

- A declared range hides nothing. With `inc(x: int): int := x + 1`, Verse knows
  only that `inc(x)` is an integer. Here `inc(x) > x` is known as well, so
  `f(x: int)<succeeds> := inc(x) > x` is accepted and Verse rejects it.
- Ending is part of what is checked. Verse, and funl's `verify`, accept
  `fact(n: int)`.
- Functions that call each other or themselves are proved from their
  promises. Verse verifies a function by running it.

## What it covers

<!-- measured on the commit that adds this file -->

| Programs                    | Functions | Proved here | Proved by `verify` |
| --------------------------- | --------- | ----------- | ------------------ |
| 31 ordinary programs        | 54        | 54          | 13                 |
| The guide and the catalogue | 124       | 94          | 83                 |

The ordinary programs include quicksort, merge, gcd, Ackermann,
permutations, primes, trees, digits and folds. They were written to try
the checker, and gaps they showed were closed, so 54 of 54 is not an
estimate for programs it hasn't seen. The guide and the catalogue contain many
functions that are wrong on purpose. `verify` checks something else: it
doesn't ask whether a function ends, and it keeps ranges opaque.

Not covered, and reported as such:

- references, characters and strings,
- functions as results, or inside a tuple that is passed on,
- a function picked while the program runs,
- types that are computed, and the `check` forms other than the usual ones,
- functions with function parameters run backwards.

Not proved, though right:

- what needs an invariant that nobody guessed, such as "the result is sorted". Facts
  are about kinds, sizes, lengths, order and items, with linear arithmetic
  and a few products,
- a function that ends for a reason that isn't a size, a length, a
  number or a sum of those.
- functions whose cases are too many. The search is cut off, it never
  approves because of that.

Most functions take well under a second. Merge takes about 5.

## Run it

```sh
npm run prove -- FILE                 # a program
node scripts/worlds-corpus.ts --all   # the guide and the catalogue
node scripts/worlds-fuzz.ts 1 100     # 100 random programs from seed 1
npx vp test run scripts               # examples and refusals
sh experiments/checked-core/worlds/build.sh DIR   # Coq 8.18, js_of_ocaml
```
