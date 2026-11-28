import type { Verdict } from "../verdicts.ts";

/** A program the worlds figure opens on, what verify says of it, and what to notice. */
export interface WorldsProgram {
  readonly title: string;
  readonly source: string;
  /** The verdict of each function, in source order; checked by snippets.test.ts. */
  readonly verdicts: readonly Verdict[];
  readonly watch: string;
}

export const worlds = {
  split: {
    title: "A split",
    source: `sign(x: int)<succeeds> :=
  if (x > 0) then { 1 } else { 0 - 1 };
sign[3]`,
    verdicts: ["proved"],
    watch:
      "We have 2 questions here, so 2 splits. The first one is `int[x]`, the annotation: where `x` is not an integer the parameter rejects it, and that is not a call of `sign`. The second one is `x > 0`. Each of the 2 worlds left returns once. Now change `{ 1 }` to `{ 1 | 2 }` and look at the world of `0 < x`.",
  },
  implied: {
    title: "A question already answered",
    source: `g(x: int)<succeeds> :=
  if (x > 5) then { x > 3; x } else { 0 };
g[7]`,
    verdicts: ["proved"],
    watch:
      "There are 2 comparisons but only one of them splits. In the world of `5 < x` the assumptions already entail `x > 3`, so the machine just goes on. Change the 3 to a 7: now nothing settles it, the world splits again, and one of the copies violates the effect.",
  },
  cover: {
    title: "Two cases that cover",
    source: `h(x: int)<succeeds> :=
  one { (x > 5; 1) | (x <= 5; 2) };
h[1]`,
    verdicts: ["proved"],
    watch:
      "Each alternative of the `one` may fail, but not in the same world. Where `5 < x` the first one gives 1. Where `x ≤ 5` the first one fails and the second gives 2. Change `<=` to `<` and a new world shows up under `x ≤ 5`, the one of `5 ≤ x` (so `x` is 5), with no result.",
  },
  stuck: {
    title: "A world that can't finish",
    source: `f(x: any)<succeeds> := x + 1;
f[2]`,
    verdicts: ["stuck"],
    watch:
      '`x` is `any`, so nothing rejects a tuple before the body runs. In the world where `x` is not an integer, `x + 1` has no rule for it (`+` adds `1` only to an integer), so the world is stuck. This is what a run of `f[()]` does too. Write `(x: int)` and the same world becomes "not a call".',
  },
  declared: {
    title: "Taken by declaration",
    source: `g(n: int)<succeeds>: ((r: int)<decides> => { r > n; r }) :=
  n + 1;
f(x: int)<succeeds> := { g[x] > x; 0 };
f[4]`,
    verdicts: ["proved", "proved", "proved"],
    watch:
      "Look at the worlds of `f`. The body of `g` didn't run: the result is a new skolem, printed as `g[x]`, and the range of `g` ran on it. The worlds where the range can't accept it are discharged. In the one left, `x < g[x]` is an assumption, so `g[x] > x` holds. (The range is a function too, so it has a row of its own, the one in the middle.)",
  },
  discharged: {
    title: "A broken callee",
    source: `g(n: int)<succeeds>: ((r: int)<decides> => { n > 0; r }) :=
  n;
f(x: int)<succeeds> := g[x];
f[1]`,
    verdicts: ["stuck", "proved", "inconclusive"],
    watch:
      "The range of `g` rejects every result whenever `n ≤ 0`, and then its check has no result, so it's stuck, and `g` breaks its declaration. Now look at `f`: the world of `x ≤ 0` is discharged by that same range, and every other world of `f` keeps the effect. But they took a declaration that doesn't hold, so `f` isn't proved, and rightly, because `f[0]` does get stuck in a run.",
  },
  recursion: {
    title: "A recursive call",
    source: `f(n: int)<succeeds>: int :=
  if (n < 1) then { 0 } else { n + f[n - 1] };
f[2]`,
    verdicts: ["proved"],
    watch:
      "The world of `1 ≤ n` calls `f` again, and verify doesn't unfold the call. It takes the call by what `f` declares: one result, a skolem that the range `int` accepts, printed as `f[n - 1]`. So `n + f[n - 1]` has an integer to add, and the world returns once. Now delete `: int`: nothing says what the result is, and the verdict is unknown.",
  },
  noRange: {
    title: "What a missing range can't say",
    source: `nat(n: int)<decides> := { n >= 0; n };
f(n: int)<succeeds> :=
  if (n < 1) then { 0 } else { f[n - 1] >= 0; 1 };
f[2]`,
    verdicts: ["proved", "inconclusive"],
    watch:
      "Every run of this `f` keeps its effect, and yet verify can't say so. The recursive call can only be taken by the declaration of `f`, and without a range that declaration says nothing of the result, so the verdict is inconclusive. Now define it with a range, `f(n: int)<succeeds>: nat := …`: the result is a skolem that is at least 0, `f[n - 1] >= 0` holds, and `f` is proved.",
  },
} satisfies Record<string, WorldsProgram>;

export type WorldsId = keyof typeof worlds;
export const worldsPrograms: readonly WorldsProgram[] = Object.values(worlds);
