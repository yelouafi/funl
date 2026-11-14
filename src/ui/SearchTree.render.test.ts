import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { SearchTree } from "./SearchTree.tsx";

function renderTree(source: string): string {
  const { snapshot } = new Machine(parse(source)).run(1000);
  return renderToStaticMarkup(
    createElement(SearchTree, {
      branches: snapshot.branches,
      selected: undefined,
      next: undefined,
      onSelect: () => {},
      onHoverSource: () => {},
      onFocusSource: () => {},
    }),
  );
}

const searchCount = (markup: string) => markup.match(/data-search="true"/g)?.length ?? 0;

/** How many lists enclose each branch row, by branch name: its drawn depth. */
function rowDepths(markup: string): Record<string, number> {
  const depths: Record<string, number> = {};
  let depth = 0;
  for (const match of markup.matchAll(/<ul|<\/ul>|aria-label="Inspect branch ([^"]+)"/g)) {
    if (match[0] === "<ul") depth++;
    else if (match[0] === "</ul>") depth--;
    else if (match[1] !== undefined) depths[match[1]] = depth;
  }
  return depths;
}

describe("search tree rendering", () => {
  it("draws a search decided before a fork once, under that fork", () => {
    // The one decides first; the choices after it then fork the branch twice.
    const markup = renderTree("a := one { 10 | 20 }; b := (a | a + 1); c := (0 | 1); (b, c)");
    expect(searchCount(markup)).toBe(1);
  });

  it("draws a for whose body forks under each fork that continues it", () => {
    // The first body forks the branch before the condition's next success, so
    // each fork continues the condition, and the second body forks each again.
    const markup = renderTree("for (x := (10 | 20)) { x | x + 1 }");
    expect(searchCount(markup)).toBe(4);
  });

  it("still draws a search under each alternative that ran it", () => {
    // The fork comes first, so each alternative runs its own all.
    const markup = renderTree("x := (1 | 2); all { x | 10 }");
    expect(searchCount(markup)).toBe(2);
  });

  it("draws a search decided between two forks under the later fork", () => {
    // Fork on x, then each alternative runs its own if, then forks on y.
    const markup = renderTree(
      "x := (1 | 2); a := if (x = 1) then { 5 } else { 6 }; y := (0 | 1); (a, y)",
    );
    expect(searchCount(markup)).toBe(2);
  });

  it("keeps a generator's and a choice chain's forks at one depth", () => {
    const range = rowDepths(renderTree("1 | 2 | 3"));
    expect(range["0"]).toBe(range["1.0"]);
    expect(range["1.0"]).toBe(range["1.1"]);
    const generator = rowDepths(
      renderTree(
        "range := (lo: any, hi: any) => (lo <= hi; next := lo + 1; lo | range[next, hi]); range[1, 3]",
      ),
    );
    expect(generator["0"]).toBe(generator["1.0"]);
    expect(generator["1.0"]).toBe(generator["1.1.0"]);
  });

  it("nests a later fork of other pending work under each alternative alike", () => {
    // The second body's choice is not part of the first body's alternative.
    const depths = rowDepths(renderTree("for (x := (10 | 20)) { x | x + 1 }"));
    expect(depths["1.0"]).toBe(depths["0.0"]);
    expect(depths["1.1"]).toBe(depths["0.1"]);
    const independent = rowDepths(renderTree("x := (1 | 2); y := (3 | 4); (x, y)"));
    expect(independent["1.0"]).toBe(independent["0.0"]);
  });
});
