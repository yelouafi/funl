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

describe("search tree rendering", () => {
  it("draws a search decided before a fork once, under that fork", () => {
    // The for decides first; its body's choices then fork the branch twice.
    const markup = renderTree("for (x := (10 | 20)) { x | x + 1 }");
    expect(searchCount(markup)).toBe(1);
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
});
