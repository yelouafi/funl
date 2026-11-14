import { describe, expect, it } from "vite-plus/test";
import { tokenize } from "../lexer.ts";
import { fitToWidth } from "./fit.ts";
import { snippets } from "./snippets.ts";

const texts = (source: string) => tokenize(source).map((token) => token.text);
const widest = (source: string) => Math.max(...source.split("\n").map((line) => line.length));
const sources = Object.entries(snippets).map(([id, snippet]) => [id, snippet.source] as const);
/** The narrowest width the guide's examples are laid out for: a 375px phone. */
const PHONE = 36;

describe("fitToWidth", () => {
  it("keeps a source whose lines fit", () => {
    for (const [, source] of sources) expect(fitToWidth(source, widest(source))).toBe(source);
  });

  it.each(sources)("only changes the spacing of %s", (_id, source) => {
    for (let width = 20; width <= 80; width += 4) {
      expect(texts(fitToWidth(source, width))).toEqual(texts(source));
    }
  });

  it.each(sources)("fits %s to a phone, and is stable", (_id, source) => {
    const fitted = fitToWidth(source, PHONE);
    expect(widest(fitted)).toBeLessThanOrEqual(PHONE);
    expect(fitToWidth(fitted, PHONE)).toBe(fitted);
  });

  it("breaks at the structure: blocks, arrows, alternatives, branches", () => {
    expect(fitToWidth("f := (x: int)<decides> => { x > 0; x }", 30)).toBe(
      "f := (x: int)<decides> => {\n  x > 0;\n  x\n}",
    );
    expect(fitToWidth("g := (x: int) => if (x > 5) then { x } else { 0 }", 30)).toBe(
      "g := (x: int) =>\n  if (x > 5)\n    then { x }\n    else { 0 }",
    );
    expect(fitToWidth("positive[5] | positive[-1] | positive(-1)", 30)).toBe(
      "positive[5] |\n  positive[-1] |\n  positive(-1)",
    );
    // The names of exists stay together.
    expect(fitToWidth("exists a, b { (a, 2) = (1, b); (a, b) }", 30)).toBe(
      "exists a, b {\n  (a, 2) = (1, b);\n  (a, b)\n}",
    );
  });

  it("keeps a line with a comment, and a source that doesn't lex", () => {
    const commented = "x := (1 | 2 | 3 | 4 | 5 | 6); // many\nx";
    expect(fitToWidth(commented, 20)).toBe(commented);
    expect(fitToWidth("x := 1 # 2 + 3 + 4 + 5 + 6 + 7", 10)).toBe("x := 1 # 2 + 3 + 4 + 5 + 6 + 7");
  });
});
