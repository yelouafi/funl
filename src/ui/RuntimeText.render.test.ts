import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { describe, expect, it } from "vite-plus/test";
import { RuntimeText } from "./RuntimeText.tsx";

// Static markup escapes the prime; read it back as written.
const render = (text: string): string =>
  renderToStaticMarkup(createElement(RuntimeText, { text })).replaceAll("&#x27;", "'");
const quiet = (markup: string): string[] =>
  [...markup.matchAll(/class="[^"]*internalName[^"]*"[^>]*>([^<]*)</g)].map(
    (match) => match[1] ?? "",
  );

describe("the lowering's names in runtime text", () => {
  it("are shown quietly, by their real names", () => {
    const markup = render("Sequence: run '1 = n (value unused), then 'u1 = n + 1; 'u1.");
    expect(quiet(markup)).toEqual(["'1", "'u1", "'u1"]);
    // The digit of '1 is part of the name; only the 1 of n + 1 is a number.
    expect(markup.match(/knownValue[^>]*>1</g)).toHaveLength(1);
  });

  it("mark an internal unknown's chip, and leave source names alone", () => {
    const markup = render("Bind ?x#1 to ?'u2#8; int[n']; lo' = $1; '…");
    expect(markup).toMatch(/data-variable-name="'u2"[^>]*data-internal="true"/);
    expect(markup).not.toMatch(/data-variable-name="x"[^>]*data-internal/);
    expect(quiet(markup)).toEqual(["$1", "'"]);
    expect(markup).toContain("int[n'];");
  });
});

describe("character and string literals in runtime text", () => {
  it("are known values, not the lowering's names", () => {
    const markup = render("Value 'a' must match ?x#1; \"a'b 3\" matches 'u2.");
    expect(quiet(markup)).toEqual(["'u2"]);
    expect(markup).toContain(">'a'<");
    expect(markup).toContain(">&quot;a'b 3&quot;<");
  });
});
