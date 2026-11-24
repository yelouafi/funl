import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import type { Expression } from "./ast.ts";
import { printCore } from "./coreView.ts";
import { infer } from "./infer.ts";
import { inconclusiveText } from "./verify.ts";
import { charText, stringText } from "./lexer.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { shapeText as shapeTextOf } from "./shape.ts";
import { ParseError } from "./source.ts";
import { grid } from "./testing/grid.oracle.ts";
import { replay } from "./testing/replay.oracle.ts";
import { ARGUMENT, assume, characterTerm, newWorld, readerText, witnesses } from "./world.ts";

/*
 * Characters and strings, as the reference rewriter has them: a character
 * is a literal like an integer, and a string literal is the tuple of its
 * characters (srcToTerm), so "" is () and a string is matched, indexed and
 * appended as a tuple.
 */

function run(source: string, budget = 2000) {
  return new Machine(parse(source)).run(budget);
}

function answers(source: string): readonly string[] {
  const result = run(source);
  expect(result.status).toBe("complete");
  return result.answers.map((answer) => answer.text);
}

function parseError(source: string): string {
  try {
    parse(source);
  } catch (error) {
    if (error instanceof ParseError) return error.message;
    throw error;
  }
  throw new Error(`Expected a parse error for ${source}`);
}

/** The parsed program's body, with the parser's source ranges left out. */
function plain(expression: Expression): unknown {
  return JSON.parse(
    JSON.stringify(expression, (key, value: unknown) =>
      key === "source" ? undefined : typeof value === "bigint" ? String(value) : value,
    ),
  );
}

describe("character and string literals", () => {
  it("parse a character as one code point, and a string as the tuple of its characters", () => {
    expect(plain(parse("'a'"))).toEqual(plain(ast.char("a")));
    expect(plain(parse("'😀'"))).toEqual(plain(ast.char("😀")));
    expect(plain(parse('"ab"'))).toEqual(plain(ast.tuple(ast.char("a"), ast.char("b"))));
    expect(plain(parse('""'))).toEqual(plain(ast.tuple()));
    // Code points, not UTF-16 units: the emoji is one character.
    expect(answers('"a😀"')).toEqual(['"a😀"']);
    expect(answers('x := "a😀"; x[1]')).toEqual(["'😀'"]);
  });

  it("take the authors' escapes in both kinds of literal", () => {
    expect(plain(parse("'\\n'"))).toEqual(plain(ast.char("\n")));
    expect(plain(parse("'\\''"))).toEqual(plain(ast.char("'")));
    // As in the authors' pCharLit, the quote itself may stand between quotes.
    expect(plain(parse("'''"))).toEqual(plain(ast.char("'")));
    expect(answers("(''', 'a')")).toEqual(['"\'a"']);
    expect(answers("'''")).toEqual(["'\\''"]);
    expect(parseError("''")).toMatch(/^A character literal holds exactly one character/);
    expect(plain(parse("'{'"))).toEqual(plain(ast.char("{")));
    const all = '"\\r\\n\\t\\\'\\"\\\\\\{\\}\\#\\<\\>\\&\\~"';
    expect(plain(parse(all))).toEqual(plain(ast.string("\r\n\t'\"\\{}#<>&~")));
  });

  it("reject what the authors' parser does not take", () => {
    expect(parseError('"a{x}b"')).toMatch(/^String interpolation is not supported: write \\\{/);
    // A } alone is a character, as in the authors' pStringChar.
    expect(plain(parse('"a}"'))).toEqual(plain(ast.string("a}")));
    expect(answers('"a}"')).toEqual(['"a\\}"']);
    // An unknown escape is an error there too: pCharEsc takes the backslash.
    expect(parseError('"\\q"')).toMatch(/^Unknown escape/);
    expect(parseError('"a\\qb"')).toMatch(/^Unknown escape \\q/);
    expect(parseError("'\\q'")).toMatch(/^Unknown escape \\q/);
    // funl has no block comments, so their marks are characters
    // (docs/departures.md); the authors' pPrintable rejects them.
    expect(plain(parse('"<#a#>"'))).toEqual(plain(ast.string("<#a#>")));
    // C1 controls and line separators pass the authors' pPrintable, which
    // tests single bytes: only their grammar's comment excludes them.
    expect(plain(parse('"\u0085\u2028"'))).toEqual(plain(ast.string("\u0085\u2028")));
    expect(parseError('"ab')).toMatch(/^Unterminated string literal/);
    expect(parseError("'a")).toMatch(/^Unterminated character literal/);
    expect(parseError("'ab")).toMatch(/^A character literal holds exactly one character/);
    expect(parseError('"a\nb"')).toMatch(
      /^Unterminated string literal: a literal cannot span lines/,
    );
    expect(parseError("''")).toMatch(/^A character literal holds exactly one character/);
    expect(parseError("'ab'")).toMatch(/^A character literal holds exactly one character/);
    expect(parseError('"a\u0001"')).toMatch(/^A string literal cannot hold a control character/);
  });

  it("print with escapes, so that what is printed parses back to the same value", () => {
    for (const value of ["a", "'", "\\", "\n", "\t", "{", '"', "😀"]) {
      expect(answers(charText(value))).toEqual([charText(value)]);
      expect(plain(parse(charText(value)))).toEqual(plain(ast.char(value)));
    }
    const text = stringText(ast.codePoints("a'\"\\{}\n\t#"));
    expect(answers(text)).toEqual([text]);
    expect(plain(parse(text))).toEqual(plain(ast.string("a'\"\\{}\n\t#")));
    // () stays (), and a tuple that is not all characters is a tuple.
    expect(answers('""')).toEqual(["()"]);
    expect(answers("('a', 1)")).toEqual(["('a', 1)"]);
    expect(answers("('a',)")).toEqual(['"a"']);
  });

  it("are kept when a verdict's text hides the lowering's names", () => {
    expect(readerText("x does not match 'a': '1 = 'u2, \"ab\"")).toBe(
      "x does not match 'a': … = …, \"ab\"",
    );
    // Nothing inside a literal is rewritten, only the text around it.
    expect(readerText('"cost $5" = $1')).toBe('"cost $5" = …');
    expect(readerText("\"'a b\" = 'u1")).toBe('"\'a b" = …');
    expect(readerText('"a?b#1" = ?b#1')).toBe('"a?b#1" = b');
    expect(readerText("'$' = ⟨x⟩")).toBe("'$' = x");
  });

  it("print a string argument as one value in calls", () => {
    expect(printCore(parse('f("ab") := 1; f("ab")')).text).toContain('f["ab"]');
    expect(printCore(parse("f(x: any) := 1; f['a', 1]")).text).toContain("f['a', 1]");
    // A task's text and a call's frame read the same way.
    const result = run('f(x: any) := x; f["ab"]');
    const texts = JSON.stringify(result);
    expect(texts).toContain('f[\\"ab\\"]');
    expect(texts).not.toContain("f['a', 'b']");
  });

  it("show a string in the core view as written", () => {
    expect(printCore(parse("x := \"a\\{\"; (x, 'b')")).text).toContain('"a\\{"');
    expect(printCore(parse("'\\n'")).text).toContain("'\\n'");
  });
});

describe("equality on characters and strings", () => {
  it.each([
    ["'a' = 'a'", ["'a'"]],
    ["'a' = 'b'", []],
    ['"a" = "a"', ['"a"']],
    ['"a" = "b"', []],
    ['"ab" = "abc"', []],
    // A string is a tuple of characters, so a tuple pattern takes it apart.
    ['exists x, y { "ab" = (x, y); x }', ["'a'"]],
    ['exists x, y { (x, y) = "ab"; (y, x) }', ['"ba"']],
    ['"" = ()', ["()"]],
    // A character is not an integer, a tuple or a function.
    ["'a' = 97", []],
    ["'a' = ('a',)", []],
    ["'a' = int", []],
    ["\"a\" = 'a'", []],
    // Choice: alternatives in order, each matched.
    ['x := ("a" | "b" | "a"); x = "a"; x', ['"a"', '"a"']],
    ["x := ('a' | 'b'); x = 'b'", ["'b'"]],
    // Patterns: a parameter that is a literal.
    ["f('a') := 1; f('a')", ["1"]],
    ["f('a') := 1; f['b']", []],
    ['g("hi") := 2; g["hi"]', ["2"]],
    ['g("hi") := 2; g["ho"]', []],
    // Indexing and appending treat a string as a tuple.
    ['"abc"[2]', ["'c'"]],
    ['"a" + "b"', ['"ab"']],
    ['"ab" + ()', ['"ab"']],
    ['"" + ""', ["()"]],
  ])("%s gives %j", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("says why a character does not match", () => {
    const messages = (source: string): string[] =>
      run(source).events.flatMap((event) => (event.kind === "failed" ? [event.message] : []));
    expect(messages("'a' = 'b'").join(" ")).toContain("they are different characters");
    expect(messages("'a' = 1").join(" ")).toContain("a character is not an integer");
    expect(messages("x := 1; x = 'a'").join(" ")).toContain("an integer is not a character");
    expect(messages("'a' = (1, 2)").join(" ")).toContain("a character is not a tuple");
    expect(messages("'a' = int").join(" ")).toContain("a function is not a character");
  });
});

describe("the char type", () => {
  it.each([
    ["char['a']", ["'a'"]],
    ["char[3]", []],
    ['char["a"]', []],
    ["char[()]", []],
    ["char[int]", []],
    ["int['a']", []],
    ["tuple['a']", []],
    ["type['a']", []],
    ["any['a']", ["'a'"]],
    ['tuple["ab"]', ['"ab"']],
    ['tuple[""]', ["()"]],
    ["exists c { char[c]; c = ('a' | 1 | 'b') }", ["'a'", "'b'"]],
    ["f(x: char) := (x, x); f('q')", ['"qq"']],
    ["f(x: char) := (x, x); f[7]", []],
    ['f(x: char) := x; f["q"]', []],
    // The authors' Guard11a: the domain test fails on a string.
    ['f(x: int): int := 3; y := f["monkey"]', []],
  ])("%s gives %j", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });
});

/*
 * `string`, an approved departure (docs/departures.md, "A `string` type"):
 * the rewriter has none; shipped Verse's is []char. It holds of a tuple of
 * characters, `()` included, and is `char` of each item.
 */
describe("the string type", () => {
  it.each([
    ['string["ab"]', ['"ab"']],
    ["string[('a', 'b')]", ['"ab"']],
    ['string[""]', ["()"]],
    ["string[()]", ["()"]],
    ["string[(1, 2)]", []],
    ["string[(1, 'a')]", []],
    ["string['a']", []],
    ["string[3]", []],
    ["string[string]", []],
    ['string[("a", "b")]', []],
    // Annotations: a declared range, and a parameter.
    ['f(x: int)<decides>: string := "hiii"; f[5]', ['"hiii"']],
    ['f(x: string) := (x, x); f("ab")', ['("ab", "ab")']],
    ['f(x: string) := x; f[""] | f[()]', ["()", "()"]],
    ["f(x: string) := x; f[(1, 2)]", []],
    ["f(x: string) := x; f['a']", []],
    ['f(x: string): int := 1; f["ab"] | f[3] | f["c"]', ["1", "1"]],
    // A string's items are characters, so its type is []char.
    ['s: string = "ab"; s[1]', ["'b'"]],
    ['exists s { string[s]; s = ("ab" | (1,) | "") }', ['"ab"', "()"]],
    // As a value: a built-in function, which type holds of.
    ["type[string]", ["string"]],
    ["string", ["string"]],
    ['t: type = string; t["x"]', ['"x"']],
  ])("%s gives %j", (source, expected) => {
    expect(answers(source)).toEqual(expected);
  });

  it("leaves a declared range's check stuck on a value that is not a string", () => {
    // As for any declared range: the body is check<succeeds>{string[…]}.
    expect(run("f(x: int): string := (1, 2); f[5]").status).toBe("stuck");
  });

  it("returns an unknown at once and waits to check it", () => {
    expect(answers("exists x { s := string[x]; x = ('a', 'b'); s }")).toEqual(['"ab"']);
    expect(answers("exists x { s := string[x]; x = (1,); s }")).toEqual([]);
    const waiting = run("exists x { string[x] }");
    expect(waiting.status).toBe("stuck");
    expect(waiting.events.find((event) => event.kind === "suspend")?.message).toBe(
      "string waits until its argument is known.",
    );
  });

  it("waits on unknown items, as char[y] does, then holds or fails", () => {
    expect(answers("exists y { s := string[('a', y)]; y = 'b'; s }")).toEqual(['"ab"']);
    expect(answers("exists y { s := string[('a', y)]; y = 1; s }")).toEqual([]);
    expect(answers("exists x, y { s := string[x]; x = ('a', y); y = 'c'; s }")).toEqual(['"ac"']);
    // The tuple is returned before its items are known: y is bound through s.
    expect(answers("exists y { s := string[('a', y)]; s = \"ab\"; y }")).toEqual(["'b'"]);
    const waiting = run("exists y, z { string[(y, 'a', z, y)] }");
    expect(waiting.status).toBe("stuck");
    expect(waiting.events.find((event) => event.kind === "suspend")?.message).toMatch(
      /^string waits until every item of \(\?y#\d+, 'a', \?z#\d+, \?y#\d+\) is known\.$/,
    );
  });

  it("fails on a known item that is not a character, whatever the unknown ones become", () => {
    const failed = run("exists y { string[(y, 1)] }");
    expect(failed.status).toBe("complete");
    expect(failed.answers).toEqual([]);
    expect(run("string[(1, 'a')]").events.at(-1)?.message).toBe(
      "string fails: (1, 'a') has 1, which is an integer.",
    );
    expect(run("string[3]").events.at(-1)?.message).toBe("string fails: 3 is an integer.");
    expect(run("string['a']").events.at(-1)?.message).toBe("string fails: 'a' is a character.");
  });

  it("fails once a suspended sum gives a tuple that is not a string", () => {
    expect(answers('exists y { s := string[y + "ab"]; y = (1,); s }')).toEqual([]);
    expect(answers('exists y { s := string["ab" + y]; y = (1,); s }')).toEqual([]);
    expect(answers('exists y { z := y + "ab"; string[z]; y = (1,); 5 }')).toEqual([]);
    expect(answers('exists y { s := string[y + "ab"]; y = "c"; s }')).toEqual(['"cab"']);
    expect(answers('exists x, y { string[x]; z := y + "ab"; x = z; y = (1,); x }')).toEqual([]);
    expect(answers('exists x, y { string[x]; z := y + "ab"; z = x; y = (1,); x }')).toEqual([]);
    expect(answers('exists x, y { z := y + "ab"; string[x]; x = z; y = (1,); x }')).toEqual([]);
    expect(answers('exists x, y { s: string = y + "ab"; y = (1,); s }')).toEqual([]);
  });

  it("explains the check it runs", () => {
    const messages = run('string["ab"]').events.map((event) => event.message);
    expect(messages).toContain('string holds: "ab" is a string, so the check returns it.');
    expect(run("string[()]").events.map((event) => event.message)).toContain(
      "string holds: () is a string, so the check returns it.",
    );
  });

  it("parses as a reserved built-in", () => {
    expect(parse("string")).toMatchObject({ kind: "builtin", name: "string" });
    expect(() => parse("string := 1")).toThrow();
  });
});

describe("arithmetic and comparisons on characters", () => {
  it.each([
    ["'a' + 1", "+ only accepts integers, not characters."],
    ["'a' < 'b'", "< only accepts integers, not characters."],
    ["'a' * 'a'", "* only accepts integers, not characters."],
    ['"a" + 1', "+ adds two integers or appends two tuples, not one of each."],
  ])("%s is stuck: %s", (source, message) => {
    const result = run(source);
    expect(result.status).toBe("stuck");
    expect(JSON.stringify(result.snapshot)).toContain(message);
  });

  it("a character cannot be applied", () => {
    expect(run("'a'[0]").status).toBe("stuck");
  });
});

describe("inference with characters", () => {
  const inferred = (source: string) => {
    const program = parse(source);
    const info = infer(program).info(program);
    return info === undefined ? null : { shape: info.shape, count: info.count };
  };
  it.each([
    ["char['a']", "char", { min: 1, max: 1 }],
    ["int['a']", "none", { min: 0, max: 0 }],
    ["char[3]", "none", { min: 0, max: 0 }],
    ["'a' = 'a'", "char", { min: 1, max: 1 }],
    ["'a' = 'b'", "none", { min: 0, max: 0 }],
    ['"ab"', "(char, char)", { min: 1, max: 1 }],
    ['"ab" = "ac"', "none", { min: 0, max: 0 }],
    ['tuple["ab"]', "(char, char)", { min: 1, max: 1 }],
    ['string["ab"]', "(char, char)", { min: 1, max: 1 }],
    ["string[()]", "()", { min: 1, max: 1 }],
    ["string[(1, 'a')]", "none", { min: 0, max: 0 }],
    ["string['a']", "none", { min: 0, max: 0 }],
    ["string", "function", { min: 1, max: 1 }],
    // An unknown item may still become a character: the check may hold.
    ["exists y { string[('a', y)] }", "(char, char)", { min: 0, max: 1 }],
    ["exists y { s := string[('a', y)]; y = 1; s }", "none", { min: 0, max: 0 }],
    // A suspended sum's result gets its value from the sum, not from a
    // binding this search checks: the check only decides.
    ['exists y { s := string[y + "ab"]; y = (1,); s }', "[]char", { min: 0, max: 1 }],
    ['exists y { s := string["ab" + y]; y = (1,); s }', "[]char", { min: 0, max: 1 }],
    ['exists y { z := y + "ab"; string[z]; y = (1,); 5 }', "int", { min: 0, max: 1 }],
    [
      'f(a: any) := a + "x"; exists y { s := string[f[y]]; y = (1,); s }',
      "[]char",
      { min: 0, max: 1 },
    ],
    // Through a link between the checked cell and the sum's result, either way round.
    ['exists x, y { string[x]; z := y + "ab"; x = z; y = (1,); x }', "[]char", { min: 0, max: 1 }],
    ['exists x, y { string[x]; z := y + "ab"; z = x; y = (1,); x }', "[]char", { min: 0, max: 1 }],
    ['exists x, y { z := y + "ab"; string[x]; x = z; y = (1,); x }', "[]char", { min: 0, max: 1 }],
    ['exists x, y { s: string = y + "ab"; y = (1,); s }', "[]char", { min: 0, max: 1 }],
  ])("%s has shape %s", (source, shape, count) => {
    const found = inferred(source);
    expect(found?.count).toEqual(count);
    expect(found === null ? null : shapeTextOf(found.shape)).toBe(shape);
  });

  it("keeps a literal to the call it was written in", () => {
    // One analysis of f's body stands for both calls, so neither literal
    // may decide it: f['b'] fails, so the pair may fail.
    const found = inferred("f(c: char) := (c = 'a'); (f['a'], f['b'])");
    expect(found?.count).toEqual({ min: 0, max: 1 });
    expect(answers("f(c: char) := (c = 'a'); (f['a'], f['b'])")).toEqual([]);
    expect(answers("f(c: char) := (c = 'a'); (f['a'] | f['b'])")).toEqual(["'a'"]);
  });
});

/** Verify the function f defined in definitions, holding it to both oracles as verify.machine.test.ts does. */
function checked(definitions: string) {
  const { report, mismatches } = replay(definitions, "f");
  expect(mismatches).toEqual([]);
  expect(grid(definitions, "f").violations).toEqual([]);
  return report;
}

describe("verify with characters", () => {
  it("proves a function that tells one character from the others", () => {
    const report = checked("f(x: char): int := if (x = 'a') then { 1 } else { 2 }");
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a character", "x = 'a'"],
      ["x is a character", "x ≠ 'a'"],
      // The parameter's char rejects the rest: no call.
      ["x is not a character"],
    ]);
  });

  it("finds the one character a function fails on, as the witness", () => {
    const report = checked("f(x: char): int := if (x = 'a') then { fail } else { 1 }");
    expect(report.verdict).toBe("violated");
    const [finding] = report.findings;
    expect(finding?.message).toBe("a function with no effect is <succeeds>, but this one may fail");
    expect(finding?.witness).toBe("'a'");
    // What `x: char` says of every argument is left out of the condition.
    expect(finding?.condition).toEqual(["x = 'a'"]);
  });

  it("knows a skolem fixed to a character is no other", () => {
    expect(checked("f(x: char)<decides> := { x = 'a'; x = 'b' }").verdict).toBe("proved");
    const fixed = checked("f(x: char)<succeeds> := { x = 'a'; x = 'b' }");
    expect(fixed.verdict).toBe("violated");
    // Every character fails: 'a' at the second equation, the rest at the first.
    expect(fixed.findings.map((finding) => finding.witness)).toEqual(["'a'"]);
    // Known not to be 'a', it fails = 'a'; fixed to 'a', it matches 'a' again.
    const again = checked(
      "f(x: char)<succeeds> := if (x = 'a') then { x = 'a'; 1 } else { if (x = 'a') then { fail } else { 2 } }",
    );
    expect(again.verdict).toBe("proved");
    expect(again.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a character", "x = 'a'"],
      ["x is a character", "x ≠ 'a'"],
      ["x is not a character"],
    ]);
  });

  it("draws a witness that is a character not excluded", () => {
    const report = checked(
      "f(x: char)<succeeds> := if (x = 'a') then { 1 } else { if (x = 'b') then { 2 } else { fail } }",
    );
    expect(report.verdict).toBe("violated");
    const [finding] = report.findings;
    expect(finding?.condition).toEqual(["x ≠ 'a'", "x ≠ 'b'"]);
    // The first printable character the disequalities allow.
    expect(finding?.witness).toBe("'c'");
  });

  it("leaves out character assumptions a later one implies", () => {
    const report = checked(
      'f(x: any)<succeeds> := if (x = (\'a\' | "a" | 1)) then { 1 } else { if (x = "b") then { fail } else { 2 } }',
    );
    expect(report.verdict).toBe("violated");
    expect(report.findings.map((finding) => [finding.condition, finding.witness])).toEqual([
      // "x is not a character" stays: no rule drops a kind's denial yet.
      [["x is not a character", "x is a tuple of 1", "x.0 = 'b'"], '"b"'],
    ]);
  });

  it("words a stuck operation on a character skolem as the Machine does", () => {
    const report = checked("f(x: char)<succeeds> := x < 'b'");
    expect(report.verdict).toBe("stuck");
    expect(report.findings.map((finding) => finding.message)).toEqual([
      "declared <succeeds>, but this function may get stuck: < only accepts integers, not characters.",
    ]);
    expect(JSON.stringify(run("f(x: char) := x < 'b'; f['a']").snapshot)).toContain(
      "< only accepts integers, not characters.",
    );
  });

  it("takes a character result of a function type for a known value", () => {
    // A character holds no unknown, as an integer does not, so the world
    // need not distrust it (trustsOpenResult).
    const report = checked("f(g: type{(:char) => :char})<succeeds> := char[g['a']]");
    expect(report.verdict).toBe("proved");
  });

  it("rejects a char range for an argument that may be anything", () => {
    // As for `: int`, the range's check is stuck on a value it rejects (TOfTypeVR).
    const report = checked("f(x: any): char := x");
    expect(report.verdict).toBe("stuck");
    expect(report.findings.map((finding) => [finding.condition, finding.witness])).toEqual([
      [["x is not a character"], "0"],
    ]);
    expect(checked("f(x: char): char := x").verdict).toBe("proved");
  });

  it("asks whether it is a character before which one", () => {
    const report = checked("f(x: any)<decides> := x = 'a'");
    expect(report.verdict).toBe("proved");
    expect(report.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a character", "x = 'a'"],
      ["x is a character", "x ≠ 'a'"],
      ["x is not a character"],
    ]);
  });

  it("matches a string through the tuple question, then each character", () => {
    const definition = 'f(x: any)<decides> := x = "ab"';
    expect(checked(definition).verdict).toBe("proved");
    const succeeds = checked('f(x: any)<succeeds> := x = "ab"');
    expect(succeeds.verdict).toBe("violated");
    expect(succeeds.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a tuple of 2", "x.0 is a character", "x.0 = 'a'", "x.1 is a character", "x.1 = 'b'"],
      ["x is a tuple of 2", "x.0 is a character", "x.0 = 'a'", "x.1 is a character", "x.1 ≠ 'b'"],
      ["x is a tuple of 2", "x.0 is a character", "x.0 = 'a'", "x.1 is not a character"],
      ["x is a tuple of 2", "x.0 is a character", "x.0 ≠ 'a'"],
      ["x is a tuple of 2", "x.0 is not a character"],
      ["x is not a tuple of 2"],
    ]);
    // A witness that is a tuple of characters is written as a string.
    expect(succeeds.findings[0]?.witness).toBe('"aa"');
    // The Machine agrees: "ab" gives one result, anything else none.
    expect(answers(`${definition}; all{f["ab"]}`)).toEqual(['("ab",)']);
    expect(answers(`${definition}; all{f["aa"]}`)).toEqual(["()"]);
    expect(answers(`${definition}; all{f['a']}`)).toEqual(["()"]);
    expect(answers(`${definition}; all{f[(1, 2)]}`)).toEqual(["()"]);
  });

  it("splits on an equation of two characters, as of two integers", () => {
    const decides = checked("f(x: char, y: char)<decides> := x = y");
    expect(decides.verdict).toBe("proved");
    expect(decides.worlds.map((world) => world.assumptions.slice(1))).toEqual([
      ["x is a character", "y is a character", "x = y"],
      ["x is a character", "y is a character", "x ≠ y"],
      ["x is a character", "y is not a character"],
      ["x is not a character"],
      [],
    ]);
    const succeeds = checked("f(x: char, y: char)<succeeds> := x = y");
    expect(succeeds.verdict).toBe("violated");
    // Two different characters, written as the string the pair is.
    expect(succeeds.findings.map((finding) => [finding.condition, finding.witness])).toEqual([
      [["x ≠ y"], '"ab"'],
    ]);
    const equal = checked("f(x: char, y: char)<succeeds> := if (x = y) then { fail } else { 1 }");
    expect(equal.findings.map((finding) => [finding.condition, finding.witness])).toEqual([
      [["x = y"], '"aa"'],
    ]);
    // The Machine agrees with each world.
    expect(answers('f(x: char, y: char)<decides> := x = y; all{f["aa"]}')).toEqual(['"a"']);
    expect(answers('f(x: char, y: char)<decides> := x = y; all{f["ab"]}')).toEqual(["()"]);
  });

  it("carries what an equation of two characters says to later ones", () => {
    // x = y with x = 'a' makes y 'a', which then fails = 'b'.
    const contradiction = checked("f(x: char, y: char)<fails> := { x = y; x = 'a'; y = 'b' }");
    expect(contradiction.verdict).toBe("proved");
    // x ≠ y is kept: asked again, x = y fails at once. Without the
    // disequality the second test would split again and reach the fail.
    const kept = checked(
      "f(x: char, y: char)<succeeds> := if (x = y) then { 1 } else { if (x = y) then { fail } else { 2 } }",
    );
    expect(kept.verdict).toBe("proved");
    expect(kept.worlds).toHaveLength(5);
  });

  it("fails an equation of a character skolem with one known not to be", () => {
    // "Only one is a character": a tuple, or a type, is never a character.
    expect(checked("f(p: char, q: tuple)<fails> := p = q").verdict).toBe("proved");
    expect(checked("f(p: char, q: type)<fails> := p = q").verdict).toBe("proved");
    // Found by the fuzzer: q is no character, so p = q fails, and the call
    // gives no result.
    const definition =
      "f(p: char, q: any)<decides> := if (p = ('a' | 'a')) then { q = 'z'; 'a' } else { p = q; p }";
    expect(checked(definition).verdict).toBe("proved");
    expect(answers(`${definition}; all{f[('b', ())]}`)).toEqual(["()"]);
    expect(answers(`${definition}; all{f[('b', 'b')]}`)).toEqual(['"b"']);
  });

  it("draws a pinned character as itself, printable or not", () => {
    // The world of if (x = '😀') then { fail }: the facts pin x to U+1F600.
    const character = assume(newWorld("x"), { kind: "is", skolem: ARGUMENT, is: "char" }, true);
    if (character === "unsat") throw new Error("A new skolem may be a character.");
    const pinned = assume(
      character,
      {
        kind: "compare",
        comparison: {
          left: { variable: ARGUMENT, offset: 0n },
          relation: "=",
          right: characterTerm("😀"),
        },
      },
      true,
    );
    if (pinned === "unsat") throw new Error("A character may be '😀'.");
    expect(witnesses(pinned)).toEqual({ kind: "found", arguments: ["'😀'"] });
    const report = checked("f(x: char)<succeeds> := if (x = '😀') then { fail } else { 1 }");
    expect(report.findings.map((finding) => finding.witness)).toEqual(["'😀'"]);
  });

  it("keeps any character possible, not only printable ones", () => {
    const report = checked("f(x: char)<succeeds> := if (x = 'é') then { fail } else { 1 }");
    expect(report.findings.map((finding) => [finding.condition, finding.witness])).toEqual([
      [["x = 'é'"], "'é'"],
    ]);
  });

  it("never equates a character with an integer, in tuples too", () => {
    expect(checked('f(x: any)<fails> := { x = "ab"; x = (97, 98) }').verdict).toBe("proved");
    expect(answers('"ab" = (97, 98)')).toEqual([]);
    expect(checked("f(x: char, n: int)<fails> := x = n").verdict).toBe("proved");
  });
});

describe("verify with the string type", () => {
  it("proves a range met by a tuple of character skolems", () => {
    const report = checked("f(x: char, y: char)<succeeds>: string := (x, y)");
    expect(report.verdict).toBe("proved");
  });

  it("asks of a skolem item whether it is a character, as char does", () => {
    const report = checked("f(x: any)<decides>: string := (x, 'a')");
    // The range's check is stuck on a non-character x, as for `: char`.
    expect(report.verdict).toBe("stuck");
    expect(report.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a character"],
      ["x is not a character"],
    ]);
    expect(report.findings.map((finding) => [finding.condition, finding.witness])).toEqual([
      [["x is not a character"], "0"],
    ]);
  });

  it("checks each item of a skolem tuple of known length", () => {
    const report = checked('f(x: any)<decides>: string := if (x = (_, _)) then { x } else { "" }');
    expect(report.verdict).toBe("stuck");
    expect(report.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a tuple of 2", "x.0 is a character", "x.1 is a character"],
      ["x is a tuple of 2", "x.0 is a character", "x.1 is not a character"],
      ["x is a tuple of 2", "x.0 is not a character"],
      ["x is not a tuple of 2"],
    ]);
  });

  it("fails on a skolem item known not to be a character before splitting on another", () => {
    const report = checked("f(x: any)<fails> := { x = (_, _); int[x[1]]; string[x] }");
    expect(report.verdict).toBe("proved");
    // No world asks whether x.0 is a character: x.1 is an integer.
    expect(report.worlds.map((world) => world.assumptions)).toEqual([
      ["x is a tuple of 2", "x.1 is an integer"],
      ["x is a tuple of 2", "x.1 is not an integer"],
      ["x is not a tuple of 2"],
    ]);
  });

  it("gives up on a skolem tuple of unknown length, which may hold anything", () => {
    for (const [definition, shown] of [
      ["f(x: string)<decides> := x", "x"],
      ["f(x: any)<decides> := string[x]", "x"],
      // A callee's declared range is skolemised: its result is such a tuple.
      ['g(x: int): string := "hi"; f(x: int)<succeeds> := g(x)', "g[x]"],
    ] as const) {
      const report = checked(definition);
      expect(report.verdict).toBe("inconclusive");
      expect(report.inconclusive.map(inconclusiveText)).toEqual([
        `Verify does not model string of a tuple of unknown length (${shown}).`,
      ]);
    }
    // The function's own ascription forgets its value for a skolem too.
    expect(checked('f(x: int)<succeeds> := { s: string = "ab"; s }').verdict).toBe("inconclusive");
    // What is not a tuple fails the check, as in a run.
    expect(checked("f(x: string)<decides> := x").worlds.map((world) => world.assumptions)).toEqual([
      ["x is a tuple"],
      ["x is not a tuple"],
    ]);
  });
});
