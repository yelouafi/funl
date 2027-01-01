// What the fast checker answered in earlier runs, kept in a file. After a small change to a program
// most questions are the same as before, so a run goes on where the last one stopped.
//
// Nothing here is trusted: it only helps the search, and what the search finds is approved afresh.
import { createHash } from "node:crypto";
import { appendFileSync, mkdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { dirname } from "node:path";

export interface Memory {
  recall(question: string): string | undefined;
  keep(question: string, answer: string): void;
  /** Start afresh, as something that was kept turned out to be wrong. */
  forget(): void;
}
const mostBytes = 100_000_000;
const digest = (text: string | Buffer): string =>
  createHash("sha256").update(text).digest("base64url");

/**
 * Each line is the digest of a question, that of the rest of the line, and the answer. A line that was
 * damaged, as by two runs that write at once, is left out. The first line says which checker answered.
 */
export function memoryIn(path: string, checkerPath: string): Memory {
  const version = `${digest(readFileSync(checkerPath))} with sums`;
  const answers = new Map<string, string>();
  const [first, ...lines] = linesOf(path);
  const startAfresh = (): void => {
    answers.clear();
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, `${version}\n`);
  };
  if (first === version) {
    // A run that was stopped may have left half a line at the end, which has no end of line.
    for (const line of lines.slice(0, -1)) {
      const [, key, sum, answer] = /^(\S+) (\S+) (.*)$/.exec(line) ?? [];
      if (key === undefined || answer === undefined || sum !== digest(`${key} ${answer}`)) continue;
      answers.set(key, answer);
    }
    if (lines.at(-1) !== "") appendFileSync(path, "\n");
  } else startAfresh();
  return {
    recall: (question) => answers.get(digest(question)),
    keep: (question, answer) => {
      const key = digest(question);
      answers.set(key, answer);
      appendFileSync(path, `${key} ${digest(`${key} ${answer}`)} ${answer}\n`);
    },
    forget: startAfresh,
  };
}
function linesOf(path: string): readonly string[] {
  if ((statSync(path, { throwIfNoEntry: false })?.size ?? Infinity) > mostBytes) return [];
  return readFileSync(path, "utf8").split("\n");
}
