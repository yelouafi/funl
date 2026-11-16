import type { ReactNode } from "react";
import { Aside } from "./parts.tsx";
import type { Part } from "./parts.tsx";
import { T } from "./Term.tsx";

/** The original material: the VC paper, the lectures, and the reference rewriter. */
const vcPaper = "https://simon.peytonjones.org/verse-calculus/";
const lectures = "https://simon.peytonjones.org/oplss-26/";
const rewriter = "https://github.com/augustss/verse-semantics";
const departures = "https://github.com/yelouafi/funl/blob/main/docs/departures.md";
const featureMap = "https://github.com/yelouafi/funl/blob/main/docs/feature-map.md";

/** An idea, linked to the section of the guide that teaches it. */
function Idea({ to, children }: { readonly to: string; readonly children: ReactNode }) {
  return (
    <a href={`#/${to}`}>
      <strong>{children}</strong>
    </a>
  );
}

export const intro: Part = {
  id: "intro",
  kicker: "Intro",
  title: "What funl is",
  sections: [
    {
      id: "what",
      title: "Not a new language",
      body: (
        <>
          <p>
            funl is <strong>not a new language</strong>, and not an implementation of Verse. It's a
            small, runnable version of the ideas of Verse, made so that we can try them in a
            browser, with a machine you can step through, a verifier whose worlds you can watch, and
            programs you can edit. The original material is the reference:{" "}
            <a href={vcPaper}>the VC paper</a>, the <a href={lectures}>lecture notes and slides</a>{" "}
            of Simon Peyton Jones, and the <a href={rewriter}>reference rewriter</a>.
          </p>
          <p>Here are the ideas, each linked to the section that teaches it:</p>
          <ul>
            <li>
              <Idea to="tour/equations">Logic variables and equations.</Idea> <code>=</code>{" "}
              constrains an unknown, it doesn't assign it.
            </li>
            <li>
              <Idea to="tour/choice">Choice.</Idea> An expression gives zero, one or many results.
            </li>
            <li>
              <Idea to="tour/choice">Failure as control flow.</Idea> There are no booleans, and a
              failed test just removes a branch.
            </li>
            <li>
              <Idea to="tour/types">Types are functions.</Idea> <code>int[x]</code> gives back{" "}
              <code>x</code> or fails, so <code>int</code> is a <T k="partialIdentity" />.
            </li>
            <li>
              <Idea to="tour/patterns">Everything is an expression,</Idea> types and patterns
              included. A parameter is an expression matched against the argument.
            </li>
            <li>
              <Idea to="verifier">A verifier, not a type checker.</Idea> It runs each function on an
              unknown argument, and splits the run into worlds each time a test depends on it, to
              check that the function gives as many results as it declares.
            </li>
          </ul>
        </>
      ),
    },
    {
      id: "verses",
      title: "Three things called Verse",
      body: (
        <>
          <ul>
            <li>
              <strong>
                The <T k="vc">Verse Calculus</T> (VC)
              </strong>{" "}
              is the core calculus of the <a href={vcPaper}>ICFP 2023 paper</a>, a lambda calculus
              with logic variables, equations and choice.
            </li>
            <li>
              <strong>
                <T k="essentialVerse" />
              </strong>{" "}
              is the authors' later language, grown out of VC with 2 ways to call a function,
              effects that a verifier checks, and parameters that are patterns. Its implementation
              is the <a href={rewriter}>reference rewriter</a>. Simon Peyton Jones's{" "}
              <a href={lectures}>OPLSS 2026 lectures</a> teach it as MaxVerse, in 3 layers (Source,
              Essential and Core Verse), and it's still a work in progress. funl follows it, and{" "}
              <strong>in this guide, Verse means Essential Verse</strong>.
            </li>
            <li>
              <strong>Shipped Verse</strong> is the language Epic Games released in Unreal Editor
              for Fortnite, ShipVerse in the lectures. It's what engineers use in production today,
              and for now it's a different language, much closer to the object-oriented languages
              you may know. The programs of this guide are not UEFN programs.
            </li>
          </ul>
          <Aside label="beyond Verse">
            funl also has references (from the VC paper's Appendix F), vars built on them, and
            shipped Verse's heap effects (<code>&lt;reads&gt;</code> and so on), which funl parses
            but doesn't check.
          </Aside>
          <Aside label="departure">
            funl's built-in <code>type</code> comes from shipped Verse. Verse has none, and writes a
            type parameter <code>t: any</code>.
          </Aside>
        </>
      ),
    },
    {
      id: "differs",
      title: "Where funl differs, and what's next",
      body: (
        <p>
          The guide marks the departures it meets in the margin. All of them are listed in{" "}
          <a href={departures}>docs/departures.md</a>, and what funl lacks in{" "}
          <a href={featureMap}>docs/feature-map.md</a>. After this intro,{" "}
          <a href="#/tour">Part I</a> teaches the language, <a href="#/machine">Part II</a> the
          machine that runs it, and <a href="#/verifier">Part III</a> the verifier.
        </p>
      ),
    },
  ],
};
