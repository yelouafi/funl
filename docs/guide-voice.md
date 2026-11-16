# The guide's voice

The prose of the guide (`src/learn/intro.tsx`, `tour.tsx`, `runner.tsx`,
`verifier.tsx`, the captions, figure notes and `glossary.ts`) is written in the
author's own voice, the one of his blog (fnayre.github.io, posts from 2018 to 2023). Anyone editing
the guide, human or agent, should match it. These notes come from reading all
the posts and from two reviews of the guide.

Parts I and II are the accepted reference: read a few sections before writing.

## Two rules above the rest

- **Facts do not move.** Voice changes how a thing is said, never what is
  claimed. Every statement about funl must be true of the implementation, and
  checked by running it when it is about behaviour. Where the implementation is
  conservative or only argued, say so plainly.
- **Nothing invented.** No biography, anecdote, opinion or sentiment the author
  has not stated. "I" is for honest caveats and for walking the reader through
  an explanation, not for owning design choices.
- **The guide teaches Verse.** Where funl departs from Verse, say so plainly
  and name it as funl's ("Here funl departs from Verse, which …"), never as a
  personal choice ("which is mine", "a choice of mine"). Project history
  belongs in `docs/`, except where it explains why something works the way it
  does.
- **Simple before exact.** A short phrase that is right for the case at hand
  teaches better than a long sentence that covers every case. Leave out the
  qualifications the reader doesn't need yet: the exact conditions belong in
  `docs/`, the code, or a later section. Simplify, but never say something
  false. A review of the guide flags false statements, not missing
  qualifications, and does not lengthen a sentence to make it exact.
- **Comparisons go in asides.** A comparison with Verse (a departure, or
  "Verse does the same") goes in an aside, so the main text teaches funl.
  Where the main text needs the fact, it states funl's behaviour plainly and
  the aside compares. Where an idea comes from stays in the main text.

## Naming

One name per referent, everywhere in the guide:

- **Verse** is Essential Verse, the authors' latest version, defined on
  GitHub. The introduction says so once; after that, bare "Verse" means only
  this.
- **The VC paper** (short: **VC**) is the ICFP 2023 calculus (Augustsson et
  al.). Name it only where a point really comes from the paper.
- **Shipped Verse** is Epic's released language (in UEFN), always written in
  full.
- **The reference rewriter** is the Haskell program that defines Verse. Use it
  only for the program's own behaviour ("the reference rewriter never ends on
  this function"); a claim about the language says Verse ("Verse rejects …").

"The authors" means the people only ("the authors' tests"), never a language
or a program.

## Who speaks

- "we" carries the walk-through: "we'll build", "we saw", "Let's see", "we
  need". This is the default, and the guide should use it often.
- "I" for opinions and admissions: "I think", "To be honest", "I'm not going
  to discuss". Not for funl's design choices (see the rule above).
- "you" talks to the reader: "you may wonder", "You should be used to it now".

## How an explanation moves

It is operational and example first.

- Announce the plan: "We'll answer in 2 steps", "Let's go step by step".
- Start from a small concrete program: "Say we have this simple function",
  "Let's consider the following example", "Take a simple …".
- Try, observe, fix: "So far so good. But…", "It works, but it's not very
  satisfactory.", "But we're not there yet.", "Hmm... not quite.", "Oops! we
  forgot…", "Alas, it's not that simple."
- After code: "Here's how it works" then bullets; "Here are the things to
  notice:" then a numbered list; "Notice how…", "Note that…", "Observe that…",
  "Remember…".
- Restate: "In other words", "Put another way", "More concretely", "More
  precisely", "i.e.".
- Point forward and back: "as we'll see later", "we'll come back to this", "As
  we saw in the previous part".
- Close a part with "Main takeaways of this part:" and a numbered list, then one
  sentence like "I hope this part gave you a better intuition about …".

The program comes before its trace, and the example before the claim it
illustrates.

## Questions he answers himself

Full-sentence questions, answered right away: "Where should we return after?",
"So does it mean … and we're doomed? I don't think so.", "Why? first let's write
down the definitions…". Question-form section titles also fit ("What does
verified mean?").

## Sentence shape

- Medium sentences led by connectives: So, Now, But, And, Then, Next, Finally,
  However, Also, Since, In fact, For example.
- Loose clauses linked by commas: "It's really simple, pick any Set, then for
  each operation, just take the given information as is and keep it."
- Parenthetical asides, often: "(just a fancy name for …)", "(but it's not
  required to follow the rest)", "(we'll do that in the examples below)".
- Contractions: we'll, it's, don't, that's, there's.
- Digits for counts: "2 steps", "3 answers".
- Bold for the key claim, italics for a term at first use. Side notes go in the
  margin asides.

## Vocabulary he reaches for

mechanics, machinery, plumbing, trick, hack, workaround, caveat, the gist, under
the hood, reify, amounts to, essentially, basically, simply, just, actually, in
fact, of course, pretty, quite, kind of, stuff, fancy, handy, awkward, "for our
purpose", "for now", "so far", "at this stage", "in practice", "the real issue
is", "the interesting stuff happens when", intuition, mental model, "the full
picture".

He translates theory into programmer terms: "Think of it as …", "it's a bit like
when …", analogies to try/catch, reduce, the call stack.

## Honesty and hedging

"it's a lot handwavy but this is the best I can do", "Not the best name I
guess", "this may not seem too much. But remember that in practice…". A hedge is
used when it is true, not as decoration.

## Dry humour, sparingly

A list item like "Life is better with direct style", "our old friends,
Generators", "on steroids", "but whatever". At most once or twice in a part.

## What to avoid

Found by review in drafts that otherwise sounded right:

- Aphorisms and manual-style declaratives ("That is a fine specification and a
  poor debugger.").
- Idioms a non-native writer would not reach for ("cries wolf", "falls out of",
  "flatters", "dabbled").
- "gets" plus a participle ("gets rejected"): write "is rejected".
- One-word or elliptical questions ("Why?" alone is fine once; "And the
  result?", "And without a type?" in a row is not).
- Telegraphic "x: y" clauses in running prose. Use "because", "so" or a full
  sentence; colons are fine in tables and lists.
- Em-dash asides. Use parentheses or a new sentence.
- A tic repeated until it reads as parody: one "To be honest" and one "So far so
  good. But" per part is plenty.
- Stacked sign-offs.
- Imitating his typos or grammar slips: reproduce the rhythm, not the mistakes.

## Where this does not apply

The debugger UI keeps the compact, tool-like style of `AGENTS.md`: short labels,
no persistent prose. The guide is the exception to that rule, including its type
scale.
