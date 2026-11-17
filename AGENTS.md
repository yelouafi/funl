# Project

funl is an exploratory programming language project inspired by Verse. The goal is a small, runnable browser demo for exploring its ideas, rather than a complete Verse implementation.

# Collaboration

- The user is primarily a programmer with some PL theory knowledge, including type systems and basic semantics. They know Haskell and laziness, but are new to functional logic programming.
- Explain unfamiliar concepts through small programs and concrete execution examples. Introduce terminology as needed; do not assume familiarity with functional logic programming.
- Favor minimal, incremental experiments. Make semantic choices and departures from Verse explicit, and discuss significant design choices before committing to them.
- Every departure from Verse (Essential Verse, the authors' calculus and rewriter) needs the user's approval before it lands, however small or internal, including lowering shortcuts, missing rules and "same results" simplifications. Present the departure, what Verse does, and why, and wait for a yes. Agents and reviewers report departures; they never adopt one on their own.
- Exception: a departure that goes beyond Verse's limitations, modelling what Verse leaves unmodelled or only assumes (for example, verify reasoning about tuples of unknown length), is pre-approved. Still record it in `docs/departures.md` and name it when reporting the work. Changing behaviour that Verse defines still needs approval.
- Use the references in `README.md` when investigating Verse semantics (local copies of the papers, slides and notes may sit in `docs/verse/`, which is not tracked). Distinguish documented behavior from our own design experiments.
- Keep implementation choices focused on the browser demo; avoid premature infrastructure or abstractions.

# Code style

- Optimize for human readability: descriptive names, small cohesive modules, explicit control flow, and comments explaining semantic decisions rather than restating code.
- Use strict TypeScript, including checked indexed access and exact optional properties. Model alternatives with discriminated unions and handle them exhaustively.
- Avoid `any`, non-null assertions, unchecked casts, and suppressed type errors. Validate boundaries and narrow types instead.
- Prefer plain data and functions. Keep syntax and runtime values immutable; confine mutation to explicitly owned machine and branch state.
- Use sensible defaults and a small dependency surface. Add abstractions when concrete repetition or a semantic requirement justifies them.
- Preserve ordered choice, branch isolation, and the distinction between failure, suspension, and execution limits. Document deliberate differences from the Verse references.
- Use the project-local Vite+ commands for formatting, linting, tests, and builds, and the pinned native TypeScript compiler for type checking. Keep dependency versions reproducible in the lockfile.
- Test observable language behavior with small manual AST programs, especially interactions between features. Run `npm run check`, `npm test`, and `npm run build` after semantic changes.
- Build the UI with React and CSS Modules, using shared CSS variables and Base UI for interactive primitives. Keep machine execution in the worker and UI selections in React. Verify affected browser flows and responsive layouts after UI changes.
- Keep the UI compact and tool-like: prioritize code, state, and trace; use short labels and contextual diagnostics. Avoid marketing headlines, decorative cards, and persistent explanatory prose.
- The guide (`src/learn/`) is the exception: it is prose for reading, written in the author's voice. Follow `docs/guide-voice.md` for any text there, and check every claim against the implementation.

# verification

Review with a Fable agent (model "fable", effort "medium"): ask for design critique and for adversarial repros checked against the Machine, and resume the same agent for each round until it finds nothing.
