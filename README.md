# funl

An exploration project to implement a PL using verse ideas

https://github.com/augustss/verse-semantics

## Browser debugger

The React debugger uses CSS Modules and Base UI tabs. Choose one of the four
example programs, then Step through execution or Run with a bounded step budget.
Inspect branches in result order, variable bindings, suspended tasks, and the
execution trace. Reset starts the selected example again; switching examples
starts a fresh session.

```sh
npm ci
npm run dev
```

Open the local URL printed by Vite+. The programs are predefined ASTs, with
read-only source notation for reference; an editable parser is a later step.
Execution happens in a Web Worker, so the UI stays separate from machine state.
Reset terminates and recreates the worker. Run budgets are resumable.

## The abstract machine

The interpreter runs manually constructed core ASTs. It supports ordered choice,
failure, logical variables, tuple unification, suspension, integer primitives,
closures, and tuple indexing with unknown indices. The runtime has no Node or DOM
dependencies and can also run independently of the browser debugger.

Use Node 24.11+ (Node 22.18+ is also supported) and npm:

```sh
npm ci
npm run demo
npm test
npm run check
npm run build
```

`npm run demo` traces the suspended addition in the constrained-sum example and
prints results for four programs. `npm run build` produces the application in
`dist/` and the standalone ES module in `dist/library/funl.js`. Use
`npm run preview` to inspect the production application, or `npm run build:lib`
to build only the machine library.

The toolchain is pinned to Vite+ 1.5.0 and native TypeScript 7.1.0-beta. The native
compiler is distributed as `typescript` and invoked with `tsc`; a separate Go
installation is unnecessary. Vite+ supplies the formatter, linter, and test runner.
The npm overrides align Vite/Vitest with Vite+ and explicitly select the requested
TypeScript beta, which ordinary stable peer ranges exclude.

## Try a manual AST

```ts
import { ast, Machine } from "./src/index.ts";

const x = ast.variable("x");
const program = ast.letIn("x", ast.choice(ast.integer(1), ast.integer(2)), ast.tuple(x, x));

const machine = new Machine(program);
const result = machine.run();
console.log(result.answers.map((answer) => answer.text));
// ["(1, 1)", "(2, 2)"]
```

`machine.step()` performs one transition; `machine.snapshot()` exposes bindings,
pending work, and suspension reasons. `machine.run(maxSteps)` runs with a bounded,
resumable budget and returns the trace. Failure, stuck computation, and exhausted
budgets remain distinct.

Start with [the examples](src/examples.ts), [the semantic tests](src/machine.test.ts),
and [the machine design](docs/machine.md).
