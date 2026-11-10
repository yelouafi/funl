import { MachineFilm } from "./MachineFilm.tsx";
import { Aside, Fig, Listing, Pair, Table } from "./parts.tsx";
import type { Part } from "./parts.tsx";
import { Run } from "./Runnable.tsx";
import { T } from "./Term.tsx";

export const runner: Part = {
  id: "machine",
  kicker: "Part II",
  title: "The machine",
  lede: (
    <>
      The paper defines Verse by rewrite rules that may fire anywhere, in any order. That is a fine
      specification and a poor debugger. funl runs programs on an abstract machine instead: explicit
      branches, each with a store and an ordered list of pending tasks. This part is a short tour of
      its four ideas. The figures are the real machine, recorded step by step.
    </>
  ),
  sections: [
    {
      id: "core",
      title: "A dozen core forms",
      body: (
        <>
          <p>
            The parser removes everything that is notation. What reaches the machine is the{" "}
            <T k="core" />, close to the calculus of the paper:
          </p>
          <Listing
            code={`atom ::= integer | variable | (atom, …) | pattern => expression

expression ::= atom
             | exists variable { expression }
             | atom = expression
             | expression ; expression
             | expression | expression  |  fail
             | all {e} | one {e} | check<fx> {e}
             | if (e) then {e} else {e} | for (e) {e}
             | atom + atom | atom < atom | …
             | atom[atom]
             | var x := e { e } | set x = e`}
          />
          <p>
            Operands are atoms, so compound ones are named first, which is{" "}
            <T k="anf">A-normal form</T>. Everything else in Part I is a rewrite into this:
          </p>
          <Table
            head={["Surface", "Core"]}
            rows={[
              [
                <code key="a">x := e; rest</code>,
                <code key="b">exists x {"{ x = e; rest }"}</code>,
              ],
              [
                <code key="a">x: t; rest</code>,
                <code key="b">exists x, x' {"{ x = t[x']; rest }"}</code>,
              ],
              [
                <code key="a">(x: int) =&gt; e</code>,
                <code key="b">x' =&gt; exists x {"{ x = int[x']; e }"}</code>,
              ],
              [<code key="a">f(x)</code>, <code key="b">check&lt;succeeds&gt; {"{ f[x] }"}</code>],
              [<code key="a">f(g(x))</code>, <code key="b">$1 := g(x); f($1)</code>],
              [
                <code key="a">var x := e; … x …</code>,
                <code key="b">var x := e {"{ … read[x] … }"}</code>,
              ],
              [
                <code key="a">type{"{(:int) => :int}"}</code>,
                "a function that wraps its argument in a contract",
              ],
            ]}
          />
          <Aside label="in the debugger">
            The Core checkbox above the source shows this form for any example, with the same
            highlighting as the source.
          </Aside>
          <p>
            Matching is the unifying idea, taken from Essential Verse. A parameter, the left of{" "}
            <code>:=</code>, and a type annotation are all terms matched against a value, and the
            parser compiles each match into equations at the start of the body. The machine never
            learns that types exist.
          </p>
        </>
      ),
    },
    {
      id: "tasks",
      title: "Branches, tasks, destinations",
      body: (
        <>
          <p>
            A <T k="branch" /> owns three things: a <T k="store" />, an ordered list of{" "}
            <T k="task">tasks</T>, and a result variable. Running a task replaces it with smaller
            ones until only primitive operations remain. There is no value stack and no
            continuation. Every task carries a <T k="destination" /> instead, and finishing a task
            means unifying its value with that destination.
          </p>
          <Listing
            label="the evaluator's one entry point"
            code={`evaluate(expression, environment, destination)

// x + 1  with destination d   becomes   arithmetic(+, x, 1) → d
// a = e  with destination d   becomes   evaluate(e) → a ;  unify(a, d)
// a; b   with destination d   becomes   evaluate(a) → fresh ;  evaluate(b) → d`}
          />
          <p>
            This is what makes waiting cheap. A task whose operands are unknown simply stays in the
            list, in place. The scheduler scans left to right, runs the first task that can run, and
            after any binding looks at the blocked ones again. Nothing is captured, nothing is
            resumed by callback.
          </p>
          <Fig
            caption={
              <>
                The machine's state after each key event. Each column is a branch: its bindings (
                <code>?</code> is unbound), then its pending tasks in order. A greyed task is
                waiting, with the reason beside it. Step through the first program and watch the
                addition.
              </>
            }
          >
            <MachineFilm only={[0, 1]} />
          </Fig>
          <p>
            A fork is the only expensive operation, and it is blunt: the branch is replaced by one
            child per alternative, and each child gets its own copy of the store map and of every
            pending task, including the suspended ones. Values and syntax are immutable, so they are
            shared. From then on no child can see a sibling.
          </p>
          <Aside label="theory">
            In the calculus, choice floats outward through its context by rewrite rules until it
            reaches a <code>one</code> or <code>all</code>. Copying the pending work into each child
            is that rule, done in one step.
          </Aside>
        </>
      ),
    },
    {
      id: "order",
      title: "What order means",
      body: (
        <>
          <p>
            Results must come out in the order the alternatives were written, even though work runs
            out of order. One rule keeps that true: a choice may fork only when no earlier pending
            task could still introduce a choice of its own. An unresolved call is such a task.
          </p>
          <Run id="constrainedSum">
            Here the fork is free to go: the only earlier work is an addition, which can never fork.
          </Run>
          <Listing
            label="a fork that has to wait"
            code={`exists f, a, b {
  a = f[0];              // f unknown: this call might fork
  b = (10 | 20);         // so this choice may not overtake it
  f = (ignored => (1 | 2));
  (a, b)
}
// (1, 10) | (1, 20) | (2, 10) | (2, 20), f's choice outermost`}
          />
          <p>
            The second scheduling rule exists for programs run backwards. Depth-first, leftmost
            order unfolds the recursive call of <code>append</code>, and forks again, before it
            reaches the check that would reject the split. So before a fork, the machine tries the
            later work that <em>cannot</em> fork (unifications, arithmetic, comparisons) on a
            scratch copy of the branch. If that fails on the copy, it would fail in every child, and
            the branch fails at once without forking.
          </p>
          <Run id="append">
            Without the check ahead, this search never ends. The rewrite rules may fire in any
            order, so trying the checks first is an admissible strategy, not a change of meaning.
          </Run>
          <p>
            What the scheduler is not is <T k="normalizing" />. Leftmost-first means endlessly
            runnable work on the left starves everything to its right, including a failure:
          </p>
          <Listing
            code={`loop := u => loop[u];
loop[()];
fail            // never reached: the run ends at its step budget, not in failure`}
          />
          <Aside label="a deliberate trade">
            A fair scheduler would interleave tasks and find the failure. It would also make every
            trace a shuffle. funl keeps source order, so a step is predictable from the code.
          </Aside>
        </>
      ),
    },
    {
      id: "nested",
      title: "A search is a machine inside a task",
      body: (
        <>
          <p>
            <code>all</code>, <code>one</code>, <code>if</code>, <code>for</code> and{" "}
            <code>check</code> all work the same way. The task starts a child machine with its own
            branches and stores, and each step of the outer machine advances the child by one step.
            When the child settles, the task is replaced by its outcome.
          </p>
          <p>
            The child's store imports the enclosing variables as <T k="rigid" /> proxies. Inner
            equations can read a proxy, and alias a local to it, but an equation that would bind one
            blocks. Before each retry the machine copies newly arrived outer bindings inward, which
            is what wakes the search. On the way out, a result's local cells are copied into the
            enclosing store with fresh identities.
          </p>
          <Fig
            caption={
              <>
                Nested searches appear inside the branch that runs them. In the first program, watch{" "}
                <code>x</code> inside the <code>all</code>: it stays <code>?</code> until the outer
                branch binds it. In the second, <code>one</code> never starts its third alternative.
              </>
            }
          >
            <MachineFilm only={[2, 4]} />
          </Fig>
          <Table
            head={["Search", "Schedules", "Settles when", "Gives the branch"]}
            rows={[
              [<code key="1">all</code>, "every alternative", "all have finished", "a tuple"],
              [
                <code key="2">one</code>,
                "only the first unresolved one",
                "one succeeds, or all fail",
                "that value, or failure",
              ],
              [<code key="3">if</code>, "as one", "as one", "which body to run, and its bindings"],
              [
                <code key="4">for</code>,
                "as one, resumed after each body",
                "no alternative is left",
                "a body per success, then a tuple",
              ],
              [
                <code key="5">check&lt;fx&gt;</code>,
                "every alternative",
                "all have finished",
                "the value, or an error if the count is wrong",
              ],
            ]}
          />
          <p>
            <code>if</code> and <code>for</code> are defined in the paper by translation into{" "}
            <code>one</code>, <code>all</code> and lambdas. funl keeps them as constructs so that
            the debugger shows a condition holding or failing, not the plumbing of the encoding. The
            results are the same.
          </p>
        </>
      ),
    },
    {
      id: "heap",
      title: "The heap takes turns",
      body: (
        <>
          <p>
            The <T k="heap" /> lives in each branch's store, like its bindings, so a fork copies it
            and a failed branch's writes vanish with the branch. That gives rollback for free. What
            needs work is the other half of the semantics: an alternative must see the writes of the
            successful alternatives <em>before</em> it.
          </p>
          <p>
            The machine still forks eagerly. But a read or write in a branch waits until every
            branch before it in the same search has succeeded or failed. Then the branch takes the
            heap of the nearest earlier success and proceeds. Pure work in later alternatives is not
            held back.
          </p>
          <Fig
            caption={
              <>
                Three alternatives and one var. Each <code>set</code> waits for the alternative on
                its left; the heap row shows what each branch then starts from.
              </>
            }
          >
            <MachineFilm only={[3]} />
          </Fig>
          <Table
            head={["Model", "An alternative starts from", "A failed alternative's writes"]}
            rows={[
              [<code key="1">StateT s []</code>, "the state at the fork", "dropped"],
              [<code key="2">LogicT (State s)</code>, "the state the previous one left", "kept"],
              ["Verse, funl", "the state the previous success left", "dropped"],
            ]}
          />
          <p>
            Searches commit heaps the same way they commit bindings. <code>one</code> and a holding{" "}
            <code>if</code> condition pass their winner's heap to the enclosing branch;{" "}
            <code>all</code> passes its last success's; <code>for</code> commits each success before
            running its body, so the condition's next alternative sees what the body wrote.
          </p>
          <Pair
            left={{
              label: "a loop that accumulates",
              code: `r := alloc(0);
for (x := (1 | 2 | 3); n := read(r)) {
  m := n + x; write(r, m); n
}`,
            }}
            right={{
              label: "gives",
              code: `(0, 1, 3)

// each round's read sees
// the previous body's write`,
            }}
          />
        </>
      ),
    },
    {
      id: "outcomes",
      title: "Four ways to stop",
      body: (
        <>
          <Table
            head={["Status", "Meaning"]}
            rows={[
              ["complete", "every branch succeeded or failed"],
              [
                "stuck",
                "some branch has pending work and nothing runnable; later answers are withheld",
              ],
              ["error", "a check saw the wrong number of results; every search around it stops"],
              ["limited", "the step budget ran out; the machine can be resumed"],
            ]}
          />
          <p>
            The four are kept apart on purpose. A budget is not a failure, and stuck is not either.
            Answers are published only up to the first unresolved branch: if an earlier alternative
            is stuck, a later one that finished is visible in the debugger but is not reported as an
            answer, because the stuck one might still produce results that belong before it.
          </p>
          <p>
            Execution is deterministic and the machine can copy itself, which the debugger uses
            twice: it shows what the next step <em>will</em> do by running it on a copy, and it
            travels back in time by replaying from the start.
          </p>
        </>
      ),
    },
  ],
};
