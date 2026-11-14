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
      The VC paper defines its calculus through rewrite rules that may fire anywhere, in any order.
      That is a fine way to specify a language, but it doesn't help much when we want to step
      through a program and see what happens. So funl runs programs on an abstract machine instead,
      with explicit branches, each one having a store and an ordered list of pending tasks. In this
      part we'll take a short tour of its 4 ideas. All the figures are the real machine, recorded
      step by step.
    </>
  ),
  sections: [
    {
      id: "core",
      title: "A dozen core forms",
      body: (
        <>
          <p>
            First, the parser gets rid of everything that is just notation. What reaches the machine
            is the <T k="core" />, which is close to the calculus of the VC paper
          </p>
          <Listing
            grammar
            code={`atom ::= integer
       | variable
       | (atom, …)
       | (pattern) => expression    // each name written x: any

expression ::= atom
             | exists variable { expression }
             | atom = expression
             | expression ; expression
             | expression | expression
             | fail
             | all { expression }
             | one { expression }
             | check<fx> { expression }
             | if (expression) then { expression } else { expression }
             | for (expression) { expression }
             | atom + atom
             | atom < atom          // and the other operators
             | atom[atom]
             | var x := expression { expression }
             | set x = expression`}
          />
          <p>
            Operands are atoms, which means compound ones have to be named first (this is known as{" "}
            <T k="anf">A-normal form</T>). Everything else we saw in Part I is rewritten into this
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
                <code key="b">(x': any) =&gt; exists x {"{ x = int[x']; e }"}</code>,
              ],
              [
                <code key="a">(x: any) =&gt; e</code>,
                <span key="b">
                  <code>(x: any) =&gt; e</code>, with no call to <code>any</code>
                </span>,
              ],
              [
                <code key="a">(x) =&gt; e</code>,
                <span key="b">
                  <code>('1: any) =&gt; {"{ '1 = x; e }"}</code>, where <code>'1</code> is the
                  argument
                </span>,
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
            The unifying idea here is matching, and it's taken from Verse. A parameter, the left of{" "}
            <code>:=</code> and a type annotation are all terms matched against a value, and the
            parser compiles each match into equations at the start of the body. In fact, the machine
            never learns that types exist. (The parser does keep one boundary: the parameter's
            matches stay outside the function's claim, so verify doesn't count an argument they
            reject as a call. Part III comes back to it.)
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
            A <T k="branch" /> owns 3 things: a <T k="store" />, an ordered list of{" "}
            <T k="task">tasks</T>, and a result variable. When we run a task we replace it with
            smaller ones, until only primitive operations remain. You may expect to find a value
            stack or some continuation somewhere. There is none. Instead, every task carries a{" "}
            <T k="destination" />, and finishing a task just means unifying its value with that
            destination.
          </p>
          <Listing
            label="the evaluator's one entry point"
            code={`evaluate(expression, environment, destination)

// x + 1  with destination d   becomes   arithmetic(+, x, 1) → d
// a = e  with destination d   becomes   evaluate(e) → a ;  unify(a, d)
// a; b   with destination d   becomes   evaluate(a) → fresh ;  evaluate(b) → d`}
          />
          <p>
            This is what makes waiting cheap. A task whose operands are unknown just stays in the
            list, in place. We scan the list from left to right, run the first task that can run,
            and after any binding we look at the blocked ones again. Nothing is captured, and
            nothing is resumed by a callback.
          </p>
          <Fig
            caption={
              <>
                The state of the machine after each key event. Each column is a branch: first its
                bindings (<code>?</code> is unbound), then its pending tasks in order. A greyed task
                is waiting, with the reason beside it. Step through the first program and watch what
                happens to the addition.
              </>
            }
          >
            <MachineFilm only={[0, 1]} />
          </Fig>
          <p>
            The only expensive operation is the fork, and it's not a subtle one: we replace the
            branch by one child per alternative, and each child gets its own copy of the store map
            and of every pending task (including the suspended ones). Values and syntax are
            immutable, so they are shared. From then on, no child can see a sibling.
          </p>
          <Aside label="theory">
            In the VC paper, a choice floats outward through its context by rewrite rules, until it
            reaches a <code>one</code> or an <code>all</code>. Copying the pending work into each
            child is the same rule, done in one step.
          </Aside>
        </>
      ),
    },
    {
      id: "order",
      title: "What does order mean?",
      body: (
        <>
          <p>
            We said in Part I that results come out in the order the alternatives were written. But
            we've just seen that work runs out of order. So how do we keep the results ordered? With
            one rule: a choice may fork only when no earlier pending task could still introduce a
            choice of its own. An unresolved call is such a task.
          </p>
          <Run id="constrainedSum">
            Here the fork is free to go: the only earlier work is an addition, and an addition can
            never fork.
          </Run>
          <Listing
            label="a fork that has to wait"
            code={`exists f, a, b {
  a = f[0];              // f unknown: this call might fork
  b = (10 | 20);         // so this choice may not overtake it
  f = ((ignored)<iterates> => (1 | 2));
  (a, b)
}
// (1, 10) | (1, 20) | (2, 10) | (2, 20), f's choice outermost`}
          />
          <p>
            There is a second scheduling rule, and it exists for programs that run backwards. Take{" "}
            <code>append</code> from Part I. We call it with both lists unknown, only the result{" "}
            <code>w</code> is known:
          </p>
          <Run id="append">
            The run ends with 3 answers and 1 failed branch. Keep an eye on that failed branch,
            we'll come back to it.
          </Run>
          <p>
            With a plain depth-first, leftmost order this program would never end. Why? Let's go
            step by step. The equation <code>w = append[a, b]</code> can't compare anything until
            the call gives a result. And the result of the second alternative is{" "}
            <code>(h, append[t, ys])</code>, which needs the recursive call first. So at each level
            the comparison with <code>w</code> stays behind, waiting, while the machine goes on to
            the next call, which forks again:
          </p>
          <Listing
            label="a plain leftmost order, level by level"
            code={`a = ()                  // result b: compared with w, 1st answer
a = (h1, t1)            // result (h1, ?): waits for the next call
  t1 = ()               // result (h1, b): 2nd answer
  t1 = (h2, t2)         // result (h1, (h2, ?)): waits again
    t2 = ()             // result (h1, (h2, b)): 3rd answer
    t2 = (h3, t3)       // 3 elements or more, but w has only 2
      t3 = ()           // complete at last: compared with w, fails
      t3 = (h4, t4)     // 4 or more ... and so on, forever`}
          />
          <p>
            We get our 3 answers, but the search doesn't stop there. Nobody told the machine that{" "}
            <code>w</code> has only 2 elements. The last alternative keeps building longer lists, a
            list is rejected only once it's complete, and there is always a longer one to try.
          </p>
          <p>
            But observe that the machine already had what it needed to give up. At the 3rd level,
            the waiting comparison says that the rest of <code>w</code>, which is <code>()</code>,
            must be a pair. No call is needed to see that this fails. So here is the rule: before a
            fork, we try the later work that <em>cannot</em> fork (unifications, arithmetic,
            comparisons) on a scratch copy of the branch. If that fails on the copy, it would fail
            in every child as well, so the branch fails right away without forking. That's the
            failed branch we saw under the answers: <code>()</code> against a pair, at the 3rd
            level.
          </p>
          <p>
            You may wonder if this is cheating. It's not: the rewrite rules may fire in any order,
            so trying the checks first is an admissible strategy, not a change of meaning.
          </p>
          <p>
            One thing the scheduler is not, though, is <T k="normalizing" />. Leftmost-first means
            that endlessly runnable work on the left starves everything to its right, including a
            failure. For example:
          </p>
          <Listing
            code={`loop := (u: any) => loop[u];
loop[()];
fail            // never reached: the run ends at its step budget, not in failure`}
          />
          <Aside label="a deliberate trade">
            A fair scheduler would interleave the tasks and find the failure. But then the steps in
            the trace would no longer follow the order of the source code. We keep the source order
            here, so a step stays predictable from the code.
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
            <code>check</code> all work the same way. We start a child machine with its own branches
            and stores, and at each step of the outer machine we advance the child by one step. When
            the child settles, the task is replaced by its outcome.
          </p>
          <p>
            Where does the rigid rule of Part I come from? The store of the child imports the
            enclosing variables as <T k="rigid" /> proxies. Inner equations can read a proxy, and
            alias a local to it, but an equation that would bind one blocks. Before each retry we
            copy the newly arrived outer bindings inward, and that's what wakes the search up. On
            the way out, the local cells of a result are copied into the enclosing store with fresh
            identities.
          </p>
          <Fig
            caption={
              <>
                Nested searches show up inside the branch that runs them. In the first program,
                watch <code>x</code> inside the <code>all</code>: it stays <code>?</code> until the
                outer branch binds it. In the second one, <code>one</code> never starts its third
                alternative.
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
          <Aside label="if and for in VC">
            The VC paper actually defines <code>if</code> and <code>for</code> by translation into{" "}
            <code>one</code>, <code>all</code> and lambdas. We keep them as constructs here, so that
            the debugger shows a condition holding or failing and not the plumbing of the encoding.
            The results are the same.
          </Aside>
        </>
      ),
    },
    {
      id: "heap",
      title: "The heap takes turns",
      body: (
        <>
          <p>
            The <T k="heap" /> lives in the store of each branch, just like the bindings. So a fork
            copies it, and the writes of a failed branch vanish with the branch. In other words, we
            get rollback for free. The part that needs some work is the other half of the semantics:
            an alternative must see the writes of the successful alternatives <em>before</em> it.
          </p>
          <p>
            We still fork eagerly. But a read or a write in a branch waits until every branch before
            it in the same search has either succeeded or failed. Then the branch takes the heap of
            the nearest earlier success and goes on. Pure work in later alternatives is not held
            back though.
          </p>
          <Fig
            caption={
              <>
                Here we have 3 alternatives and one var. Each <code>set</code> waits for the
                alternative on its left, and the heap row shows what each branch then starts from.
              </>
            }
          >
            <MachineFilm only={[3]} />
          </Fig>
          <p>
            If you come from Haskell, you may wonder which monad this is. There are 2 usual ways to
            mix state with nondeterminism, and it's neither of them. In <code>StateT s []</code>,
            i.e. <code>s -&gt; [(a, s)]</code>, the state lives <em>inside</em> each alternative:
            every alternative starts from its own copy of the state at the fork, so nothing an
            alternative writes is seen by the others (failed or not). In{" "}
            <code>LogicT (State s)</code> it's the other way around. There is one state{" "}
            <em>under</em> the whole search, threaded through the alternatives in order, so each one
            sees what the previous one wrote. But backtracking doesn't undo anything there, so the
            writes of a failed alternative stay. funl takes one half from each:
          </p>
          <Table
            head={["Model", "An alternative starts from", "A failed alternative's writes"]}
            rows={[
              [<code key="1">StateT s []</code>, "the state at the fork", "dropped"],
              [<code key="2">LogicT (State s)</code>, "the state the previous one left", "kept"],
              ["funl", "the state the previous success left", "dropped"],
            ]}
          />
          <Aside label="in VC">The VC paper takes the same 2 halves.</Aside>
          <p>
            Searches commit heaps the same way they commit bindings. <code>one</code> and a holding{" "}
            <code>if</code> condition pass the heap of their winner to the enclosing branch,{" "}
            <code>all</code> passes the heap of its last success, and <code>for</code> commits each
            success before running its body, so the next alternative of the condition sees what the
            body wrote.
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
            We keep those 4 statuses separate on purpose. Hitting the budget doesn't mean the
            program has failed, and the same goes for a stuck branch. Also, answers are published
            only up to the first unresolved branch. The reason is that if an earlier alternative is
            stuck, a later one that has finished is visible in the debugger but is not reported as
            an answer, since the stuck one might still produce results that belong before it.
          </p>
          <p>
            Finally, execution is deterministic and the machine can copy itself. The debugger
            exploits this twice: it shows what the next step <em>will</em> do by running it on a
            copy, and it travels back in time by replaying from the start.
          </p>
        </>
      ),
    },
  ],
};
