import { Aside, Listing, Pair, Table } from "./parts.tsx";
import type { Part } from "./parts.tsx";
import { Run } from "./Runnable.tsx";
import { T } from "./Term.tsx";

export const tour: Part = {
  id: "tour",
  kicker: "Part I",
  title: "The language",
  lede: (
    <>
      funl is a small language built on the ideas of Verse: the calculus of the ICFP 2023 paper and
      the authors' later Essential Verse. Three things set it apart from the functional languages
      you know. An expression gives zero, one or many values. Variables are bound by equations, in
      any order. And there are no booleans: an expression succeeds or fails, and that is the control
      flow. Every program below is live. Edit it; it runs again on the real machine.
    </>
  ),
  sections: [
    {
      id: "equations",
      title: "Equations, not assignments",
      body: (
        <>
          <Run id="bind">
            <code>x := e</code> declares <code>x</code> and equates it with <code>e</code>. A
            program's value is the value of its last expression.
          </Run>
          <p>
            That looks like <code>let</code>, and for this program it behaves like one. But{" "}
            <code>:=</code> is sugar for two separate things: <code>exists x</code> brings a{" "}
            <T k="logicVariable" /> into scope, and <code>x = 7</code> is an equation on it. The
            equation is solved by <T k="unification" />. Nothing is ever assigned.
          </p>
          <Pair
            left={{ label: "what you write", code: "x := 7;\nx + 1" }}
            right={{ label: "what it means", code: "exists x {\n  x = 7;\n  x + 1\n}" }}
          />
          <p>
            Because <code>=</code> is an equation, a second one on the same variable is a second
            constraint. If the two cannot both hold, the program has no value. This is{" "}
            <T k="failure" />, the first of the three outcomes a funl program can have.
          </p>
          <Run id="conflict">
            Change the <code>2</code> to <code>1</code>: two equations that agree are fine.
          </Run>
          <Aside label="sequencing">
            <code>a; b</code> runs both and gives the value of <code>b</code>. Both must succeed.
            There is no statement that is not also an expression.
          </Aside>
          <p>
            Equations are symmetric and work through structure. Each side below has a hole the other
            fills.
          </p>
          <Run id="tupleMatch">
            Pattern matching is the special case where one side is fully known. Try{" "}
            <code>(a, 2) = (1, 3)</code>.
          </Run>
        </>
      ),
    },
    {
      id: "choice",
      title: "Choice and failure",
      body: (
        <>
          <p>
            An expression denotes a <em>sequence</em> of values. Most give a sequence of one.{" "}
            <code>fail</code> gives the empty sequence, and <T k="choice">choice</T>,{" "}
            <code>a | b</code>, concatenates.
          </p>
          <Run id="filter">
            <code>x &gt; 1</code> is not a boolean. A comparison gives its left operand when it
            holds and fails otherwise. In sequence, it is a filter.
          </Run>
          <p>
            Read the program as a Haskell list comprehension and you have the semantics:{" "}
            <code>[x * 10 | x &lt;- [1, 2, 3], x &gt; 1]</code>. The rest of the program runs once
            per alternative, each in its own <T k="branch" />, and the answers come out in the order
            the alternatives were written. That order is part of the meaning: <code>one</code> and{" "}
            <code>if</code>, below, depend on which answer is first.
          </p>
          <Run id="pairs">
            Two choices in sequence multiply. Delete the <code>y</code> line and return{" "}
            <code>(x, x)</code>: two answers, not four. A variable is one value per branch.
          </Run>
          <Aside label="theory">
            In the paper's denotational reading an expression is a function from environments to
            sequences of values. <code>|</code> is append, <code>;</code> is the list monad's bind,
            and <code>fail</code> is its zero.
          </Aside>
        </>
      ),
    },
    {
      id: "unknowns",
      title: "Unknowns and waiting",
      body: (
        <>
          <p>
            A declaration scopes over its whole block, and equations are not ordered. So this is a
            program, and it gives 3:
          </p>
          <Run id="forward">
            <code>x + 1</code> cannot run when it is reached. It <T k="suspension">suspends</T>{" "}
            until <code>x</code> is known, then resumes.
          </Run>
          <p>
            Arithmetic and comparisons wait for their operands. They do not solve backwards:{" "}
            <code>x + 1 = 3</code> will not find <code>x</code>. If the operand never arrives the
            branch is <T k="stuck" />, the second outcome. It is not failure. Nothing was
            contradicted; the program asked a question nobody answered.
          </p>
          <Run id="stuck">
            Add <code>x = 4;</code> before the sum, or after it. Either works.
          </Run>
          <p>
            Waiting composes with choice. Below, the sum is requested first, its result is pinned to
            12 second, and only then do candidates for the operands appear.
          </p>
          <Run id="constrainedSum">
            The suspended addition is copied into each of the three alternatives and checks each
            candidate pair when it wakes. Generate-and-test, with the test written before the
            generator.
          </Run>
          <Table
            head={["Outcome", "Meaning", "Looks like"]}
            rows={[
              ["answers", "branches that finished all their work", <code key="a">20 | 30</code>],
              [
                "failure",
                "a branch hit a contradiction; it contributes nothing",
                <code key="f">1 = 2</code>,
              ],
              [
                "stuck",
                "work waits on an unknown nothing will bind",
                <code key="s">exists x {"{ x + 1 }"}</code>,
              ],
            ]}
          />
        </>
      ),
    },
    {
      id: "functions",
      title: "Functions and two ways to call",
      body: (
        <>
          <p>
            A function is <code>parameter =&gt; body</code>. Like any expression its body may fail
            or give several results, so a call may too. Verse makes you say at the call which you
            expect.
          </p>
          <Run id="calls">
            <code>f[x]</code> is the plain call: whatever the body does, the call does.{" "}
            <code>f(x)</code> insists on exactly one result. The third call breaks that promise.
          </Run>
          <p>
            Note what the third call is: an <em>error</em>, not a failure. A failure is a normal
            result that the alternatives around it absorb. An error means the program claimed
            something false, and no search continues past it. Under the hood <code>f(x)</code> is{" "}
            <code>check&lt;succeeds&gt; {"{ f[x] }"}</code>: run the call as a nested search, count
            the results, and insist on one. In Verse proper, this claim is discharged before the
            program runs. Part III is about how.
          </p>
          <p>
            Parameters are logic variables like any other, so a call can be given an unknown and
            constrain it. The function runs backwards.
          </p>
          <Run id="backwards">
            The body's equation <code>x = 7</code> binds the caller's <code>y</code>.
          </Run>
          <Run id="backwardsChecked">
            The same with <code>f(y)</code> is stuck. A check is a search, and a search may not bind
            unknowns from outside it. More on that rule in the next section.
          </Run>
          <p>
            A tuple is also something you can apply: <code>xs[i]</code> indexes it. With an unknown
            index, indexing does the only sensible thing and offers every position.
          </p>
          <Run id="indexAll">This is how you iterate: no bounds, no counter.</Run>
          <Run id="indexReverse">
            And how you search. Constrain the element, read off the index.
          </Run>
          <Aside label="patterns">
            A parameter can be a tuple pattern, <code>(lo, hi) =&gt; …</code>. Several arguments are
            one tuple: <code>f[a, b]</code>. An argument of the wrong shape fails the call.
          </Aside>
        </>
      ),
    },
    {
      id: "searches",
      title: "Searches: all, one, if, for",
      body: (
        <>
          <p>
            So far alternatives only multiply. Four constructs consume them. Each runs its body as a
            nested <T k="search" /> and turns the body's whole sequence of results into one value.
          </p>
          <Run id="all">
            <code>all</code> collects every result into a tuple. No result gives <code>()</code>, so{" "}
            <code>all</code> itself never fails.
          </Run>
          <Run id="one">
            <code>one</code> takes the first result and drops the rest unexplored. No result:{" "}
            <code>one</code> fails.
          </Run>
          <p>
            <code>one</code> <T k="commit">commits</T>. Later constraints cannot reopen what it
            discarded:
          </p>
          <Run id="oneCommits">
            Fails, because <code>one</code> already settled on 1. Put the test inside, as{" "}
            <code>one {"{ y := (1 | 2); y = 2; y }"}</code>, and it decides which answer wins.
          </Run>
          <p>
            <code>if</code> is <code>one</code> applied to a condition. The condition is run for its
            first success, not for a value, and whatever it bound is in scope in <code>then</code>.
          </p>
          <Run id="ifFinds">
            The condition is a three-way search that finds the first element over 5. Its{" "}
            <code>i</code> and <code>y</code> carry into the body.
          </Run>
          <p>
            <code>for</code> runs its body once per success of the condition and collects the
            bodies' values. Failing alternatives of the condition are skipped, so the condition both
            generates and filters.
          </p>
          <Run id="forEach" />
          <Run id="forProduct">
            A body with two results does not lengthen the tuple, it forks the loop: one tuple per
            combination. <code>for</code> is <code>map</code>, not <code>flatMap</code>.
          </Run>
          <p>
            One rule governs all four, and <code>f(x)</code> too. Inside a search, the unknowns of
            the enclosing code are <T k="rigid" />: readable, not bindable. An equation that would
            bind one waits for the outside to do it.
          </p>
          <Run id="rigid">
            Inside <code>all</code>, <code>x = 1</code> cannot bind <code>x</code>, so the search
            waits. The outer <code>x = 2</code> runs; the search resumes, now comparing 2 with 1,
            and collects nothing. Change the outer equation to <code>x = 1</code>.
          </Run>
          <Aside label="why rigid">
            Without it, <code>one {"{ (x = 1; fail) | 2 }"}</code> would leak <code>x = 1</code> out
            of an alternative that failed. A search's result must not depend on a guess made inside
            it.
          </Aside>
        </>
      ),
    },
    {
      id: "recursion",
      title: "Recursion and generators",
      body: (
        <>
          <Run id="fact">
            A function calls itself through the name it is bound to. The recursive call is{" "}
            <code>fact(n - 1)</code>: exactly one result expected.
          </Run>
          <p>
            Recursion plus choice gives generators: functions that return a sequence by offering a
            value <em>or</em> recursing.
          </p>
          <Run id="range">
            <code>range</code> offers <code>lo</code> or the rest of the range. Its guard ends the
            recursion by failing. Called with <code>[ ]</code>, since it has many results.
          </Run>
          <Run id="from">
            An endless generator is fine under <code>one</code>, which stops at the first success.
            Replace <code>one</code> with <code>all</code> and the run hits its step budget: every
            later square also passes, and the machine cannot know the sequence never ends.
          </Run>
          <p>
            And since parameters may be unknown, a recursive function is a relation. Lists here are
            nested pairs ending in <code>()</code>.
          </p>
          <Run id="append">
            <code>append</code> is called with both lists unknown and the result known. It
            enumerates every way to split <code>w</code>, as Prolog's <code>append/3</code> does.
          </Run>
        </>
      ),
    },
    {
      id: "types",
      title: "Types are functions",
      body: (
        <>
          <p>
            funl has no type language. A type is an ordinary function, a <T k="partialIdentity" />:
            it returns its argument if the argument belongs, and fails otherwise. <code>int</code>{" "}
            and <code>tuple</code> are built in.
          </p>
          <Run id="typeFilter">
            A type check is a call, and a failed check is an ordinary failure. So a type filters
            alternatives exactly as a comparison does.
          </Run>
          <Run id="typeWaits">
            On an unknown, <code>int[i]</code> neither fails nor enumerates the integers. It waits
            with <code>i &gt; 0</code> until indexing forks over the positions.
          </Run>
          <p>
            Your own types are functions you write, and since types are values, a function can take
            one.
          </p>
          <Run id="keep">
            <code>nat</code> checks and returns its argument. <code>keep</code> filters a tuple by
            any type it is handed.
          </Run>
          <p>
            The annotation syntax is sugar over this. <code>x: t</code> declares <code>x</code> as
            the <em>result</em> of applying <code>t</code> to a fresh unknown.
          </p>
          <Pair
            left={{ label: "what you write", code: "succ := (x: int) => x + 1" }}
            right={{
              label: "what it means",
              code: "succ := x' => exists x {\n  x = int[x'];\n  x + 1\n}",
            }}
          />
          <Run id="annotation">A declaration with a type and no value: an unknown integer.</Run>
          <Run id="userType">
            A parameter's annotation is its domain. Outside the domain, the call fails. With{" "}
            <code>double(-1)</code> it would be an error.
          </Run>
          <p>
            One kind of type cannot be checked when the value arrives. Whether a function maps
            integers to integers shows only when it is called. So a function type is a{" "}
            <T k="contract" />: matching a function against it wraps the function, and the wrapper
            checks every argument going in and every result coming out.
          </p>
          <Run id="contract">
            <code>type{"{ … }"}</code> turns a term into a type. The second call fails at the moment
            the wrapped <code>n =&gt; (n, n)</code> returns a pair.
          </Run>
          <Aside label="departure">
            Verse checks all of this statically as well. In funl the run-time checks are the
            semantics, and the static half is the opt-in verifier of the next section.
          </Aside>
        </>
      ),
    },
    {
      id: "effects",
      title: "Declared effects, checked by verify",
      body: (
        <>
          <p>
            A function can declare how many results its calls give: <code>&lt;succeeds&gt;</code>{" "}
            for exactly one, <code>&lt;decides&gt;</code> for at most one,{" "}
            <code>&lt;fails&gt;</code> for none. The declaration does not change a run. It is a
            claim, and <em>verify</em> checks it without running the program. Its findings appear
            under the code, and the code it blames is underlined.
          </p>
          <Run id="effects">
            <code>n &gt; 0</code> may fail. <code>&lt;decides&gt;</code> allows that;{" "}
            <code>&lt;succeeds&gt;</code> does not. The program still runs.
          </Run>
          <p>
            Verify is conservative: it reports what <em>may</em> break the claim. To be useful it
            must not cry wolf, so it tracks what is known about integers along each path.
          </p>
          <Run id="facts">
            No finding. Inside <code>then</code>, <code>x &gt; 5</code> holds, so{" "}
            <code>x &gt; 3</code> cannot fail. Change the 3 to a 7.
          </Run>
          <p>
            A function can also declare its range, after the effects. The body's result is checked
            against it at run time, and callers, including the function itself, may then rely on it.
          </p>
          <Run id="ranges">
            <code>down(n - 1)</code> needs <code>n - 1</code> to be a <code>nat</code>. In the else,{" "}
            <code>n ≥ 0</code> and <code>n ≠ 0</code> give <code>n ≥ 1</code>, so it is.
          </Run>
          <p>The second family of effects is about state, which the next section introduces.</p>
          <Run id="heapEffects">
            <code>count</code> uses a var, but one that lives and dies inside the call:{" "}
            <code>&lt;computes&gt;</code> holds. <code>add</code> declares that it writes outside
            state, and also reads it, which it did not declare.
          </Run>
          <Table
            head={["Effect", "Claims that a call"]}
            rows={[
              [<code key="1">&lt;succeeds&gt;</code>, "gives exactly one result"],
              [<code key="2">&lt;decides&gt;</code>, "gives at most one"],
              [<code key="3">&lt;fails&gt;</code>, "gives none"],
              [
                <code key="4">&lt;reads&gt; &lt;writes&gt; &lt;allocates&gt;</code>,
                "may do that to state outside the call",
              ],
              [
                <code key="5">&lt;transacts&gt; · &lt;computes&gt;</code>,
                "may do all three · does none",
              ],
            ]}
          />
        </>
      ),
    },
    {
      id: "state",
      title: "State that backtracks",
      body: (
        <>
          <Run id="vars">
            <code>var</code> declares a mutable variable, <code>set</code> writes it, and a plain
            use reads its current value.
          </Run>
          <p>
            A var is sugar over a reference: <code>alloc</code>, <code>read</code>,{" "}
            <code>write</code>. A logic variable still never changes. A reference is a value whose
            content can. The question a language with failure must answer is what happens to a write
            when the code that made it fails. Verse's answer is that effects are{" "}
            <T k="transactional" />.
          </p>
          <Run id="rollback">
            The condition writes 1, then fails. The <code>if</code> takes <code>else</code> and the
            write is gone.
          </Run>
          <Run id="oneKeeps">
            <code>one</code> keeps the writes of the alternative it commits to, and only those.
          </Run>
          <p>
            Alternatives that all succeed are not isolated from each other, though. They take turns,
            in order, each starting from the heap the previous success left.
          </p>
          <Run id="turns">
            Three alternatives, one counter: 1, then 1 + 2, then 3 + 3. Part II shows how the
            machine orders this.
          </Run>
          <Aside label="in Haskell terms">
            Between <code>StateT s []</code>, where each alternative restarts from the state at the
            fork, and <code>LogicT (State s)</code>, where a failed alternative's writes would
            survive.
          </Aside>
          <p>
            That is the language. Not here, and in Verse: classes, strings, maps, concurrency, and{" "}
            <code>for (x : xs)</code>. Any example above opens in the debugger with <em>step it</em>
            , where you can watch the tasks and branches behind each answer.
          </p>
          <Listing
            label="the whole surface, in one place"
            code={`e ::= 42 | x | (e, …) | p => e          values
    | x := e | x: t | exists x { e }      declare, annotate
    | e = e | e; e | e | e | fail         equate, sequence, choose
    | e + e | e < e | …                   wait for integers
    | f[e] | f(e)                         may fail | exactly one
    | all {e} | one {e}                   searches
    | if (e) then {e} else {e} | for (e) {e}
    | var x := e | set x = e              state
    | (p)<fx>: t => e | type{t} | check<fx>{e}`}
          />
        </>
      ),
    },
  ],
};
