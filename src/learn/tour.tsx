import { Aside, Listing, Pair, Table } from "./parts.tsx";
import type { Part } from "./parts.tsx";
import { Run } from "./Runnable.tsx";
import { T } from "./Term.tsx";

/** The authors' slides and Simon Peyton Jones's lecture notes, kept in the repository. */
const tasteOfVerse =
  "https://github.com/yelouafi/funl/blob/main/docs/verse/SPJ_Verse-Slide%201.pdf";
const lecture1 = "https://github.com/yelouafi/funl/blob/main/docs/verse/SPJ_lecture1_Notes.pdf";

export const tour: Part = {
  id: "tour",
  kicker: "Part I",
  title: "The language",
  lede: (
    <>
      In this part we're going to learn funl, a small language built on the ideas of Verse. In this
      guide, Verse means <T k="essentialVerse" />, the latest version of the language by its
      authors, defined on GitHub. It grew out of the calculus of <T k="vc">the VC paper</T> (ICFP
      2023), and it is not shipped Verse, the language Epic released in UEFN. There are 3 things
      that set funl apart from the functional languages you may know. An expression can give zero,
      one or many values. Variables are bound by equations, in any order. And there are no booleans:
      an expression either succeeds or fails, and that is the control flow. We'll go through small
      programs, one feature at a time. All the programs below are live: you can edit them and they
      run again on the real machine.
    </>
  ),
  sections: [
    {
      id: "equations",
      title: "Equations, not assignments",
      body: (
        <>
          <p>Let's start with the following program:</p>
          <Run id="bind">
            <code>x := e</code> declares <code>x</code> and equates it with <code>e</code>. The
            value of a program is the value of its last expression.
          </Run>
          <p>
            This looks like a <code>let</code>, and for this program it behaves like one. But{" "}
            <code>:=</code> is actually sugar for 2 separate things: <code>exists x</code> brings a{" "}
            <T k="logicVariable" /> into scope, and <code>x = 7</code> is an equation on it. The
            equation is solved by <T k="unification" />. Nothing is ever assigned.
          </p>
          <Pair
            left={{ label: "what we write", code: "x := 7;\nx + 1" }}
            right={{ label: "what it means", code: "exists x {\n  x = 7;\n  x + 1\n}" }}
          />
          <p>
            So what happens if we write a second equation on the same variable? Since <code>=</code>{" "}
            is an equation and not an assignment, we just get a second constraint. If the two can't
            both hold, the program has no value at all. This is what we call <T k="failure" />, the
            first of the 3 outcomes a funl program can have.
          </p>
          <Run id="conflict">
            Try changing the <code>2</code> to <code>1</code>: two equations that agree are
            perfectly fine.
          </Run>
          <Aside label="sequencing">
            <code>a; b</code> runs both and gives the value of <code>b</code> (both must succeed).
            BTW there are no statements here, everything is an expression.
          </Aside>
          <p>
            Equations are also symmetric, and they work through structure. In the next example each
            side has a hole that the other side fills.
          </p>
          <Run id="tupleMatch">
            Pattern matching is just the special case where one side is fully known. Try{" "}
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
            Next, we need to change what an expression means. In funl an expression does not denote
            a value, it denotes a <em>sequence</em> of values. Most expressions give a sequence of
            one. <code>fail</code> gives the empty sequence, and <T k="choice">choice</T>, written{" "}
            <code>a | b</code>, concatenates two sequences.
          </p>
          <Run id="filter">
            Observe that <code>x &gt; 1</code> is not a boolean. A comparison gives back its left
            operand when it holds, and fails otherwise. So when we put it in sequence with the rest
            of the program (using <code>;</code>), it acts as a filter.
          </Run>
          <p>
            If you know Haskell, read the program as a list comprehension and you have the
            semantics: <code>[x * 10 | x &lt;- [1, 2, 3], x &gt; 1]</code>. More concretely, the
            rest of the program runs once per alternative, each one in its own <T k="branch" />, and
            the answers come out in the order the alternatives were written. That order is part of
            the meaning. As we'll see below, <code>one</code> and <code>if</code> depend on which
            answer comes first.
          </p>
          <p>
            Before we go on, here's a small puzzle from the authors' slides,{" "}
            <a href={tasteOfVerse}>
              <em>A taste of Verse</em>
            </a>{" "}
            (slide 14). What does <code>0 &lt; x &lt; 20</code> do?
          </p>
          <Run id="chain">
            <code>&lt;</code> groups to the right, so this is <code>0 &lt; (x &lt; 20)</code>. The
            inner comparison gives <code>x</code> when <code>x &lt; 20</code>, and the outer one
            then gives 0 when <code>0 &lt; x</code>. So the chain gives 0, its leftmost operand, and
            only for the <code>x</code> that lie between the bounds.
          </Run>
          <Run id="pairs">
            Two choices in sequence multiply. Now delete the <code>y</code> line and return{" "}
            <code>(x, x)</code>: we get 2 answers, not 4. A variable is one value per branch.
          </Run>
          <p>
            A choice doesn't need a name to fork. It can sit anywhere in an expression, inside a
            tuple for example, and so can a failure (slide 19):
          </p>
          <Run id="tupleChoice">
            Here we have 2 choices again, so 4 tuples, in the same order as with <code>x</code> and{" "}
            <code>y</code> above. Now replace <code>(1 | 2)</code> with <code>fail</code>: a tuple
            with a failing item has no value at all, however deep the item is. The{" "}
            <a href={lecture1}>notes of Simon Peyton Jones's first lecture</a> on Verse (§1.3) have{" "}
            <code>(1, 2, 3, (1, 2, 3, (1, 2, 3, fail)))</code>, which fails too.
          </Run>
          <Aside label="theory">
            In the VC paper's denotational reading, an expression is a function from environments to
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
            A declaration scopes over its whole block, and equations aren't ordered. So the
            following is a valid program, and it gives 3:
          </p>
          <Run id="forward">
            <code>x + 1</code> can't run when we reach it. It <T k="suspension">suspends</T> until{" "}
            <code>x</code> is known, then resumes.
          </Run>
          <p>
            A forward reference also works with choice. This example comes from the lecture notes
            (§1.1):
          </p>
          <Run id="forwardChoice">
            Let's see why the answers come in this order. The choice of <code>y</code> is the first
            in the source, so it forks first. Its first alternative is <code>z</code> itself,
            whatever <code>z</code> turns out to be, and only then does <code>z</code> fork into 3
            and 4. Then comes the second alternative, <code>y = 2</code>, again with both values of{" "}
            <code>z</code>.
          </Run>
          <p>
            In other words, the order of the answers follows the choices as they're written, not the
            order in which the variables get their values.
          </p>
          <p>
            Arithmetic and comparisons wait for their operands. But they don't solve backwards:{" "}
            <code>x + 1 = 3</code> won't find <code>x</code> for us. What if the operand never
            arrives? Then the branch is <T k="stuck" />, and that's our second outcome. This is not
            the same thing as failure (nothing was contradicted, the program just asked a question
            that nobody answered).
          </p>
          <Run id="stuck">
            Add <code>x = 4;</code> before the sum, or after it. Either works.
          </Run>
          <p>
            Waiting also works with choice. In the next program we ask for the sum first, then we
            pin its result to 12, and only after that the candidates for the operands show up.
          </p>
          <Run id="constrainedSum">
            The suspended addition is copied into each of the 3 alternatives, and checks each
            candidate pair when it wakes up. It's the good old generate-and-test, except the test is
            written before the generator.
          </Run>
          <p>Here are the outcomes we've seen so far:</p>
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
          <p>Let's start with something familiar, a function that squares an integer:</p>
          <Run id="square">
            <code>x: int</code> declares the parameter <code>x</code>, which only accepts integers.
            Note the square brackets in the call, <code>square[4]</code> (parentheses call too, and
            we'll see the difference below).
          </Run>
          <p>Several parameters are separated by commas, as usual:</p>
          <Run id="add">
            In fact <code>add</code> takes a single argument, the tuple <code>(2, 3)</code>, and its
            parameter <code>(x: int, y: int)</code> is a tuple too.
          </Run>
          <p>
            What if the argument isn't an integer? Then the call simply fails, and like any failure,
            the alternatives around it absorb it:
          </p>
          <Run id="wrongArgument">
            <code>square[(1, 2)]</code> fails, and we're left with the 2 other results.
          </Run>
          <h3>How many results</h3>
          <p>
            A body may fail too, which means a call may fail even on the right kind of argument. A
            function says so with its <T k="effect" />, written after the parameter:
          </p>
          <Run id="positive">
            <code>&lt;decides&gt;</code> says a call gives at most one result, i.e. it may fail.
            Here <code>positive[-1]</code> fails.
          </Run>
          <p>
            A body may also give several results. That's <code>&lt;iterates&gt;</code>:
          </p>
          <Run id="around">
            <code>&lt;iterates&gt;</code> says a call gives any number of results.
          </Run>
          <Aside label="in Verse">
            Verse, as it stands today, has no <code>&lt;iterates&gt;</code> function: the reference
            rewriter accepts only the other 3 effects on a function. Here funl departs from it.
          </Aside>
          <p>
            With no effect written, as in <code>square</code>, a function claims exactly one result
            for every argument it accepts. That's <code>&lt;succeeds&gt;</code>.
          </p>
          <p>
            Note that an effect doesn't change what a call does, the run doesn't even look at it.
            It's a claim about every call, and funl checks it with <em>verify</em>, which runs
            beside every example of this guide. When a function breaks its claim, the finding shows
            up under the code. We'll see findings in the section on effects, and how verify works in
            Part III.
          </p>
          <Aside label="in Verse">
            In Verse these claims are checked before the program runs, and a program that breaks one
            is rejected. We'll see how in Part III.
          </Aside>
          <h3>The other call</h3>
          <p>
            Until now we've called with brackets. <code>f(x)</code> is the other way to call, and it
            insists on exactly one result:
          </p>
          <Run id="calls">
            <code>positive(5)</code> gives one result, so far so good. But <code>positive(-1)</code>{" "}
            gives none.
          </Run>
          <p>
            Notice that <code>positive(-1)</code> doesn't fail, it gets <em>stuck</em>. It's
            important to distinguish between the 2. A failure is a normal result, the alternatives
            around it just absorb it. A stuck call means the program claimed something false, and
            nothing around it can absorb it.
          </p>
          <p>
            Under the hood <code>f(x)</code> is just <code>check&lt;succeeds&gt; {"{ f[x] }"}</code>
            , which runs the call on the side, counts the results, and insists on one. When the
            count is wrong, the check stays as it is, and the result line says which check it was
            and what it got.
          </p>
          <Aside label="the rest of the branch">
            A stuck check doesn't stop the rest of its branch. So if something else in it fails, the
            whole branch fails anyway, and <code>check&lt;succeeds&gt; {"{ fail }"}; fail</code>{" "}
            simply has no answer. A stuck check only matters when nothing else decides the branch.
          </Aside>
          <p>
            So <code>f(x)</code> suits a <code>&lt;succeeds&gt;</code> function like{" "}
            <code>square</code>, since it only insists on what the function already claims. For
            example, <code>square(4)</code> gives 16 as well. A function that may fail or give
            several results we call with <code>f[x]</code>.
          </p>
          <h3>Functions without a name</h3>
          <p>
            A function doesn't need a name. <code>(x: int) =&gt; x * x</code> is <code>square</code>{" "}
            on its own, and we can call it right away:
          </p>
          <Run id="anonymous">We'll use this form to pass a function to another one.</Run>
          <h3>Running backwards</h3>
          <p>
            So far, functions behave much like in any language. Now let's see what's different.
            Parameters are logic variables like any other. So nothing prevents us from giving a call
            an unknown and letting the body constrain it. In other words, the function runs
            backwards.
          </p>
          <Run id="backwards">
            <code>x: any</code> declares a parameter that accepts any value. The equation{" "}
            <code>x = 7</code> in the body binds the caller's <code>y</code>. Since <code>f</code>{" "}
            fails on any other argument, it is <code>&lt;decides&gt;</code>.
          </Run>
          <Run id="backwardsChecked">
            Hmm... the same program with <code>f(y)</code> is stuck. A check is a search, and a
            search isn't allowed to bind unknowns from outside it. We'll come back to this rule in
            the next section.
          </Run>
          <h3>Finite domains</h3>
          <p>
            A parameter doesn't have to accept a whole type like <code>int</code>. It can list a few
            values:
          </p>
          <Run id="tens">
            <code>x := (1 | 2 | 3)</code> declares <code>x</code> and says what it can be. So{" "}
            <code>tens</code> is only defined on 1, 2 and 3, and <code>tens[5]</code> fails. Think
            of it as a lookup table.
          </Run>
          <p>
            Since we know the whole domain, we can ask the table backwards: which argument gives 20?
            (With <code>square</code> the same question would just wait, since the machine doesn't
            list the integers.)
          </p>
          <Run id="tensBackwards">The equation picks the one row that gives 20.</Run>
          <p>With nothing to constrain the argument, the call offers every row of the table:</p>
          <Run id="tensTable">
            We get the whole table, one result per value of the domain, in order.
          </Run>
          <p>When the body doesn't use the argument, the parameter doesn't even need a name:</p>
          <Run id="choiceDomain">
            <code>f</code> accepts 1 and 2 (so <code>f[3]</code> fails). Called on the unknown{" "}
            <code>y</code>, the parameter alone offers both, and we get 2 answers.
          </Run>
          <h3>Tuples are functions</h3>
          <p>
            A tuple is also a function on a finite domain, its positions: <code>xs[i]</code> indexes
            it. So an unknown index works like the unknown arguments above, and indexing offers
            every position.
          </p>
          <Run id="indexAll">
            This is how we iterate in funl, we don't need bounds or a counter.
          </Run>
          <Run id="indexReverse">
            And this is how we search: constrain the element, then read off the index.
          </Run>
          <h3>Parameters are expressions</h3>
          <p>
            You may wonder why we never write just <code>square(x) := x * x</code>. That's because a
            parameter isn't a list of names to declare. It's a term matched against the argument,
            like one side of an equation. A bare name in it is an <em>occurrence</em> of a variable
            already in scope, and only <code>x: t</code> (or <code>x := e</code>) declares a new
            one.
          </p>
          <Run id="occurrence">
            The <code>x</code> of the parameter is the <code>x</code> of the first line, so{" "}
            <code>f</code> only accepts 3. <code>f[3]</code> gives 4 and <code>f[5]</code> fails.
            Now delete the first line: the program is rejected, because the name in the parameter
            isn't in scope.
          </Run>
          <Aside label="in Verse">
            Verse reads a parameter the same way: a call matches its argument against the
            parameter's term, and a bare name there is an occurrence.
          </Aside>
          <p>
            In other words, a parameter is just an expression. In <code>f(e) := body</code>,{" "}
            <code>e</code> can be a declaration like <code>x: int</code>, a value like{" "}
            <code>3</code>, a choice like <code>1 | 2</code>, or a tuple of these, and a call
            matches its argument against it. We'll see how far this goes in the section on patterns.
          </p>
        </>
      ),
    },
    {
      id: "searches",
      title: "Searches: all, one, if, for",
      body: (
        <>
          <p>
            So far, all we can do with alternatives is multiply them. We also need a way to consume
            them. funl has 4 constructs for that. Each one runs its body as a nested{" "}
            <T k="search" /> and turns the body's whole sequence of results into a single value.
          </p>
          <Run id="all">
            <code>all</code> collects every result into a tuple. No result gives <code>()</code>, so{" "}
            <code>all</code> itself never fails.
          </Run>
          <Run id="one">
            <code>one</code> takes the first result and drops the rest without exploring it. If
            there is no result, <code>one</code> fails.
          </Run>
          <p>
            An important thing about <code>one</code> is that it <T k="commit">commits</T>. Later
            constraints can not reopen what it has discarded. For example:
          </p>
          <Run id="oneCommits">
            Oops, this one fails, because <code>one</code> has already settled on 1. If we put the
            test inside, like <code>one {"{ y := (1 | 2); y = 2; y }"}</code>, then it decides which
            answer wins.
          </Run>
          <p>
            <code>if</code> is <code>one</code> applied to a condition. The condition is run for its
            first success, not for a value, and whatever it has bound stays in scope in{" "}
            <code>then</code>.
          </p>
          <Run id="ifFinds">
            Here the condition is a 3-way search which finds the first element over 5. Its{" "}
            <code>i</code> and <code>y</code> carry into the body.
          </Run>
          <p>
            Since a condition is just an expression, choice and sequence give us "or" and "and" for
            free (an idea from slide 16). A choice succeeds when either side does:
          </p>
          <Run id="orCondition">
            <code>x = 5</code> passes the left side, <code>x = -1</code> the right one, and 2
            neither. And a sequence succeeds only when both sides do, so{" "}
            <code>if (x &gt; 3; x &lt; 100)</code> is "and".
          </Run>
          <p>Note the parentheses around the comparisons. Let's see what happens without them:</p>
          <Run id="orTrap">Every answer is 0.</Run>
          <p>
            <code>|</code> binds tighter than the comparisons, so funl reads the condition like
            this:
          </p>
          <Pair
            left={{ label: "what we write", code: "x > 3 | x < 0" }}
            right={{ label: "what it means", code: "(x > (3 | x)) < 0" }}
          />
          <p>
            That asks for an <code>x</code> above 3 (or above itself) that is also below 0, and
            there's no such <code>x</code>.
          </p>
          <Aside label="in Verse">
            Slide 16 writes this condition without the parentheses. Verse's parser also binds{" "}
            <code>|</code> tighter than the comparisons, so as written it never holds in Verse
            either.
          </Aside>
          <p>
            <code>for</code> runs its body once per success of the condition and collects the values
            of the bodies. The failing alternatives of the condition are skipped, so the condition
            is both the generator and the filter.
          </p>
          <Run id="forEach" />
          <Run id="forProduct">
            A body with 2 results doesn't make the tuple longer, it forks the loop: we get one tuple
            per combination. So <code>for</code> is a <code>map</code>, not a <code>flatMap</code>.
          </Run>
          <p>
            There is one rule that governs the 4 of them (and <code>f(x)</code> too, remember it's a
            search). Inside a search, the unknowns of the enclosing code are <T k="rigid" />: we can
            read them, but we can not bind them. An equation that would bind one has to wait until
            the outside does it.
          </p>
          <Run id="rigid">
            Inside <code>all</code>, <code>x = 1</code> can't bind <code>x</code>, so the search
            waits. Then the outer <code>x = 2</code> runs and the search resumes (now it's comparing
            2 with 1), and collects nothing. Try changing the outer equation to <code>x = 1</code>.
          </Run>
          <Aside label="why rigid">
            Why such a rule? Without it, <code>one {"{ (x = 1; fail) | 2 }"}</code> would leak{" "}
            <code>x = 1</code> out of an alternative that has failed. The result of a search must
            not depend on a guess made inside it.
          </Aside>
        </>
      ),
    },
    {
      id: "recursion",
      title: "Recursion and generators",
      body: (
        <>
          <p>Recursion works as you'd expect:</p>
          <Run id="fact">
            A function calls itself through the name it's bound to. The recursive call is{" "}
            <code>fact(n - 1)</code>, i.e. we expect exactly one result. Notice the new{" "}
            <code>: int</code> between the parameter and the <code>:=</code>. It's the{" "}
            <em>range</em> of <code>fact</code>, what its calls return. Verify needs it to check a
            recursive function (we'll see why in Part III).
          </Run>
          <Aside label="no range on =>">
            A range can only be declared this way. In <code>(x: int): int =&gt; x</code> the second{" "}
            <code>: int</code> belongs to the parameter, not to the result, and it makes{" "}
            <code>x</code> a fresh integer, unrelated to the argument. So{" "}
            <code>((x: int): int =&gt; x)[3]</code> is stuck.
          </Aside>
          <p>
            The interesting stuff happens when we mix recursion with choice. We get generators:
            functions that return a sequence by offering a value <em>or</em> recursing.
          </p>
          <Run id="range">
            <code>range</code> offers <code>lo</code>, or the rest of the range. Its guard ends the
            recursion by failing. It gives any number of results, so it's{" "}
            <code>&lt;iterates&gt;</code>, and we call it with <code>[ ]</code>.
          </Run>
          <Run id="from">
            An endless generator is fine under <code>one</code>, which stops at the first success.
            Now replace <code>one</code> with <code>all</code> and the run hits its step budget:
            every later square passes the test too, and the machine has no way to know the sequence
            never ends.
          </Run>
          <p>
            Since parameters can be unknown, a recursive function is really a relation (lists here
            are nested pairs ending in <code>()</code>).
          </p>
          <Run id="append">
            We call <code>append</code> with both lists unknown and the result known. It enumerates
            every way to split <code>w</code>, just like Prolog's <code>append/3</code> does.
          </Run>
        </>
      ),
    },
    {
      id: "arrays",
      title: "Arrays are tuples",
      body: (
        <>
          <p>
            Nested pairs are handy for relations like <code>append</code>, but funl's array is
            simply the tuple. As we saw in the section on functions, a tuple is also something we
            can call. In fact an array <em>is</em> a function, with a finite domain: its positions.
            This section follows slides 18 to 39 of <em>A taste of Verse</em>.
          </p>
          <Run id="arrayIndex">
            The domain of <code>a</code> is {"{0, 1, 2}"}, so <code>a[5]</code> calls it outside its
            domain, and like any such call, it fails. It's not an error.
          </Run>
          <p>
            Remember that an unknown index offers every position. funl has a short way to write
            that, <code>:a</code>:
          </p>
          <Run id="colon">
            Wrap it in <code>all {"{ … }"}</code> and we get <code>a</code> back.
          </Run>
          <p>
            In general <code>:t</code> passes an unknown to <code>t</code>, it's{" "}
            <code>exists u {"{ t[u] }"}</code>. Here <code>t</code> is an array, so we get{" "}
            <code>a[u]</code> with <code>u</code> unknown, i.e. the choice of the elements. This is
            what functional logic programming calls <T k="narrowing" />. So <code>:</code> turns an
            array into a choice, and <code>all</code> turns a choice back into an array.
          </p>
          <Aside label="in Verse">
            The slides write <code>all {"{ e }"}</code> as a <code>for</code> with one part,{" "}
            <code>for {"{ e }"}</code>. funl only has the <code>for</code> with a condition.
          </Aside>
          <p>
            This also tells us what <code>x: a</code> means. A declaration <code>x: t</code> is just{" "}
            <code>x := :t</code>, so <code>x: a</code> declares <code>x</code> as one of the
            elements of <code>a</code> (it's also what <code>x: int</code> means, as we'll see in
            the section on types). And that's how <code>for</code> iterates over an array:
          </p>
          <Run id="forMap">
            One body per element, collected in order. In other words, <code>for (x: a)</code> is{" "}
            <code>map</code>.
          </Run>
          <p>
            What if a body fails? The condition of a <code>for</code> filters, but its body doesn't:
            if one body fails, the whole <code>for</code> fails. So we can ask whether every element
            of an array is even:
          </p>
          <Run id="forAll">
            <code>even</code> gives back an even natural and fails on anything else (it's recursive,
            so it declares a range). The body fails for 1, and so does the <code>for</code>. Change
            the 1 to 6 and we get <code>(4, 6, 2)</code>.
          </Run>
          <p>
            So <code>for (x: a) {"{ even[x] }"}</code> reads like ∀x ∈ a. even(x). And the condition
            limits what we test:
          </p>
          <Run id="forVacuous">
            No element is above 100, so no body runs, and we get <code>()</code>. The ∀ holds
            because there's nothing to test, as in maths.
          </Run>
          <p>
            Since an index out of range fails, an <code>if</code> can test the bounds, and keep the
            element when there is one:
          </p>
          <Run id="boundsTest">
            The condition binds <code>x</code>, so <code>then</code> can use it. Try{" "}
            <code>a[7]</code> and we get 0. Note that <code>else</code> can't use <code>x</code>,
            it's only in scope in <code>then</code>.
          </Run>
          <p>To finish, here are a few small functions on arrays, taken from slide 39:</p>
          <Run id="arrayFunctions">
            <code>head</code> is index 0, so it fails on <code>()</code>. <code>tail</code> checks
            that there is a first element, then collects every later one. <code>cons</code> and{" "}
            <code>snoc</code> build a choice of the elements and collect it. And we don't need an{" "}
            <code>append</code>, since <code>+</code> appends 2 tuples.
          </Run>
          <p>
            Observe the parentheses around <code>:xs</code> in <code>snoc</code>. The type after{" "}
            <code>:</code> extends over a choice, so <code>:xs | x</code> is <code>:(xs | x)</code>,
            the elements of <code>xs</code> or of <code>x</code>, and <code>x</code> is not an
            array. Remove them and the run is stuck. In <code>cons</code> they are needed too:{" "}
            <code>:t</code> can't follow a <code>|</code>, so <code>x | :xs</code> is a parse error.
          </p>
          <Aside label="in Verse">
            Slide 39 writes these functions without the parentheses, as{" "}
            <code>for {"{ :xs | x }"}</code> and so on. Verse's parser reads <code>:xs | x</code> as{" "}
            <code>:(xs | x)</code> too, and rejects <code>x | :xs</code> and <code>:xs | :ys</code>,
            so the slide's definitions don't work in Verse either.
          </Aside>
        </>
      ),
    },
    {
      id: "types",
      title: "Types are functions",
      body: (
        <>
          <p>
            First thing to know: funl has no type language. A type is an ordinary function, most
            often a <T k="partialIdentity" />: it returns its argument if the argument belongs to
            the type, and fails otherwise. <code>int</code>, <code>tuple</code>, <code>any</code>{" "}
            and <code>type</code> are built in (<code>any</code> accepts every value, and{" "}
            <code>type</code> every function, so every type).
          </p>
          <Run id="typeFilter">
            A type check is a call, and a failed check is an ordinary failure. So a type filters
            alternatives exactly like a comparison does.
          </Run>
          <Run id="typeWaits">
            On an unknown, <code>int[i]</code> neither fails nor starts enumerating the integers. It
            just waits, along with <code>i &gt; 0</code>, until indexing forks over the positions.
          </Run>
          <p>
            Our own types are just functions we write. And since types are values, a function can
            take one as an argument.
          </p>
          <Run id="keep">
            <code>nat</code> checks its argument and returns it, or fails, so like most types it is{" "}
            <code>&lt;decides&gt;</code>. <code>keep</code> filters a tuple by whatever type we hand
            it, and <code>t: type</code> says that <code>t</code> is one.
          </Run>
          <Aside label="departure">
            Here funl departs from Verse, which has no built-in <code>type</code>: there{" "}
            <code>t: type</code> is stuck, and a type parameter is written <code>t: any</code>. funl
            follows shipped Verse, where <code>t: type</code> is how one is written.
          </Aside>
          <p>
            What about the usual annotation syntax? It's just sugar over the same thing.{" "}
            <code>x: t</code> declares <code>x</code> as the <em>result</em> of applying{" "}
            <code>t</code> to a fresh unknown.
          </p>
          <Pair
            left={{ label: "what we write", code: "succ(x: int) := x + 1" }}
            right={{
              label: "what it means",
              code: "succ(x': any) := exists x {\n  x = int[x'];\n  x + 1\n}",
            }}
          />
          <p>
            The right side shows how the call runs. There's one thing it doesn't show, though: the
            matches of the parameter stay outside the function's claim. An argument that{" "}
            <code>int</code> rejects is not a call of <code>succ</code>, so <code>succ</code> still
            claims exactly one result (written as the right side, it would fail on{" "}
            <code>succ[()]</code>, and verify would object).
          </p>
          <Run id="annotation">A declaration with a type and no value: an unknown integer.</Run>
          <Run id="userType">
            The annotation of a parameter is its domain. Outside the domain, the call fails (with{" "}
            <code>double(-1)</code> it would be stuck).
          </Run>
          <p>
            But nothing says that a type must give its argument back. Since <code>x</code> is the
            result of <code>t</code>, a type may also change the value it checks. The next examples
            come from slides 44 to 50 of <em>A taste of Verse</em>.
          </p>
          <Run id="abs">
            <code>abs</code> accepts every integer and returns its absolute value, so both calls add
            1 to 5. (funl has no unary minus on a name, hence the <code>0 - n</code>.)
          </Run>
          <p>
            A type with a finite domain is also a generator. As we saw with arrays, <code>:t</code>{" "}
            passes an unknown to <code>t</code>, so on a type that only accepts 1 and 2 we get
            exactly those:
          </p>
          <Run id="oneOrTwo">
            The parameter <code>x := (1 | 2)</code> matches the argument against a choice, so on an
            unknown argument it offers both (like <code>f(1 | 2) := 77</code> in the section on
            functions).
          </Run>
          <p>
            Types can also be dependent. Here is <code>grPair</code>, the type of the pairs whose
            second component is below the first. In other words, the type of <code>q</code> depends
            on the value of <code>p</code>:
          </p>
          <Run id="grPair">
            <code>gap</code> only accepts such pairs, so <code>gap[3, 5]</code> fails.
          </Run>
          <p>
            And a function can be polymorphic. A type is a value, so it can be a parameter, and the
            parameters after it can use it:
          </p>
          <Run id="swap">
            <code>x: t</code> and <code>y: t</code> use the <code>t</code> of the first item. With{" "}
            <code>t = int</code>, the second call passes a tuple for <code>y</code>, so it fails.
          </Run>
          <p>
            But there is one kind of type we can't check when the value arrives. Does a function map
            integers to integers? We'll only know when it's called. So a function type is a{" "}
            <T k="contract" />: matching a function against it wraps the function, and the wrapper
            checks every argument going in and every result coming out.
          </p>
          <Run id="contract">
            <code>type{"{ … }"}</code> turns a term into a type. The second call fails at the very
            moment the wrapped function returns a pair. Verify finds it too. A function type with no
            effect is <code>&lt;succeeds&gt;</code>, like a function, so the type claims that a call
            gives exactly one integer, and a function of this type may fail.
          </Run>
          <Aside label="departure">
            Verse checks all of this statically as well. In funl the run-time checks <em>are</em>{" "}
            the semantics, and the static half is verify, which reports and never rejects.
          </Aside>
          <p>
            Finally, a function can return a function, so it can also return a type. That's a type
            constructor (note the parentheses around the function it returns, without them funl
            rejects the program):
          </p>
          <Run id="arrayType">
            <code>array[nat]</code> is the type of the arrays of naturals. It checks that{" "}
            <code>a</code> is a tuple, then checks each element with the ∀ of the section on arrays:
            one element outside <code>t</code> fails the whole type. The slides define a{" "}
            <code>pair</code> of 2 types the same way.
          </Run>
          <p>
            Now here's the nice part. <code>t[x]</code> is the element that <code>t</code> returns,
            so with a type like <code>abs</code>, <code>array</code> does more than check:
          </p>
          <Run id="arrayMap">
            <code>array[abs]</code> maps <code>abs</code> over the tuple. So <code>array</code> is
            both a type constructor and its <code>map</code>.
          </Run>
          <Aside label="in Haskell terms">
            We'd need a type constructor <code>Array</code> and its <code>fmap</code>. Here they're
            the same function, a point slide 50 makes.
          </Aside>
        </>
      ),
    },
    {
      id: "patterns",
      title: "Patterns are expressions",
      body: (
        <>
          <p>
            We said in the section on functions that a parameter is a term, matched against the
            argument, and that it can be any expression, even a choice. Slides 51 to 72 of{" "}
            <em>A taste of Verse</em> push this idea further, and in this section we'll go through
            their examples. Let's start with a declaration that has a value:
          </p>
          <Run id="matchValue">
            The argument must be 3, and <code>x</code> is the argument. So <code>f[4]</code> fails.
          </Run>
          <p>
            How does it work? The slides write <code>i ~&gt; e</code> for "match the value{" "}
            <code>i</code> against the term <code>e</code>", and a function{" "}
            <code>p =&gt; body</code> takes its argument <code>i</code>, matches{" "}
            <code>i ~&gt; p</code>, then runs the body. Each kind of term has its own rule. A
            declaration passes the match to its value, <code>i ~&gt; (x := e)</code> is{" "}
            <code>x := (i ~&gt; e)</code>, and matching against a number is just an equation,{" "}
            <code>i ~&gt; 3</code> is <code>i = 3</code> (slides 54 to 60). So our parameter amounts
            to <code>x := (i = 3)</code>.
          </p>
          <Aside label="in Verse">
            The slides write a function as <code>function(p){"{ e }"}</code>, and a definition as{" "}
            <code>f(p) := e</code>, as we do. Verse also has <code>p =&gt; e</code>.
          </Aside>
          <p>
            A choice is a choice of matches: <code>i ~&gt; (3 | 4)</code> is{" "}
            <code>(i ~&gt; 3) | (i ~&gt; 4)</code>. That's why a call on an unknown argument
            narrows, as we saw with <code>f(1 | 2) := 77</code> and <code>:oneOrTwo</code>. The
            argument doesn't even need to be declared first:
          </p>
          <Run id="matchChoice">
            <code>n: int</code> declares <code>n</code> right in the argument of the call, and the
            call gives a result for each value of its domain.
          </Run>
          <Aside label="in Verse">
            The slides mark such a function <code>&lt;closed&gt;</code>. funl has no{" "}
            <code>&lt;closed&gt;</code>: every function fails outside its domain.
          </Aside>
          <p>
            A sequence runs its first part for its success, and only the last part meets the
            argument:
          </p>
          <Run id="matchSequence">
            The domain of <code>f</code> is the integers above 7. Notice that <code>x &gt; 7</code>{" "}
            comes before <code>x: int</code> declares <code>x</code>, which is fine, since a
            declaration scopes over its whole block, parameters included.
          </Run>
          <p>
            A call, on the other hand, isn't matched inside. It's computed, then compared:{" "}
            <code>i ~&gt; f[x]</code> is <code>i = f[x]</code>.
          </p>
          <Run id="matchCall">
            <code>f</code> accepts exactly 6. Compare with <code>:int</code>, which passes the
            argument to <code>int</code>: <code>f(int[3]) := …</code> accepts only 3, and{" "}
            <code>f(:int) := …</code> every integer.
          </Run>
          <p>
            A condition written before its declaration reads a bit backwards. <code>where</code> is
            the convenience for that: <code>p where c</code> matches <code>p</code>, then runs{" "}
            <code>c</code>, whose names reach the body. And it works across items:
          </p>
          <Run id="matchWhere">
            The condition of the second item uses the <code>x</code> of the first one. With a single
            item, <code>(x: int where x &gt; 7)</code> is the domain of the previous example, in
            reading order.
          </Run>
          <p>
            Even <code>if</code> and <code>for</code> can be parameters. An <code>if</code> matches
            the argument against the branch its condition picks, and a <code>for</code> matches a
            tuple with one item per success of its condition:
          </p>
          <Run id="matchIf">
            The second item is an integer when <code>x</code> is positive, and a tuple otherwise.
            That's a dependent pair again, with no separate type.
          </Run>
          <Run id="matchFor">
            This parameter behaves like <code>(:int, :int, :int)</code>.
          </Run>
          <p>
            Now the big one, a function as a pattern (slide 66). What should{" "}
            <code>g := ((1) =&gt; 3)</code> accept? The slides presume it's only the functions that
            map 1 to 3. Let's see:
          </p>
          <Run id="matchFunctionCall">
            <code>n + 2</code> maps 1 to 3, so the first call gives 3. <code>n * 2</code> gives 2,
            and the call fails. But look at the last call: 5 isn't a function at all, and still it
            gets through the match. The run is stuck only when <code>g[1]</code> tries to apply it.
          </Run>
          <p>
            Why does 5 get through? The rule for a function term is the <T k="contract" /> of the
            section on types. The match doesn't test the argument, it wraps it. Each call of the
            wrapper matches its argument against 1, calls the original, and matches the result
            against 3. So the check happens only when the wrapper is called, maybe much later, or
            never. Verify reports it instead: <code>(1) =&gt; 3</code> has no effect, so like any
            function type it claims exactly one result per call, and a function of this type may
            fail, or get stuck.
          </p>
          <Aside label="in Verse">
            Verse's verifier makes this check before the run, and rejects a program where it may not
            hold (slide 71). In funl, verify reports and never rejects.
          </Aside>
          <p>Part II lists these matching rules in one table, next to the Core view.</p>
        </>
      ),
    },
    {
      id: "effects",
      title: "Effects, checked by verify",
      body: (
        <>
          <p>
            We've written effects since the section on functions, and we said that they are claims
            that verify checks. Now let's see it at work. Verify checks the claim for every call on
            a known argument, not only the ones the program makes (it runs the function on an
            unknown argument, we'll see how in Part III). Its findings show up under the code, and
            the code it blames is underlined.
          </p>
          <Run id="effects">
            <code>n &gt; 0</code> may fail. <code>&lt;decides&gt;</code> allows that,{" "}
            <code>&lt;succeeds&gt;</code> does not. Remember the program still runs, verify only
            reports. Now delete <code>&lt;succeeds&gt;</code>: no effect means{" "}
            <code>&lt;succeeds&gt;</code>, so the finding stays, and its message says so.
          </Run>
          <p>
            And <code>&lt;iterates&gt;</code> allows any number of results, so verify finds nothing
            to count against it. It still reports a run that gets stuck, for instance on a check
            inside the body that gets the wrong count.
          </p>
          <p>
            Verify is conservative: it reports what <em>may</em> break the claim. But if every
            comparison counted as "may fail", verify would flag almost every function. So it also
            keeps track of what each run has assumed about the unknown integers.
          </p>
          <Run id="facts">
            Here verify reports nothing. Inside <code>then</code> we know that <code>x &gt; 5</code>{" "}
            holds, so <code>x &gt; 3</code> can't fail. Now change the 3 to a 7.
          </Run>
          <p>
            We met a range on <code>fact</code>. It comes after the effects, as in{" "}
            <code>down(n: nat)&lt;succeeds&gt;: nat := …</code> below, and at run time the result of
            the body is checked against it, the way <code>f(x)</code> checks a call: the range must
            give exactly one result. So a result outside the range leaves the call stuck, not
            failed, whatever the effects say. A range is a promise, not a filter, and the callers
            (including the function itself) may rely on it.
          </p>
          <Run id="ranges">
            <code>down(n - 1)</code> needs <code>n - 1</code> to be a <code>nat</code>. In the else,{" "}
            <code>n ≥ 0</code> and <code>n ≠ 0</code> give <code>n ≥ 1</code>, so it is.
          </Run>
          <p>
            There is a second family of effects, and it's about state. We'll introduce state in the
            next section, but here's an early taste:
          </p>
          <Run id="heapEffects">
            <code>count</code> uses a var that lives and dies inside the call, and declares{" "}
            <code>&lt;computes&gt;</code>, i.e. no effect on state outside it. <code>add</code>{" "}
            declares that it writes outside state, and it also reads it, which it didn't declare.
            Nothing objects, because funl parses these effects and doesn't check them.
          </Run>
          <Table
            head={["Effect", "Claims that a call"]}
            rows={[
              [<code key="1">&lt;succeeds&gt;</code>, "gives exactly one result (the default)"],
              [<code key="2">&lt;decides&gt;</code>, "gives at most one"],
              [<code key="6">&lt;iterates&gt;</code>, "gives any number"],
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
          <p>Our last topic is mutable state:</p>
          <Run id="vars">
            <code>var</code> declares a mutable variable, <code>set</code> writes it, and a plain
            use reads its current value.
          </Run>
          <p>
            A var is sugar over a reference, which comes with 3 operations: <code>alloc</code>,{" "}
            <code>read</code> and <code>write</code>. A logic variable still never changes (a
            reference is a value whose <em>content</em> can). Now, a language with failure has to
            answer a question: what happens to a write when the code that made it fails? The answer
            of the VC paper, and of shipped Verse, is that effects are <T k="transactional" />.
          </p>
          <Run id="rollback">
            The condition writes 1, then fails. The <code>if</code> takes <code>else</code> and the
            write is gone.
          </Run>
          <Run id="oneKeeps">
            <code>one</code> keeps the writes of the alternative it commits to, and only those.
          </Run>
          <p>
            But alternatives that all succeed aren't isolated from each other. They take turns, in
            order, and each one starts from the heap that the previous success left.
          </p>
          <Run id="turns">
            Here we have 3 alternatives and one counter: 1, then 1 + 2, then 3 + 3. We'll see in
            Part II how the machine orders this.
          </Run>
          <Aside label="in Haskell terms">
            If you think in monad transformers, I'd say this sits between <code>StateT s []</code>,
            where each alternative restarts from the state at the fork, and{" "}
            <code>LogicT (State s)</code>, where the writes of a failed alternative would survive.
          </Aside>
          <p>
            Voilà, that's the language. What you won't find here: classes, strings, maps and
            concurrency. Most of the examples above can be opened in the debugger with{" "}
            <em>step it</em>, where you can watch the tasks and branches behind each answer.
          </p>
          <Aside label="in shipped Verse">You will find all of these in shipped Verse.</Aside>
          <Listing
            grammar
            label="the whole surface, in one place"
            code={`e ::= 42                          // values
    | x
    | (e, …)
    | p => e
    | x := e                      // declare, annotate
    | x: t
    | :t                          // an unknown of type t
    | e where e                   // e, once a condition holds
    | exists x { e }
    | e = e                       // equate
    | e; e                        // sequence
    | e | e                       // choose
    | fail
    | e + e                       // wait for integers (e < e, …)
    | f[e]                        // a call that may fail
    | f(e)                        // a call with exactly one result
    | all { e }                   // searches
    | one { e }
    | if (e) then { e } else { e }
    | for (e) { e }
    | var x := e                  // state
    | set x = e
    | (p)<fx> => e                // effects
    | f(p)<fx> := e               // define
    | f(p)<fx>: t := e            // define, with a range
    | type{t}
    | check<fx> { e }`}
          />
        </>
      ),
    },
  ],
};
