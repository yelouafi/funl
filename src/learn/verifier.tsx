import { ForkJoin, VerifyAnatomy } from "./figures.tsx";
import { Aside, Fig, Pair, Table } from "./parts.tsx";
import type { Part } from "./parts.tsx";
import { Run } from "./Runnable.tsx";
import { T } from "./Term.tsx";
import { Worlds } from "./Worlds.tsx";
import { XRay } from "./XRay.tsx";
import { ZoneLab } from "./ZoneLab.tsx";

export const verifier: Part = {
  id: "verifier",
  kicker: "Part III",
  title: "The verifier",
  lede: (
    <>
      Verse has a static discipline, but it is not a type system in the sense you'd implement from a
      textbook. There's no language of types, no typing judgement, and no unification of type
      variables. What we have instead is a program, a claim about how many results a function gives,
      and a checker that runs the function on an unknown argument to see if the claim can break. In
      this part we'll see how funl does it: the machine of Part II runs the function, and splits the
      run in two each time the unknown would decide. We'll also meet an older analysis, which funl
      keeps for the jobs that running can't do.
    </>
  ),
  sections: [
    {
      id: "question",
      title: "A different question",
      body: (
        <>
          <p>
            Let's start from what we already know. A conventional checker answers the question{" "}
            <code>Γ ⊢ e : τ</code>. Types are a second language, they're assigned to terms by rules,
            and soundness says that a well-typed term doesn't go wrong. We saw in Part I why this
            framing has nothing to hold on to here. A type is a <T k="partialIdentity" />, written
            in the term language. <code>x: nat</code> is just the call <code>nat[x']</code>. And an
            ill-typed argument doesn't go wrong, it <em>fails</em>, and failing is ordinary control
            flow.
          </p>
          <p>
            So the static question can't be "does this have type <code>nat</code>?". The question
            becomes: can this call to <code>nat</code> fail, <em>here</em>, where nothing would
            catch the failure? This means typing collapses into a single property of expressions:
            their <T k="count">cardinality</T>.
          </p>
          <p>Side by side, the two look like this:</p>
          <Table
            head={["", "Conventional type checking", "Verse's discipline, as funl implements it"]}
            rows={[
              [
                "A type is",
                "a term of a separate language",
                "a function that returns its argument or fails",
              ],
              [
                "x : τ means",
                "a judgement, derived by rules",
                <>
                  a call, <code>x = τ[x']</code>, that runs
                </>,
              ],
              [
                "The checker decides",
                "whether a derivation exists",
                "how many results a call of the function can have",
              ],
              [
                "It works by",
                "syntax-directed rules and unification of types",
                "running the function on an unknown argument",
              ],
              [
                "A function's interface",
                "its type",
                "its domain, effect and range: three more terms",
              ],
              ["An error is", "no derivation", "a claimed effect that some run may break"],
              [
                "Precision comes from",
                "richer types",
                "what each run has assumed about the unknown",
              ],
            ]}
          />
          <p>
            If you know refinement types, this is the same territory, but reached from the other
            side. A <T k="refinementType" /> starts from a type and adds a predicate. Verse starts
            from the predicate (an executable one) and never adds the type.
          </p>
          <Aside label="propositions as types">
            The <T k="curryHoward">Curry–Howard</T> reading survives, but in a weak form. A
            signature <code>(n: nat)&lt;succeeds&gt;: nat</code> is a proposition: for every
            natural, the body gives exactly one result, and it's a natural. But the body is not a
            proof term and nothing is constructed. The verifier searches for the proof (and may not
            find one that exists, we'll come back to this when we ask what verified means). Also,
            equality here is unification, decided as the program runs. There are no identity proofs
            to transport along.
          </Aside>
          <p>
            Before going further, remember that everything in this part is{" "}
            <em>shown, not enforced</em>. A funl program runs the same whatever the verifier thinks
            of it, the findings are just diagnostics. This is a departure from Verse, which rejects
            the program. But it also means we can still run the programs that the verifier flags,
            which is handy to experiment with it (we'll do that in the examples below).
          </p>
        </>
      ),
    },
    {
      id: "verify",
      title: "Verify runs the function on an unknown",
      body: (
        <>
          <p>
            A declared effect is a claim about <em>every</em> call of a function. How do we check
            that? We do what a proof of a universal statement does: we pick an arbitrary argument
            and run the body on it.
          </p>
          <Fig
            caption={
              <>
                What the authors' rewriter generates for each function definition. funl's machine,
                when it runs in verify mode, does the same for a function term that declares{" "}
                <code>&lt;succeeds&gt;</code>, <code>&lt;decides&gt;</code> or{" "}
                <code>&lt;fails&gt;</code>: besides making the closure, it starts a search of a new
                kind, <code>verify</code>, for it.
              </>
            }
          >
            <VerifyAnatomy />
          </Fig>
          <p>
            The arbitrary argument is called a <T k="skolem" />. It is the dual of a logic variable,
            and the difference between the 2 is important here. A logic variable is existential: an
            equation may bind it, and then the equation succeeds. A skolem is universal: it already
            is some value, we just don't know which one. So an equation on it is a test that may
            fail.
          </p>
          <Run id="verifyRigid">
            <code>x = 3</code> can't bind <code>x</code>, because <code>x</code> stands for every
            integer, and most of them aren't 3. The call <code>f[3]</code> is fine, the claim isn't.
            Observe that the finding says on which arguments (<code>x ≠ 3</code>) and gives one.
          </Run>
          <Run id="verifyDomain">
            Now put the same test in the domain and the claim holds. Domain matches run{" "}
            <em>outside</em> the check, so an argument that fails them simply wasn't a call of{" "}
            <code>f</code>. And what they establish (<code>x = 3</code>) is known in the body.
          </Run>
          <p>
            In funl, a skolem is a value of the machine like the others, an unknown constant. It is{" "}
            <T k="ground" />, which means it binds a logic variable like any value does, it crosses
            the boundary of a search with no proxy, and nothing can bind it. So what verify proves
            is a statement about ground arguments (we'll come back to this at the end of the
            section).
          </p>
          <p>
            So far so good. But what should the machine do when the body asks something about the
            skolem that nobody can answer? Take a simple function
          </p>
          <Run id="verifySplit">
            Is <code>x &gt; 0</code>? It depends on the argument. Verify reports nothing here, and
            the <code>step it</code> link opens the debugger on this verification.
          </Run>
          <p>
            The machine can't pick one answer, and it can't wait either. So it takes both. What is
            known about the skolem is not kept in the value, it's kept in a <T k="world" />. A world
            is one copy of the whole verification (the store, the pending work, the nested searches)
            together with the assumptions made so far. Here is what happens at a test on the skolem:
          </p>
          <ol>
            <li>
              The machine asks the world. If the assumptions already imply the answer, the test
              succeeds or fails as usual, and there's nothing else to do
            </li>
            <li>
              Otherwise the whole world is replaced by 2 copies, one that assumes the test holds and
              one that assumes it doesn't. A copy whose assumptions can't hold together stands for
              no argument, so it is thrown away. We say it is <T k="discharged" />
            </li>
            <li>The test then runs again in each copy, and this time it has a definite answer</li>
          </ol>
          <p>
            Notice that it's the <em>world</em> that splits, and not the search the test sits in.
            Why? Think about <code>if (x &gt; 0)</code>. If we forked inside the condition like a
            choice does, the <code>if</code> would see an alternative that succeeds, and it would
            always take <code>then</code>. With a split, each world has its own <code>if</code>, and
            inside a world the condition is just true or false. So choice, <code>one</code>,{" "}
            <code>all</code>, <code>if</code>, <code>for</code> and the scheduler are the ones of
            Part II, untouched.
          </p>
          <Fig
            caption={
              <>
                Here is the verifier running live. For each function that declares an effect, we see
                the worlds its run split into, with what each one assumes (read it from the root
                down) and how it ended. You can edit the source.
              </>
            }
          >
            <Worlds ids={["split", "implied", "cover", "stuck"]} />
          </Fig>
          <p>
            When no world can run any more, we read the verdict off the worlds. A world that failed
            in the parameter's match is fine, since it was not a call. A world whose check passed is
            fine too. A world where the body gave a count that the effect doesn't allow (or where a
            check inside the body broke) is a violation, and its assumptions describe the arguments
            that do it. Finally, a world that can't finish is reported as "may get stuck" (more
            about this one later). If every world is fine, the function is <em>proved</em>.
          </p>
          <Run id="verifyCover">
            Each alternative may fail, but one of the 2 always succeeds. A split on{" "}
            <code>x &gt; 5</code> is all it takes, and then each world has exactly one result. (This
            example has a story, we'll see in the section on the analysis why funl used to flag it.)
          </Run>
          <p>
            Now, what should the diagnostic look like? Saying "this function may fail" about a body
            of 50 lines is not very helpful. So a finding of verify comes with 3 things. They are
            the code to blame, which is the step that failed in the world that broke the claim, the
            assumptions of that world, and (when one is found) a call that shows it.
          </p>
          <Run id="effects">
            Here we have the same comparison in 2 functions. Wrap the body of <code>safe</code> as{" "}
            <code>
              if (n &gt; 0) then {"{ n }"} else {"{ 0 }"}
            </code>{" "}
            and the finding goes away.
          </Run>
          <p>
            We saw in Part I that an <code>if</code>, a <code>one</code> or an <code>all</code>{" "}
            consumes the failures of what it runs. Verse, the language as it is shipped, makes a
            rule of this on its surface. It says that a failable expression may only appear in a{" "}
            <T k="failureContext" />. We didn't implement that rule though, we got it back as a
            by-product. A failure that is consumed this way never reaches the check of the function,
            so no world breaks because of it. There's one caveat, a context can itself fail, like{" "}
            <code>one</code> does when its body gives nothing, and then the context is what the
            finding blames.
          </p>
          <p>
            Now back to "ground". A call that passes an unknown (a logic variable, this time) is
            outside the proof, since the body might bind the unknown and behave differently. So that
            call is checked again where it's made.
          </p>
          <Run id="verifyGround">
            <code>f</code> is proved as declared, because its worlds are <code>i = 0</code>,{" "}
            <code>i = 1</code> and the rest, and each one has at most one result. The call{" "}
            <code>f[i]</code> passes an unknown, forks over both positions, and is reported at the
            call. (This report comes from the analysis, which still looks at the calls outside any
            verified function. To be honest, the last words of its message name the wrong reason
            here. The verdict is right.)
          </Run>
          <Aside label="when it runs">
            A verification starts where the machine makes the closure, with whatever it captures,
            and it runs beside the program without changing what the program does. Every closure
            that the program's own run makes of a declared function is verified. A function made{" "}
            <em>inside</em> a verification is not verified there (same as the authors), its calls
            are simply run. And a declared function that the run never makes has no verdict from
            running.
          </Aside>
        </>
      ),
    },
    {
      id: "facts",
      title: "What a world assumes",
      body: (
        <>
          <p>
            We said that a world carries its assumptions. If you know <T k="symbolicExecution" />,
            this is the <T k="pathCondition" />. So what is in it exactly? There are 4 kinds of
            things:
          </p>
          <Table
            head={["The world keeps", "For example", "It comes from"]}
            rows={[
              [
                "facts about the unknown integers",
                <code key="1">x ≤ 5</code>,
                "a comparison or an equation that had to split",
              ],
              [
                "what each unknown may still be: an integer, a tuple, a function, a reference",
                <code key="2">x is an integer</code>,
                <>
                  an annotation like <code>x: int</code>, or an operation that needs an integer
                </>,
              ],
              [
                "the items of an unknown that is assumed to be a tuple",
                <code key="3">argument is a tuple of 2</code>,
                <>
                  a match against <code>(a, b)</code>: the items are fresh unknowns
                </>,
              ],
              [
                <>
                  whether a call to a <code>&lt;decides&gt;</code> function returned
                </>,
                <code key="4">pos[x] returns</code>,
                "a call taken by its declaration (next section)",
              ],
            ]}
          />
          <p>
            There is one design choice here that removes a whole class of problems, and it is that{" "}
            <strong>the assumptions are about constants</strong>. A skolem never changes, so what a
            world assumes about it holds everywhere in that world, in every branch and inside every
            search. There's no question of where a fact starts or stops being valid.
          </p>
          <Run id="verifyEscape">
            This one looks tricky. <code>x &gt; 5</code> is tested inside <code>all</code>, which
            also succeeds when its body fails. But the test splits the whole world. Where{" "}
            <code>5 &lt; x</code>, the later <code>x &gt; 3</code> holds. Where <code>x ≤ 5</code>,
            it has to split again, and the copy with <code>x ≤ 3</code> has no result. So{" "}
            <code>k</code> is flagged, and it should be. The finding comes with an example.
          </Run>
          <p>
            Now let's look at the facts more closely. Every unknown integer is a symbol plus a
            literal offset, so <code>x</code> and <code>x + 1</code> are the same unknown seen from
            2 places, and <code>x + 1 &gt; x</code> needs no assumption at all. The facts of a world
            are a set of <T k="differenceConstraint">difference constraints</T> over these symbols,
            kept as a closed <T k="zone" />. Closed means that every implied bound is already in the
            matrix, so asking whether the facts <T k="entails">entail</T> a comparison is a lookup.
          </p>
          <Fig
            caption={
              <>
                Here is <code>src/solver.ts</code> on its own. Type some facts and a question. An
                edge from <em>a</em> to <em>b</em> of weight <em>k</em> reads <em>a − b ≤ k</em>,
                and the vertex 0 stands for the constant zero. The cells in blue are bounds derived
                by the closure.
              </>
            }
          >
            <ZoneLab />
          </Fig>
          <p>
            The solver has 3 possible answers, and they map directly onto what the machine does at a
            comparison. If the comparison is entailed, it succeeds and the machine goes on, with no
            split. If it's refuted, it fails. Otherwise the world splits, and each copy adds one
            answer to its facts. If the facts of a copy turn out to be unsatisfiable (a{" "}
            <T k="negativeCycle" /> in the graph), the copy is discharged.
          </p>
          <p>
            The other operations ask their own questions, and the table below has the main ones. An
            operation that has no question to ask, like indexing an unknown or touching a reference,
            is <em>not modelled</em>. In that case the world is abandoned and running has no verdict
            for the function (we'll see what happens then).
          </p>
          <Table
            head={["An operation on an unknown", "What it asks the world"]}
            rows={[
              [
                <>
                  <code>a &lt; b</code> and the other comparisons
                </>,
                "is each operand an integer? then the comparison itself",
              ],
              [
                <>
                  <code>x + 1</code>, <code>x - 1</code>
                </>,
                "is it an integer? the result is the same unknown with a new offset",
              ],
              [
                "other arithmetic",
                "is it an integer? the result is a fresh unknown integer, with the bounds that the operands give",
              ],
              [
                <>
                  <code>x = 3</code>, <code>int[x]</code>
                </>,
                "what it is, then (for the equation) whether it equals 3",
              ],
              [
                <>
                  <code>x = (a, b)</code>
                </>,
                "is it a tuple of 2? if yes its items are fresh unknowns, matched as usual",
              ],
              [
                <>
                  <code>t[x]</code> with <code>t</code> a known tuple
                </>,
                <>
                  is it an integer? then <code>x = 0</code>, <code>x = 1</code>, … one position at a
                  time
                </>,
              ],
            ]}
          />
          <p>
            The third row deserves an example. A product is outside what difference constraints can
            say, so <code>x * 2</code> is a new unknown. But it's not a blank one.
          </p>
          <Run id="verifyMult">
            This one is proved, because <code>x ≥ 0</code> times 2 is at least 0, and the new
            unknown starts with that bound. Change the test to <code>x * 2 &gt; x</code> and it is
            flagged, rightly (try <code>f[0]</code>). Delete <code>: nat</code> and it's flagged
            too.
          </Run>
          <p>
            In fact a computed integer only keeps <em>bounds</em>, and this has a price. The facts
            may describe a path that no argument takes. For example nothing in the facts says that{" "}
            <code>x * x</code> can't be negative. Such a world can only add a finding that isn't
            real, it can never hide one, and we'll see in the section on soundness how funl tells
            you about it.
          </p>
          <Aside label="beyond the authors">
            Our solver sharpens a bound with a disequality (<code>n ≥ 0</code> and{" "}
            <code>n ≠ 0</code> give <code>n ≥ 1</code>), which is what <code>fact</code>-shaped
            recursion needs, and it keeps bounds on sums and products. The authors' Bellman–Ford
            solver does neither, and rejects those functions.
          </Aside>
        </>
      ),
    },
    {
      id: "calls",
      title: "Calls: taken by declaration, inlined, or summarized",
      body: (
        <>
          <p>
            Our functions so far called nobody. What should a verification do when the body calls
            another function? We'll answer in 3 steps, one per kind of callee.
          </p>
          <p>
            <strong>The callee declares an effect and a range.</strong> Then we have a contract, and
            we can use it without looking inside. The call is{" "}
            <T k="takenByDeclaration">taken by its declaration</T>. This means the parameter's match
            and the domain run for real (so a call outside the domain is still found), but the body
            doesn't run. Instead the call gives what the effect says, namely one result for{" "}
            <code>&lt;succeeds&gt;</code>, a failure for <code>&lt;fails&gt;</code>, and for{" "}
            <code>&lt;decides&gt;</code> the world splits on whether the call returns. And the
            result? It's a fresh unknown, on which we run the range. A world where the range rejects
            the unknown is discharged, since no call that returns comes back with such a result.
          </p>
          <Run id="verifyDeclared">
            <code>f</code> is proved without looking at the body of <code>g</code>.{" "}
            <code>g[x] &gt; x</code> holds because the range of <code>g</code> says so (and it
            mentions its parameter). <code>g</code> is verified on its own. Now weaken the range to{" "}
            <code>r &gt;= n</code>. <code>g</code> is still fine, and <code>f</code> isn't.
          </Run>
          <p>
            Observe that we <em>run</em> the range on the unknown, we don't just assume its checks.
            A range is a function, so it could return something other than what it checked. Since
            the result of the call is whatever the range returns, a range that changes its value
            can't fool the caller.
          </p>
          <p>
            <strong>The callee declares no range.</strong> Then there's no contract to use, and the
            call is inlined, i.e. the body of the callee runs on the unknowns, like the rest. (A
            range with no effect next to it is inlined too, because nothing would bound the number
            of results.)
          </p>
          <Run id="verifyInline">
            <code>g</code> declares nothing. Its body runs inside the world of <code>f</code>, so{" "}
            <code>g(x)</code> is <code>x + 1</code>, the same unknown with an offset, and the
            comparison holds with no split. Change the body of <code>g</code> to <code>n - 1</code>{" "}
            and the finding says that <code>f</code> fails on every call.
          </Run>
          <p>
            <strong>The callee is already running.</strong> In other words, the call is recursive.
            Here inlining would never end, because the argument is unknown, so nothing tells the
            unfolding when to stop. This is exactly what happens to the authors' rewriter on a
            recursive function with no declared range, it times out. So funl doesn't unfold. A
            recursive call is taken by the function's <em>own</em> declaration, before anything is
            proved.
          </p>
          <Run id="verifyRecursion">
            In the world of <code>1 ≤ n</code> the body calls <code>f</code> again. The call gives
            one result, as declared, and the world returns once. Proved.
          </Run>
          <p>
            If this looks like an <T k="inductionHypothesis" />, it's because it is one. We assume
            the claim for the recursive calls while we check it for the body. The argument works for
            the property we're claiming, which is <T k="partialCorrectness" />. A run that ends made
            finitely many steps, each recursive call in it is a strictly shorter run, and the claim
            is only ever used on those. (It's an argument, written down in the design note. It is
            not a mechanized proof.)
          </p>
          <p>
            But wait, <code>n + f[n - 1]</code> needs the result to be an integer, and{" "}
            <code>f</code> declares no range. Where does that come from? This is the one thing that
            funl adds to the authors' design. The older analysis (we'll meet it in a moment) has
            already inferred a <T k="summary" /> of <code>f</code>, here "returns an integer", and
            the unknown result is given that kind. The analysis computes it on its own, without the
            verifier, so nothing assumes what it is proving. Put another way, the analysis supplies
            what a missing range would have said, and the machine checks with it.
          </p>
          <Run id="verifyInduction">
            The domain of a recursive call runs for real too. In the else, <code>n ≥ 1</code>, so{" "}
            <code>n - 1</code> passes <code>nat</code>. Now change the test to <code>n &lt; 0</code>
            . Then <code>n - 1</code> may be −1, which is outside the domain, and both verify and
            the machine object.
          </Run>
          <Aside label="termination">
            <code>f := (n: int)&lt;succeeds&gt; =&gt; f(n)</code> is proved. No run of it ends, so
            no run gives a wrong number of results. The authors make the same choice for a function
            with a range.
          </Aside>
          <p>
            There's a limit though. A summary only carries the <em>kind</em> of the result (integer,
            tuple, function, reference). It says nothing about how big an integer is.
          </p>
          <Run id="verifyNoRange">
            Every run of this <code>f</code> keeps its effect, and it's flagged anyway, because
            nothing says that <code>f[n - 1]</code> is at least 0. It's conservative, not wrong, and
            the message admits that no example was found. Declare the range (
            <code>&lt;succeeds&gt;: nat =&gt;</code>) and it's proved.
          </Run>
          <Run id="verifyRanges">
            Here are both kinds of range at work. <code>y &gt;= 0</code> holds by the range of{" "}
            <code>down</code>, and <code>g(y) &gt; y</code> by the range of <code>g</code>. Delete{" "}
            <code>: nat</code> from <code>down</code> and <code>y &gt;= 0</code> is no longer known,
            since an effect alone says nothing about the result.
          </Run>
          <Fig
            caption={
              <>
                The same figure as before, on functions that call. An unknown result is printed as
                the call it comes from, like <code>g[x]</code>.
              </>
            }
          >
            <Worlds ids={["declared", "recursion", "noRange", "discharged"]} />
          </Fig>
          <p>
            There is a catch in "taken by its declaration", which is that we rely on a claim that
            may be false. Look at the last tab of the figure, or at the same program here
          </p>
          <Run id="verifyDischarged">
            <code>f</code> is proved, and <code>f[0]</code> fails. Is that a bug? No, because{" "}
            <code>f</code> is proved <em>relative to</em> <code>g</code>, whose range rules out the
            world of <code>x ≤ 0</code>. And <code>g</code> doesn't keep its declaration, which is
            what verify reports. In the debugger, the row of <code>f</code> reads "relative to g,
            which may fail".
          </Run>
          <p>Let's recap how a call is handled inside a verification:</p>
          <Table
            head={["A call to", "Is", "The result is"]}
            rows={[
              [
                "a function with an effect and a range",
                "taken by its declaration",
                "a fresh unknown that the range accepts",
              ],
              ["a function with no range", "inlined", "whatever its body gives"],
              [
                "a function already running, with an effect",
                "taken by its declaration (induction)",
                "an unknown that its range accepts, or else of the kinds the analysis inferred",
              ],
              [
                "a function already running, with no effect",
                "not modelled",
                "none: the verdict is unknown",
              ],
              [
                "an unknown function",
                "see the next section",
                "what its function type says, if it has one",
              ],
            ]}
          />
          <Aside label="the small print">
            There are cases where we can't use a declaration. If the argument of the call (or what
            the callee captures) still holds a logic variable, the body might bind it, so the call
            is inlined instead. A recursive call can't be inlined, so in that case the verdict is
            unknown. A closure made inside the verification is inlined too, because nobody verified
            it.
          </Aside>
        </>
      ),
    },
    {
      id: "higher-order",
      title: "Functions as arguments",
      body: (
        <>
          <p>
            Now let's see what happens with higher-order functions. When verify runs the body of{" "}
            <code>apply</code>, the parameter <code>f</code> is part of the skolem: it's a function
            nobody can look inside. All we know about it is its declared type, which at run time is
            a <T k="contract" />. So verify just trusts the contract. A call to the unknown function
            is taken by the declaration that its type gives, i.e. the type's effect, and a fresh
            unknown that the type's range accepts.
          </p>
          <p>
            Of course this trust has to be justified somewhere, and this happens at the point where
            a <em>known</em> function is matched against the type. There, the wrapper that the
            contract builds is verified like any other function, and it has the body of the known
            function inside it.
          </p>
          <Run id="verifyHigherOrder">
            <code>apply</code> is proved under its assumption. The finding is on the type, with{" "}
            <code>gg</code> inside. The type promises to succeed on every int, and the{" "}
            <code>nat</code> check of <code>gg</code> fails below 0. It says "no example found"
            because a function type isn't something we can call on its own to show you. (The second
            line is the analysis, which reports the same thing at the call.) Change <code>gg</code>{" "}
            to take an <code>int</code> and both go away.
          </Run>
          <p>
            What we just saw is <T k="contravariant">contravariance</T>, and nobody wrote a
            subtyping rule for it. The domain of the wrapper is <code>:int</code>, so its
            verification runs <code>gg</code> on an arbitrary integer. The domain of <code>gg</code>{" "}
            itself is narrower, so the call may fail, and the claim breaks. The direction simply
            comes from who supplies the argument.
          </p>
          <p>
            What happens if the parameter has no type? Then a call <code>f[x]</code> on the unknown
            could be a function of any effect, a tuple, or neither. Verify doesn't guess. The
            function has no verdict from running, and what we see are the findings of the analysis
            ("may fail" and "may give several results", which is all one can say).
          </p>
          <Aside label="what the trust covers">
            The type is assumed only for the verified function's own typed parameter. The result of
            the unknown function is taken for a known value only where the type's range leaves it an
            integer. And a recursive function with a function-typed parameter has no verdict from
            running, because verify gives up at the recursive call. These 3 are choices of mine, on
            the cautious side.
          </Aside>
        </>
      ),
    },
    {
      id: "analysis",
      title: "Where the analysis still works",
      body: (
        <>
          <p>
            Before verify ran on the machine, funl had another verifier: an{" "}
            <T k="abstractInterpretation">abstract interpreter</T>, in <code>infer.ts</code>. It is
            still there, and it still has a job. Here is what it does today:
          </p>
          <ol>
            <li>
              It computes a shape and a count for every expression, and a signature for every
              function, with nothing declared. That's what the Core view of the debugger shows for
              each node
            </li>
            <li>
              It supplies the summary of a recursive function, as we saw in the previous section
            </li>
            <li>
              It checks the heap effects, and the checks and calls that are outside any verified
              function
            </li>
            <li>
              It looks for findings where running has no verdict (the fallback). We'll see that this
              is less than a verdict
            </li>
          </ol>
          <p>Let's see how it works, and then why it's no longer the one that decides.</p>
          <p>
            For every node of the core, the analysis computes 2 things. The first is its{" "}
            <em>shape</em>, which is a set of values: <code>int</code>, <code>(int, int)</code>,{" "}
            <code>[]int</code> for tuples of any length, a function, a reference, a union of these,{" "}
            <code>any</code>, or the empty set. The second is its <T k="count" />, a range that
            tells how many results the node can give.
          </p>
          <p>
            Shapes form a <T k="lattice" /> in the usual way, with one twist that comes from the
            language. A choice <T k="join">joins</T> shapes, like branches do in any analysis. But
            an equation <T k="meet">meets</T> them: after <code>a = b</code> succeeds, both sides
            are in the intersection, and an empty intersection means the equation can't hold.
            Narrowing by equations is the logic programming half of the lattice.
          </p>
          <p>
            Counts have their own arithmetic. There's nothing fancy here, it's just the semantics of
            Part I read off as numbers:
          </p>
          <Table
            head={["Expression", "Count", "Because"]}
            rows={[
              [<code key="1">a | b</code>, "count(a) + count(b)", "choice concatenates"],
              [<code key="2">a; b</code>, "count(a) × count(b)", "b runs once per result of a"],
              [<code key="3">fail</code>, "0..0", ""],
              [
                <code key="4">a = e</code>,
                "count(e) × how surely it unifies",
                "1 if it binds a fresh unknown, 0..1 if it compares, 0 if shapes cannot meet",
              ],
              [
                <code key="5">one {"{e}"}</code>,
                "min(count(e), 1) at each end",
                "first result only",
              ],
              [<code key="6">all {"{e}"}</code>, "1..1", "always one tuple"],
              [
                <code key="7">
                  if (c) then {"{a}"} else {"{b}"}
                </code>,
                "count(a) ⊔ count(b)",
                "one body runs; c's failure is consumed",
              ],
              [
                <code key="8">for (c) {"{e}"}</code>,
                "count(e) ^ count(c)",
                "a tuple per combination of body results",
              ],
            ]}
          />
          <p>
            In fact the 3 effect names of Verse are the 3 smallest ranges: <code>fails</code> is
            0..0, <code>decides</code> is 0..1 and <code>succeeds</code> is 1..1. Anything else is
            printed as the range.
          </p>
          <Fig
            caption={
              <>
                Here is the analysis running live. On the left a program you can edit, on the right
                its core. Hover any core node to see its shape and count, click to keep it selected.
              </>
            }
          >
            <XRay ids={["meet", "product", "one", "fact"]} />
          </Fig>
          <Aside label="no annotations needed">
            Notice that <code>fact</code> gets the signature{" "}
            <code>(int)&lt;succeeds&gt; =&gt; int</code> with nothing declared. The analysis is
            whole-program and follows calls, that's why it can afford to have no type variables.
          </Aside>
          <p>
            If you open <code>infer.ts</code> looking for typing rules, you won't find any. What
            you'll find is a second evaluator. It walks the core in evaluation order like the
            machine does, it has a store of cells like the machine has, and it unifies terms like
            the machine does, with the following changes:
          </p>
          <Table
            head={["", "The machine", "The analysis"]}
            rows={[
              [
                "A value is",
                "an integer, tuple, closure, reference, or unbound variable",
                "a cell, a tuple of terms, or a value known only by its shape",
              ],
              [
                "Unifying gives",
                "success or failure",
                <>
                  a count: <code>1..1</code> surely, <code>0..1</code> maybe, <code>0..0</code>{" "}
                  never
                </>,
              ],
              [
                <code key="c">a | b</code>,
                "forks: two branches, for good",
                "runs both on copies of the store, then joins the stores into one",
              ],
              [
                "A call",
                "runs the body",
                "analyzes the body for this argument; recursion iterates",
              ],
              [
                "A reference",
                "a cell in the branch's heap",
                "its allocation site, holding every write",
              ],
            ]}
          />
          <Fig
            caption={
              <>
                Where the two part ways. The machine keeps every alternative as a separate branch.
                The analysis explores each alternative once, then merges what they know. So its cost
                follows the size of the program and not the number of answers.
              </>
            }
          >
            <ForkJoin />
          </Fig>
          <p>
            Now let's look at calls. Open the tab "Recursion iterates to a fixpoint" in the figure
            below and click <code>nat[0]</code>. How do we get <code>1..∞</code> for it? We analyze
            the body of <code>nat</code> for this argument, and when we meet the recursive call we
            answer with the current approximation of the call we're inside (we start from "no result
            yet"). Then we repeat with what we got, until nothing moves. That's a <T k="fixpoint" />
            . A count that keeps growing is <T k="widening">widened</T> to ∞ after 3 rounds, and a
            tuple that keeps nesting is cut off at depth 4 (the exact numbers are arbitrary, bigger
            ones would give a bit more precision, what matters is that the iteration ends). More
            generally, calls are analyzed <T k="polyvariant" />, i.e. we analyze the body again for
            each distinct argument shape and capture state, and we cache the result under that key.
            This fixpoint is where the summary of a recursive function comes from.
          </p>
          <Fig
            caption={
              <>
                Here are 3 things that an analysis based on shapes alone would miss: identity
                through a call, the unbounded count of a recursive generator, and the content of a
                reference.
              </>
            }
          >
            <XRay ids={["identity", "generator", "heap"]} />
          </Fig>
          <p>
            The analysis has a verify of its own too. It analyzes the body of a declared function
            once on an argument known only as "some ground value", and it keeps facts along the way,
            in the same zones as the worlds do. So why isn't it enough? Because of the join. Where 2
            paths meet, only what <em>both</em> imply survives, and a disjunction is exactly what
            doesn't.
          </p>
          <Fig
            caption={
              <>
                What a join gives up. These are the findings of the analysis, not the verdicts of
                verify. Compare the last tab with the same function in the figure of worlds above.
              </>
            }
          >
            <XRay ids={["forgets", "join", "cover"]} />
          </Fig>
          <p>
            After <code>x := (1 | 2)</code> the analysis has a single <code>x</code>, and all it
            knows is <code>1 ≤ x ≤ 2</code>. It can't say "<code>x</code> is 1, or <code>x</code> is
            2", so each test on <code>x</code> only decides, and the program comes out as{" "}
            <code>0..2</code> where the machine gives exactly 2 answers. The same thing happens with
            the 2 alternatives of <code>h</code>. Each one may fail, the join adds the counts, and{" "}
            <code>one</code> of <code>0..2</code> is <code>decides</code>. Proving{" "}
            <code>&lt;succeeds&gt;</code> takes a case split on <code>x &gt; 5</code>, which is
            precisely what a join throws away. The authors' verifier splits, and now funl's does
            too. That's the whole reason for the change.
          </p>
          <p>
            On the other hand, there are things that running doesn't model, and the first one is
            state. The authors' rewriter has no state at all, so here funl is past its reference,
            and we follow the effect names of shipped Verse. Inside a verification, any operation on
            a reference makes the world give up, and we fall back to the analysis.
          </p>
          <Run id="verifyFallback">
            <code>c</code> is a var, so the verification of <code>f</code> stops at the read. The
            finding is marked "by analysis". And the analysis doesn't know what <code>c</code> holds
            when <code>f</code> is called (reading a var gives a value known only by its shape), so
            it says "may fail". Change <code>&lt;succeeds&gt;</code> to <code>&lt;decides&gt;</code>{" "}
            and the finding goes away, and a muted line says "by analysis: no finding".
          </Run>
          <p>
            Does "no finding" mean proved? No, and funl is careful not to say so. Only the machine
            is allowed to say "proved". That word claims that no call breaks the effect{" "}
            <em>or gets stuck</em>, and the analysis never looks for a stuck run (it's also silent
            on some calls that error). So when running has no verdict and the analysis finds
            nothing, the function is shown as <T k="unrefuted">"no finding"</T>, with the reason why
            running gave up.
          </p>
          <p>Now the heap effects themselves. Let's start from an example</p>
          <Run id="heapEffects">
            <code>count</code>'s var never leaves, so the analysis has nothing against it (that's
            what the muted line says, no finding, which is not "proved"). <code>add</code> touches{" "}
            <code>total</code>, which it captured.
          </Run>
          <p>
            So the claim to check is about state <em>outside</em> the call. A function that makes a
            var, uses it and drops it is <code>&lt;computes&gt;</code>, exactly as a pure function
            with a local accumulator should be. The analysis records every read, write and
            allocation of its hypothetical call. When it ends, it classifies each location. A site
            that the call allocated is its own, unless a reference from it can get out, be it
            through the result, through a closure in the result, into a location that is outside, or
            into an unknown function. The operations on the call's own locations are ignored. The
            rest are the heap effects of the function.
          </p>
          <Run id="verifyLeak">
            The var itself is local, but the returned closure captures it, so it outlives the call.
            That is an allocation the caller can observe.
          </Run>
          <Aside label="the cost of sites">
            For the analysis a location is an <T k="allocationSite" />, not a reference, and its
            content is everything ever written there (a <T k="flowInsensitive" /> heap). So the site
            a call allocates at also stands for the references that earlier calls made there. If one
            of those can reach this call, the site is no longer the call's own.
          </Aside>
          <Aside label="a known blind spot">
            The analysis follows evaluation order, not suspension. Stuck work is never called stuck
            by it. An operand of the wrong shape counts as failing, and one that is still unknown as
            "may fail". Running doesn't have this problem, since it <em>is</em> the machine.
          </Aside>
        </>
      ),
    },
    {
      id: "soundness",
      title: "What does verified mean?",
      body: (
        <>
          <p>
            It's time to say precisely what "proved" claims. Let's build it piece by piece, starting
            from 2 examples.
          </p>
          <Run id="verifyStuck">
            <code>x</code> has no annotation. Where it is an integer, <code>f</code> returns. Where
            it isn't, <code>x + 1</code> waits for an integer that never comes, as a run of{" "}
            <code>f[()]</code> does. Write <code>(x: int)</code> and it's proved.
          </Run>
          <p>
            So "doesn't get stuck" is part of the claim, and this is new. A run that is{" "}
            <T k="stuck" /> gives neither a result nor a failure, so it has a verdict of its own.
          </p>
          <p>
            The authors reject a function on a stuck copy, like on any other violation. funl names
            the reason. There's one exception, which is mine: a world that is stuck while the
            parameter's match still waits (think of <code>x: nat</code> with an untyped{" "}
            <code>nat := (n =&gt; {"{ n >= 0; n }"})</code>, called on a tuple) is not counted
            against the function. It's the type's doing, and it shows as a note. In the same way, a
            check that ends while the parameter's match still waits is not a call.
          </p>
          <p>The second example is about a capture that is bound late</p>
          <Run id="verifyLate">
            Every world of <code>g</code> gives one known result, and the worlds of <code>f</code>{" "}
            would add up to "proved" too. But <code>f[0]</code> runs while <code>c</code> is still
            unknown, the call binds it once in each alternative, and we get 2 answers. So neither
            function is proved. <code>g</code> reads "no finding", and <code>f</code> has the
            findings of the analysis.
          </Run>
          <p>Now here is the statement funl aims for, in full:</p>
          <blockquote>
            If a function is reported proved, then for every ground argument on which its
            parameter's matches succeed, the checked body gives a number of results that the effect
            allows, breaks no check inside it, and doesn't get stuck. This holds provided that (1)
            each function-typed part of the argument keeps its type, (2) the captures are as the
            program finally binds them, and the run calls the function only once they are so bound,
            (3) every callee it relied on keeps its declaration, and (4) the run is not cut by
            divergence or by the nesting limit.
          </blockquote>
          <p>We've met the 4 provisos already. Let's go through them:</p>
          <ol>
            <li>
              The first one is the trust in a <T k="contract" />. It is checked where a known
              function meets the type
            </li>
            <li>
              The second one is what we just saw, a function that captures a variable which is bound
              later. The verification sees the final binding. But a call made <em>before</em> the
              binding doesn't. It sees an unknown, and it may even bind it itself. So a function
              that the run calls while something it captures (directly or through a captured
              function) is still unknown is never proved. Its verdict from running is unknown
            </li>
            <li>
              The third one is "relative to". A callee that breaks its declaration is reported
              itself, and the caller stays proved relative to it. So "proved" has to be read with
              the list of what it relies on, which the debugger shows on the row
            </li>
            <li>
              The last one is <T k="partialCorrectness" />, i.e. the claim is about the runs that
              end
            </li>
          </ol>
          <Aside label="once per alternative">
            If the parameter's match itself makes a choice, as with a type{" "}
            <code>t := (n =&gt; (n | n))</code>, each alternative is a world and the effect is
            checked for each one on its own. So a call gives the body's results once per
            alternative. It's the same for the authors.
          </Aside>
          <p>
            What does "unknown" mean then? It's what running says when it ran out of budget (a
            verification has a budget of steps, of worlds, and of assumptions on one path), when the
            body does something that worlds don't model, like the references above, or when the
            second proviso doesn't hold. There's also a budget for the verifying run as a whole
            (20,000 steps on this page), and it is stricter. If that run is cut, <em>every</em>{" "}
            function is unknown, even the ones whose worlds all ended well. Why? Because a branch of
            the program is still running, and it may make the function again with other captures, or
            call it before a capture is bound. So a run that is cut proves nothing, and the row in
            the debugger says "budget". When running says unknown, it didn't guess. What is shown
            then comes from the analysis. If it has findings, the function is violated, "via
            analysis". If it looked and found nothing, we get the "no finding" of the previous
            section. And if it didn't look either, the debugger tags the function "not checked", and
            the examples of this guide print "has no verdict". So in all a function reads proved,
            violated, stuck, no finding or not checked, and only the machine says the first and the
            third.
          </p>
          <p>
            What about the findings? Every finding is a "may", and funl tries to back it with a real
            call. The assumptions of the world usually give a candidate argument. But a candidate is
            not shown on the word of the assumptions alone. The function is first run on it, on the
            ordinary machine, and it becomes the example (the <code>e.g. f[0]</code> we saw) only if
            that run does what the finding says. Otherwise the function is run on a grid of ordinary
            arguments, to look for a run that shows the finding. And when nothing shows it, or when
            the function can't be run on its own (a function type, a function with a function-typed
            parameter, a function that isn't defined at top level), the finding stays but it says
            so.
          </p>
          <Run id="verifyNoExample">
            No integer has a negative square, but the facts only keep bounds, so the world of{" "}
            <code>x * x &lt; 0</code> exists, and it is stuck on <code>() + 1</code>. The finding
            reads "may get stuck (no example found)". The verdict isn't softened, a function with
            such a finding is never proved.
          </Run>
          <p>
            Before we look at the status of all this, let's see what kind of tool verify is. There
            are 2 ways for a program to establish that a claim holds. A <T k="proofChecker" /> is
            handed the proof, and it only verifies that each step follows the rules. A{" "}
            <T k="prover" /> is handed only the claim, and it has to search for the proof itself.
            It's a bit like the difference between marking a student's solution and solving the
            exercise yourself.
          </p>
          <p>
            A proof assistant like Coq works the first way. The program you write there <em>is</em>{" "}
            the proof, and type checking it is the checking (its tactics do search, but they have to
            hand a proof to a small kernel, so only the kernel needs to be trusted). Prolog works
            the second way. The program is a list of rules, the query is a claim, and running it is
            the search. Each answer is a proof that was found.
          </p>
          <p>
            funl works the second way too, and at 2 levels. Running a program searches for values
            that make its equations hold, like Prolog does. And verify searches for a proof of a
            claim about <em>every</em> argument. In fact its moves are the usual ones of a proof on
            paper. The unknown argument is "take any <code>n</code>", a split is a proof by cases,
            and a call taken by its declaration plays the role of the <T k="inductionHypothesis" />.
          </p>
          <p>
            What does it change in practice? It changes what we have to trust. Verify doesn't write
            its proof down in a form that a smaller program could check again (the tree of worlds is
            the closest thing we have). So trusting "proved" means trusting all the machinery of
            this part, not a small kernel. Note that the type checker of most languages is in the
            same situation, it doesn't give a proof either. But its rules are fewer and much older
            than ours.
          </p>
          <p>
            Now, what is the status of all this? The verifier is <T k="sound" /> by intent. A split
            loses nothing, and an approximation of the facts (a bound instead of a product, a fact
            dropped past the cap of 32 symbols) can only keep a world that no argument takes, i.e.
            add a "may". But there is one place where a world could be <em>missing</em>, and it's
            the recursive call with no range. Its result takes its kinds from the summary of the
            analysis, and a <code>&lt;succeeds&gt;</code> call whose summary has no result at all is
            discharged. So if the analysis missed a kind of result, some run would take a world that
            the verification never had. And the analysis is not proved either, it's only fuzzed
            against the machine. None of the rest is proved too. In particular "doesn't get stuck"
            rests on an argument that the step taken for a call waits wherever the call's own work
            could wait, and that argument is made case by case and tested on a grid. So we test
            against the one thing that is authoritative, the machine:
          </p>
          <Table
            head={["Oracle", "What it catches"]}
            rows={[
              [
                "Replay",
                "every finished world gives several arguments that satisfy its assumptions; the ordinary machine, run on each, must end as the world says",
              ],
              [
                "The grid",
                "a function reported proved is run on a grid of arguments; every run that ends must keep the effect, and none may be stuck in the body",
              ],
              [
                "The verdict table",
                "66 small functions, many translated from the authors' tests, each with the verdict of the analysis, of verify, and the authors' own (as measured with their tester, see the three-way comparison in docs/verify-machine.md)",
              ],
              [
                "With and without",
                "every example of the debugger gives the same status, answers and branches whether verify runs beside it or not",
              ],
              [
                "The solver against brute force",
                "every entailment checked by enumerating integers in a box",
              ],
              [
                "Fuzzing the analysis",
                "random functions are analyzed, then run on a grid of arguments; an accepted function must keep its effect on each",
              ],
            ]}
          />
          <p>
            On the table, replay ran 187 worlds on 695 arguments with no mismatch, and the grid held
            56 proved functions to 2434 runs (the 16 worlds that replay can't run are the ones that
            took a call by its declaration. No argument determines the callee's result there, which
            is why the grid exists).
          </p>
        </>
      ),
    },
    {
      id: "authors",
      title: "How it compares with the authors",
      body: (
        <>
          <p>
            The authors' verifier is their rewriter, run on skolems. We ran the 66 rows of the table
            through 3 verifiers: funl's analysis, funl's verify, and the authors' tester. Here is
            how the verdicts fall:
          </p>
          <Table
            head={["Rows", "", "Which ones"]}
            rows={[
              ["48", "all 3 agree", ""],
              [
                "5",
                "verify agrees with the authors, against the analysis",
                "the case splits, a comparison woken by a later binding, and 2 stuck runs",
              ],
              [
                "5",
                "verify agrees with the analysis, against the authors",
                <>
                  <code>x + 1 &gt; x</code>, <code>n ≥ 0</code> with <code>n ≠ 0</code>, ranges that
                  need one of these
                </>,
              ],
              [
                "4",
                "verify is alone",
                "a bound on a sum, a bound on a product, an inlined call, mutual recursion",
              ],
              [
                "4",
                "can't be compared",
                <>
                  2 use references (unknown for verify, and the authors' parser has no{" "}
                  <code>var</code>), and 2 where the authors also reject the sound variants
                </>,
              ],
            ]}
          />
          <p>
            Where verify passes a row that the authors reject, we ran the function on the ordinary
            machine on concrete arguments, and each time it gives exactly one result. So these are
            limits of their solver and not mistakes of ours. It draws nothing from a <code>+</code>,
            it doesn't sharpen a bound with a disequality, and it has no bound on a sum or a
            product. We found no row where verify is wrong on the merits.
          </p>
          <p>
            Now the other side of the story, because the table makes the agreement look a bit better
            than it is. On the 7 rows where a recursive function declares no range, the authors'
            column was measured with an <code>:int</code> range <em>added</em> on the Verse side. As
            written in funl, all 7 time out there (and so does the mutual recursion row). Their
            design asks for the range, ours fills it in from the analysis. It's a decision of funl,
            not a disagreement on the facts. Also, on 3 rows the authors say "rejected" where funl
            says "stuck". Both refuse the function, we just name the reason.
          </p>
          <p>Finally, here are the two designs side by side:</p>
          <Table
            head={["", "The authors' verify", "funl's verify"]}
            rows={[
              [
                "Mechanism",
                "the rewriter itself, run on skolems",
                "the machine itself, run on skolems, with the analysis beside it",
              ],
              [
                "At a comparison",
                "fork; discharge unsat copies",
                "ask the world first; split only if nothing settles it",
              ],
              [
                "Solver",
                "union-find and Bellman–Ford, per query",
                "a closed difference-bound matrix, with sharpening and bounds on arithmetic",
              ],
              [
                "A call",
                "by its range if it has one, inlined otherwise",
                "the same, when the callee also declares an effect",
              ],
              [
                "Recursion with no range",
                "never ends",
                "the declared effect by induction, the result's kind from the analysis",
              ],
              ["Stuck runs", "rejected", "a verdict of their own"],
              ["Out of budget", "times out", "unknown, then the analysis"],
              ["State", "none", "heap effects, by the analysis"],
              ["Outcome", "the program does not reduce", "diagnostics; the program runs"],
            ]}
          />
          <Pair
            left={{
              label: "where it lives",
              code: `src/verify.ts       worlds read as verdicts
src/world.ts        what a world assumes
src/declaration.ts  calls by declaration
src/verdicts.ts     verify, else analysis
src/infer.ts        the analysis
src/solver.ts       facts`,
            }}
            right={{
              label: "where it's argued",
              code: `docs/verify-machine.md    the design
docs/verify-machine-log.md  its reviews
docs/domains.md           how we got here
docs/verify-explained.md  the authors' tests
src/verify.table.test.ts  the 66 rows`,
            }}
          />
          <p>Main takeaways of this part:</p>
          <ol>
            <li>
              A type is a function that returns its argument or fails. So checking types amounts to
              checking that some calls can't fail where nothing would catch the failure
            </li>
            <li>
              Verify runs the function on the real machine, with a skolem as argument. A test that
              the skolem would decide splits the world in 2, and every world left must keep the
              effect
            </li>
            <li>
              A world's assumptions are about constants, so they hold everywhere in it. A world
              whose assumptions can't hold is discharged
            </li>
            <li>
              A call is taken by its declaration when it has an effect and a range, inlined
              otherwise, and a recursive call is taken by induction, with the analysis filling in
              for a missing range
            </li>
            <li>
              "Proved" is relative to the declarations it relied on, it covers stuck runs, and it's
              about ground arguments and runs that end. An example next to a finding is always a
              call that was really run
            </li>
            <li>
              The analysis joins where verify splits. It still gives signatures, shapes and counts,
              heap effects, and its findings where running has no verdict. It never says "proved"
            </li>
            <li>The soundness of all this is not proved, it's tested against the machine</li>
          </ol>
          <p>
            I hope this part gave you a better intuition about what "typing" becomes when types are
            just functions.
          </p>
        </>
      ),
    },
  ],
};
