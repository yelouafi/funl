import { ForkJoin, VerifyAnatomy } from "./figures.tsx";
import { Aside, Fig, Pair, Table } from "./parts.tsx";
import type { Part } from "./parts.tsx";
import { Run } from "./Runnable.tsx";
import { T } from "./Term.tsx";
import { TwoVerifiers } from "./TwoVerifiers.tsx";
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
      and a checker that runs the program on unknowns to see if the claim can break. In this part
      we'll build that checker step by step, in the same order funl did: first an analysis, then a
      verifier on top of it, then the facts that make it precise.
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
                "how many results each expression can have",
              ],
              [
                "It works by",
                "syntax-directed rules and unification of types",
                "running the program on abstract values",
              ],
              [
                "A function's interface",
                "its type",
                "its domain, effect and range: three more terms",
              ],
              ["An error is", "no derivation", "a claimed effect that some run may break"],
              ["Precision comes from", "richer types", "facts about values along each path"],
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
            find one that exists). Also, equality here is unification, decided as the program runs.
            There are no identity proofs to transport along.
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
      id: "judgements",
      title: "Shape and count",
      body: (
        <>
          <p>
            For every node of the core, we compute 2 things. The first is its <em>shape</em>, which
            is a set of values: <code>int</code>, <code>(int, int)</code>, <code>[]int</code> for
            tuples of any length, a function, a reference, a union of these, <code>any</code>, or
            the empty set. The second is its <T k="count" />, a range that tells how many results
            the node can give.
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
        </>
      ),
    },
    {
      id: "abstract",
      title: "The analysis is the interpreter",
      body: (
        <>
          <p>
            If you open <code>infer.ts</code> looking for typing rules, you won't find any. What
            you'll find is a second evaluator. It walks the core in evaluation order like the
            machine does, it has a store of cells like the machine has, and it unifies terms like
            the machine does. This is <T k="abstractInterpretation" />, taken literally: the design
            of the abstract machine is the design of the concrete one, with the following changes:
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
          <p>
            The second row of the table above is the key one. Abstract unification does the same
            case analysis as the real one, but it also reports how <em>sure</em> the outcome is, and
            that sureness is the count of the equation. Binding a free cell to a known value is
            sure. Comparing two things we only know by shape is a maybe. Shapes with no overlap
            never unify.
          </p>
          <Fig
            caption={
              <>
                Where the two part ways. The machine keeps every alternative as a separate world.
                The analysis explores each alternative once, then merges what they know. So its cost
                follows the size of the program and not the number of answers.
              </>
            }
          >
            <ForkJoin />
          </Fig>
          <p>
            Of course, merging is where we lose precision, so we try to keep what we can. A cell
            that is bound on one path and free on the other becomes <em>unsure</em>: later equations
            on it only decide. A value joined from two paths is known by its shape only, and if it
            may hide an unbound variable it's marked <em>opaque</em>, because binding something to
            it proves less than it seems. But terms that are the same on both sides stay terms, and
            this is what keeps logic variables working through calls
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
            Calls are analyzed <T k="polyvariant" />: we analyze the body again for each distinct
            argument shape and capture state, and we cache the result under that key. A recursive
            call returns the current approximation of the call it's inside (starting from "no result
            yet"), and the outer call repeats until we reach a <T k="fixpoint" />. A count that
            keeps growing is <T k="widening">widened</T> to ∞ after 3 rounds, and a tuple that keeps
            nesting is cut off at depth 4 (the exact numbers are arbitrary: bigger ones would give a
            bit more precision, what matters is that the iteration ends).
          </p>
          <p>
            References are the one place where the analysis gives up on order. A location is an{" "}
            <T k="allocationSite" />, and its content is the join of everything written there,
            anywhere. This is known as a <T k="flowInsensitive" /> heap. We could try to do better,
            but with ordered choice, searches that commit or roll back, and recursion, all of them
            reordering writes, a flow-sensitive heap would amount to a second machine. So the whole
            analysis just reruns until the heap stops growing.
          </p>
          <Aside label="a known blind spot">
            The analysis follows evaluation order, not suspension. So a variable used before the
            equation that binds it is seen as still unknown at that point. Divergence is "no
            result". Stuck work is never called stuck: an operand of the wrong shape counts as
            failing, and one that is still unknown as "may fail".
          </Aside>
        </>
      ),
    },
    {
      id: "contexts",
      title: "Failure contexts",
      body: (
        <>
          <p>
            Now that we have counts, checking an effect is almost a comparison of ranges. The part
            that needs care is the diagnostic. Saying "this function may fail" about a body of 50
            lines is not very helpful. What we want is the comparison that's responsible.
          </p>
          <p>
            A failure only reaches the caller of the function if nothing consumes it first. The
            consumers are the <T k="failureContext">failure contexts</T>. In funl these are: the
            condition of an <code>if</code> or a <code>for</code>, the body of <code>one</code>,{" "}
            <code>all</code> or <code>check</code>, and a nested function. So the culprits of a
            broken <code>&lt;succeeds&gt;</code> are the innermost nodes that may fail and aren't
            inside a context. One caveat: a context can itself fail, like <code>one</code> does when
            its body gives nothing, and then the context is the culprit.
          </p>
          <Run id="effects">
            Here we have the same comparison in 2 functions. Wrap the body of <code>safe</code> as{" "}
            <code>
              if (n &gt; 0) then {"{ n }"} else {"{ 0 }"}
            </code>{" "}
            and the finding goes away.
          </Run>
          <p>
            If you know Verse, you've probably recognized its surface rule here: a failable
            expression may only appear in a failure context. We didn't implement that rule though,
            we got it back as a by-product. Whether a claim breaks falls out of the counts alone, no
            rule about contexts is consulted. Only the search for whom to blame walks the body with
            a short list of context boundaries.
          </p>
        </>
      ),
    },
    {
      id: "verify",
      title: "Verify: one hypothetical call",
      body: (
        <>
          <p>
            So far, our counts are about the calls the program actually makes. But a declared effect
            is a claim about <em>every</em> call. How do we check that? We do what a proof of a
            universal statement does: we pick an arbitrary argument and run the body on it.
          </p>
          <Fig
            caption={
              <>
                What the authors' rewriter generates for each function definition, and what funl's{" "}
                <code>verifyAtCreation</code> does when the analysis meets a lambda with a declared
                effect.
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
            <code>x = 3</code> can't bind <code>x</code>: it stands for every integer, and most of
            them aren't 3. The call <code>f[3]</code> is fine, the claim isn't.
          </Run>
          <Run id="verifyDomain">
            Now put the same test in the domain and the claim holds. Domain matches run{" "}
            <em>outside</em> the check: an argument that fails them simply wasn't a call of{" "}
            <code>f</code>. And what they establish (<code>x = 3</code>) is known in the body.
          </Run>
          <p>
            In funl, the skolem is a value of shape <code>any</code> flagged as <em>external</em>:
            it comes from outside and it is unknown, but it is <T k="ground" />, i.e. it holds no
            logic variable. So what verify proves is a statement about ground arguments. A call that
            passes an unknown is outside the proof, since the body might bind the unknown and behave
            differently. So we check that call again where it's made, against the same effect.
          </p>
          <Run id="verifyGround">
            <code>f</code> is fine as declared: a ground index selects at most one item. The call{" "}
            <code>f[i]</code> passes an unknown, forks over both positions, and is reported at the
            call. (To be honest, the last words of the message name the wrong reason here. The
            verdict is right.)
          </Run>
          <Aside label="when it runs">
            Verify runs where the analysis sees the closure being made, with whatever it captures. A
            closure that captures a name its block hasn't bound yet is deferred until the name is
            bound, at the latest when that block ends. Also, a function nested in code that no call
            reaches is never made, so it gets no verdict.
          </Aside>
        </>
      ),
    },
    {
      id: "facts",
      title: "Facts on paths",
      body: (
        <>
          <p>
            So far so good. But with shapes and counts alone, we reject too much. Every comparison
            "may fail". For example, a function that tests <code>x &gt; 5</code> and then relies on{" "}
            <code>x &gt; 3</code> is flagged. The verifier needs to know what the earlier tests have
            established. The authors and funl solve this problem differently, and I think the
            difference is the most instructive thing in the whole implementation.
          </p>
          <Fig
            caption={
              <>
                Here is one function and two ways to prove it. On the left,{" "}
                <T k="symbolicExecution" />: fork the run at each question, carry a{" "}
                <T k="pathCondition" />, and discard the copies whose condition is unsatisfiable. On
                the right, funl: keep the facts on the path, and ask them before deciding.
              </>
            }
          >
            <TwoVerifiers />
          </Fig>
          <p>
            Both reach the same verdict here, because a copy that is forked and then discharged is
            exactly a comparison that the facts already entail. What differs is the shape of the
            work. The authors' verify is their interpreter running with skolems, so it can split
            cases, and it costs a copy per unsettled comparison. funl's verify is an analysis with
            joins, so it costs one pass, and it loses whatever a join can't express.
          </p>
          <p>
            So what is a fact exactly? A fact relates two <em>numbers</em>. Every ground integer we
            meet gets one: a constant, or a symbol plus an offset. So <code>x</code>,{" "}
            <code>x + 1</code> and <code>3</code> are numbers, while <code>x * 2</code> is a fresh
            symbol about which nothing is known. The facts on a path are a set of{" "}
            <T k="differenceConstraint">difference constraints</T> over these numbers, kept as a
            closed <T k="zone" />. Closed means that every implied bound is already in the matrix,
            so asking whether the facts <T k="entails">entail</T> a comparison is a lookup.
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
            The solver has 3 possible answers, and they map directly onto counts. Entailed: the
            comparison succeeds. Refuted: it fails, and so does everything after it on this path.
            Neither: it decides, and if it does succeed, it becomes a fact for what follows. Also,
            an unsatisfiable set of facts marks a dead path, and a dead path contributes nothing to
            a join.
          </p>
          <Fig
            caption={
              <>
                Here we can see the facts inside the analysis. They show up in the info line once a
                node has succeeded. Edit the comparisons and watch verify's findings come and go.
              </>
            }
          >
            <XRay ids={["facts", "join"]} />
          </Fig>
          <p>So where do facts come from, and where do they stop?</p>
          <Table
            head={["Facts come from", "Facts stop at"]}
            rows={[
              [
                "a comparison or equation on numbers that succeeded",
                <>
                  the end of an <code>all</code>, a <code>for</code> condition, or a{" "}
                  <code>for</code> body that may run zero times
                </>,
              ],
              [
                <>
                  the negation of a single-comparison <code>if</code> condition, in its{" "}
                  <code>else</code>
                </>,
                <>
                  a compound condition's <code>else</code>, which learns nothing
                </>,
              ],
              [
                <>
                  the value of an <code>if</code> or a choice, which equals each path's own value
                  there
                </>,
                "a join, where only what both paths imply survives",
              ],
              [
                <>
                  an annotation's check, run inline on this path's facts: <code>n: nat</code> gives{" "}
                  <code>n ≥ 0</code> (a call <code>nat[n]</code> you write yourself is an ordinary
                  call)
                </>,
                "a call to an undeclared function: its body starts with none",
              ],
              [
                "a declared range, at the call (next section)",
                "anything but equalities and differences by constants",
              ],
            ]}
          />
          <p>
            There is one design choice that removes a whole class of unsoundness:{" "}
            <strong>facts are about values, not variables</strong>. Reading a var gives a new number
            with no facts, so a <code>set</code> can never invalidate something we already know.
            Also, numbers belong to the call analysis that made them. The analysis of a body stands
            for every call with the same key, so a number from the caller (even a constant) is
            invisible inside it.
          </p>
          <p>
            Now let's see the limits. They're quite easy to hit, and each one is one of the stops in
            the table above. Here are 3 programs that are correct, or nearly, and what the verifier
            makes of them:
          </p>
          <Run id="verifyEscape">
            This one is a bit tricky. <code>x &gt; 5</code> succeeded only inside <code>all</code>,
            and <code>all</code> also succeeds when its body fails. So the fact must not escape, and
            it does not: <code>x &gt; 3</code> is rightly flagged.
          </Run>
          <Run id="verifyCover">
            This one always succeeds, since the 2 cases cover the integers. But proving it needs a
            case split, which is precisely the forking we gave up. The authors' verify gets this
            one.
          </Run>
          <Run id="verifyMult">
            Hmm... this one is correct for every natural, and it's flagged anyway. Multiplication is
            outside the theory, so <code>x * 2</code> is a number about which nothing is known.
            Write <code>x + 2</code> instead and it's proved.
          </Run>
          <Aside label="beyond the authors">
            Our solver sharpens a bound with a disequality (<code>n ≥ 0</code> and{" "}
            <code>n ≠ 0</code> give <code>n ≥ 1</code>), which is what <code>fact</code>-shaped
            recursion needs. The authors' Bellman–Ford solver doesn't, and rejects those functions.
          </Aside>
        </>
      ),
    },
    {
      id: "calls",
      title: "Calls, summaries, induction",
      body: (
        <>
          <p>
            The analysis follows calls into bodies, and a body starts with no facts. This gives us a
            problem: a call <code>f(x)</code> to <code>f := (n: nat)&lt;succeeds&gt; =&gt; …</code>{" "}
            would always "may fail" at the domain check, whatever the caller knows about{" "}
            <code>x</code>. This is where a declared effect helps. Once verify has proved it, a call
            with a ground argument gets a second opinion, which we call a <T k="summary" />: the
            checks of the domain, run at the call on the caller's facts, times the declared effect.
            The count of the call is then what both the analysis of the body and the summary allow.
            The body is still followed (so this is a refinement and not an abstraction barrier).
          </p>
          <p>
            Inside the function's own verify, the same rule applies to its recursive calls, before
            anything is proved. If this looks like an <T k="inductionHypothesis" />, it's because it
            is one. And it's sound for the property we're claiming, which is{" "}
            <T k="partialCorrectness" />.
          </p>
          <Run id="verifyInduction">
            In the else, <code>n ≥ 1</code>, so <code>n - 1</code> passes <code>nat</code>, so the
            recursive call is in its domain, so by hypothesis it succeeds. Now change the test to{" "}
            <code>n &lt; 0</code>: <code>n - 1</code> may be −1, which is outside the domain, and
            both verify and the machine object.
          </Run>
          <Aside label="termination">
            <code>f := (n: int)&lt;succeeds&gt; =&gt; f(n)</code> verifies. A call that never
            returns gives no wrong number of results. The authors make the same choice for a
            function with a range.
          </Aside>
          <p>
            An effect says how many results we get. It says nothing about them, so no fact crosses a
            call. This is what a declared <em>range</em> is for. Written after the effects, it's
            matched against the result of the body on every call, at run time. Here's the trick:
            since every call that returns has passed its range check, a caller may assume the range{" "}
            <em>whether or not anything was proved</em>. We replay the check of the range in the
            caller's frame, on the result, and keep what we learn as facts.
          </p>
          <Run id="verifyRanges">
            <code>y &gt;= 0</code> holds by the range of <code>down</code>. <code>g(y) &gt; y</code>{" "}
            holds by the range of <code>g</code>, which mentions its parameter. Delete{" "}
            <code>: nat</code> from <code>down</code> and <code>y &gt;= 0</code> is no longer known:
            an effect alone says nothing about the result.
          </Run>
          <p>
            There's a caveat though. A range is a function, so it could return something other than
            what it checked, and assuming its checks about the <em>result</em> would then be wrong.
            So before trusting a range, we probe it: we run the range on a fresh value with a fresh
            number, and look at whether that same number comes back. Only a range that is an
            identity on what it accepts tells the caller anything.
          </p>
          <p>Let's recap how a call gets its count and its facts:</p>
          <Table
            head={["A call to", "Count comes from", "Facts about the result"]}
            rows={[
              ["an undeclared function", "analyzing its body for this argument", "none"],
              [
                "a function with a proved effect",
                "the body's count ∩ (domain checks here × the declared effect)",
                "none",
              ],
              ["the function being verified", "the same, by induction", "none"],
              ["a function with a range", "as above", "the range's checks, replayed here"],
              ["an unknown function", "0..∞, unless its contract declares an effect", "none"],
            ]}
          />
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
            a <T k="contract" />. So verify just trusts the contract: a call to an external function
            with a ground argument has the effect its type declares, and its result is another
            ground value from outside, which the range's checks narrow.
          </p>
          <p>
            Of course this trust has to be justified somewhere, and this happens at the point where
            a <em>known</em> function is matched against the type. There, the wrapper that the
            contract builds is verified like any other function, and it has the body of the known
            function inside it.
          </p>
          <Run id="verifyHigherOrder">
            <code>apply</code> verifies under its assumption. The finding is on <code>gg</code>: its
            type promises to succeed on every int, and its <code>nat</code> check may fail on one.
          </Run>
          <p>
            What we just saw is <T k="contravariant">contravariance</T>, and nobody wrote a
            subtyping rule for it. The domain of the wrapper is <code>:int</code>, so its verify
            calls <code>gg</code> on an arbitrary integer. The domain of <code>gg</code> itself is
            narrower, so the call may fail, and the claim breaks. The direction just falls out of
            who supplies the argument.
          </p>
          <Aside label="tracking trust">
            "From outside" is just a flag on the shape <code>any</code>. Joining it with anything
            but plain data drops it, and widening drops it too. A value the analysis merely lost
            track of is plain <code>any</code> and gets no trust.
          </Aside>
        </>
      ),
    },
    {
      id: "heap",
      title: "Heap effects",
      body: (
        <>
          <p>
            The authors' rewriter has no state. So here funl is past its reference, and we follow
            the effect names of shipped Verse. The claim to check is about state <em>outside</em>{" "}
            the call: a function that makes a var, uses it and drops it is{" "}
            <code>&lt;computes&gt;</code>, exactly as a pure function with a local accumulator
            should be.
          </p>
          <p>
            Here's how it works. During a verify, we record every read, write and allocation of the
            hypothetical call. When it ends, we classify each location. A site that the call
            allocated is its own, unless a reference from it can get out: through the result,
            through a closure in the result, into a location that is outside, or into an unknown
            function. We ignore the operations on the call's own locations. The rest are the heap
            effects of the function.
          </p>
          <Run id="heapEffects">
            <code>count</code>'s var never leaves. <code>add</code> touches <code>total</code>,
            which it captured.
          </Run>
          <Run id="verifyLeak">
            The var itself is local, but the returned closure captures it, so it outlives the call.
            That is an allocation the caller can observe.
          </Run>
          <Aside label="the cost of sites">
            A location is a site, not a reference. So the site a call allocates at also stands for
            the references that earlier calls made there. If one of those can reach this call
            (through a capture, or through outside state), the site is no longer the call's own.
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
            It's time to say precisely what a silent verify means. Here is the statement funl aims
            for, in full:
          </p>
          <blockquote>
            If verify checked a function and reports nothing, then for every ground argument in its
            domain, every run that finishes gives a number of results its declared effect allows,
            and touches outside state only as declared.
          </blockquote>
          <p>
            Each qualifier is a boundary we've met above. <em>Ground</em>: other calls are checked
            at the call. <em>Finishes</em>: partial correctness. But "finishes" also excludes the
            runs that get <T k="stuck" />, and as far as I can tell this is the one real
            disagreement with the authors. For them, a stuck copy is how a function is rejected. Our
            analysis doesn't model suspension, so it stays silent about{" "}
            <code>
              (n)&lt;succeeds&gt; =&gt; if (0 &lt; n) then {"{ n }"} else {"{ n }"}
            </code>{" "}
            called on a tuple, where the comparison waits forever.
          </p>
          <p>
            The verifier is <T k="sound" /> by intent and conservative by construction: every
            approximation (a join, a widening, a fact dropped past the cap of 32 symbols) moves
            toward "may". A budget running out is a different story: the verdict is withheld, and
            the findings say that verify stopped early, so silence in that case means "not checked".
            If verify misses a violation then it's a bug in funl. If it flags a correct program, we
            just lose some precision. Since none of this is proved, we test it against the one thing
            that is authoritative, the machine:
          </p>
          <Table
            head={["Oracle", "What it catches"]}
            rows={[
              [
                "Fuzzing against the machine",
                "random functions are verified, then run on a grid of arguments; an accepted function must keep its effect on each",
              ],
              [
                "The verdict table",
                "small functions, many translated from the authors' tests, each with the verdict expected, the verdict reached, and the authors' own",
              ],
              [
                "Trap rows",
                "programs built to tempt an unsound fact: a compound else, a fact escaping all, a write after a fact",
              ],
              [
                "The solver against brute force",
                "every entailment checked by enumerating integers in a box",
              ],
              ["Monotonic refinement", "adding facts may remove a finding, never add one"],
            ]}
          />
          <p>Finally, here are the two designs side by side:</p>
          <Table
            head={["", "The authors' verify", "funl's verify"]}
            rows={[
              [
                "Mechanism",
                "the rewriter itself, run on skolems",
                "a separate abstract interpreter",
              ],
              ["At a comparison", "fork; discharge unsat copies", "ask the facts; join at merges"],
              [
                "Solver",
                "union-find and Bellman–Ford, per query",
                "a closed difference-bound matrix, with sharpening",
              ],
              [
                "Recursion",
                "a range makes the callee opaque",
                "fixpoint for counts; ranges for facts",
              ],
              ["Case splits", "yes", "no"],
              ["Stuck runs", "rejected", "not covered"],
              ["State", "none", "heap effects"],
              ["Outcome", "the program does not reduce", "diagnostics; the program runs"],
            ]}
          />
          <Pair
            left={{
              label: "where it lives",
              code: `src/infer.ts     the analysis and verify
src/shape.ts     shapes and counts
src/solver.ts    facts
src/coreView.ts  the core printer`,
            }}
            right={{
              label: "where it's argued",
              code: `docs/roadmap.md           layers a to d
docs/domains.md           the facts design
docs/verify-explained.md  the authors' tests
src/verify.table.test.ts  verdicts`,
            }}
          />
          <p>Main takeaways of this part:</p>
          <ol>
            <li>
              A type is a function that returns its argument or fails. So checking types amounts to
              checking that some calls can't fail where nothing would catch the failure
            </li>
            <li>
              The analysis is a second interpreter. It keeps terms where it can and falls back to
              shapes otherwise, it counts results, and it joins alternatives instead of forking
            </li>
            <li>
              Verify runs the body once on a skolem, and what it proves holds for ground arguments
            </li>
            <li>Facts kept on each path make it precise, but there are no case splits</li>
            <li>
              A proved effect tightens the count of a call with a ground argument, and a range gives
              facts about its result
            </li>
            <li>The soundness of verify itself is not proved, it's tested against the machine</li>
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
