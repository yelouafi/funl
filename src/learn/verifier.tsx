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
      Verse has a static discipline, and it is not a type system in the sense you would implement
      from a textbook. There is no language of types, no typing judgement, and no unification of
      type variables. There is a program, a claim about how many results a function gives, and a
      checker that runs the program on unknowns to see whether the claim can break. This part builds
      that checker up in the order funl did: an analysis, then a verifier on top of it, then the
      facts that make it precise.
    </>
  ),
  sections: [
    {
      id: "question",
      title: "A different question",
      body: (
        <>
          <p>
            A conventional checker answers <code>Γ ⊢ e : τ</code>. Types are a second language,
            assigned to terms by rules, and soundness says a well-typed term does not go wrong. Part
            I showed why that framing has nothing to hold on to here. A type is a{" "}
            <T k="partialIdentity" />, written in the term language. <code>x: nat</code> is the call{" "}
            <code>nat[x']</code>. An ill-typed argument does not go wrong; it <em>fails</em>, and
            failing is ordinary control flow.
          </p>
          <p>
            So the static question cannot be "does this have type <code>nat</code>". It is: can this
            call to <code>nat</code> fail, <em>here</em>, where nothing would catch the failure?
            Typing collapses into one property of expressions, their <T k="count">cardinality</T>.
          </p>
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
            If you know refinement types, this is the same territory reached from the other side. A{" "}
            <T k="refinementType" /> starts from a type and adds a predicate. Verse starts from the
            predicate, an executable one, and never adds the type.
          </p>
          <Aside label="propositions as types">
            The <T k="curryHoward">Curry–Howard</T> reading survives in a weak form. A signature{" "}
            <code>(n: nat)&lt;succeeds&gt;: nat</code> is a proposition: for every natural, the body
            gives exactly one result, a natural. But the body is not a proof term and nothing is
            constructed. The verifier searches for the proof, and may not find one that exists.
            Equality here is unification, decided as the program runs; there are no identity proofs
            to transport along.
          </Aside>
          <p>
            Everything in this part is <em>shown, not enforced</em>. A funl program runs the same
            whatever the verifier thinks; its findings are diagnostics. That is a departure from
            Verse, which rejects the program, and it is what lets you poke at the verifier below
            with programs it dislikes.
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
            The analysis computes two things for every node of the core. Its <em>shape</em> is a set
            of values: <code>int</code>, <code>(int, int)</code>, <code>[]int</code> for tuples of
            any length, a function, a reference, a union of these, <code>any</code>, or the empty
            set. Its <T k="count" /> is a range, how many results it can give.
          </p>
          <p>
            Shapes form a lattice in the usual way, with one twist that follows from the language. A
            choice <T k="join">joins</T> shapes, as branches do in any analysis. An equation{" "}
            <T k="meet">meets</T> them: after <code>a = b</code> succeeds, both sides are in the
            intersection, and an empty intersection means the equation cannot hold. Narrowing by
            equations is the logic-programming half of the lattice.
          </p>
          <p>Counts have an arithmetic, and it is the semantics of Part I read off as numbers:</p>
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
            Verse's three effect names are the three smallest ranges: <code>fails</code> is 0..0,{" "}
            <code>decides</code> is 0..1, <code>succeeds</code> is 1..1. Anything else is printed as
            the range.
          </p>
          <Fig
            caption={
              <>
                The analysis, live. Left: a program you can edit. Right: its core. Hover any core
                node for its shape and count; click to keep it selected.
              </>
            }
          >
            <XRay ids={["meet", "product", "one", "fact"]} />
          </Fig>
          <Aside label="no annotations needed">
            <code>fact</code> gets the signature <code>(int)&lt;succeeds&gt; =&gt; int</code> with
            nothing declared. The analysis is whole-program and follows calls, which is why it can
            afford to have no type variables.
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
            There are no typing rules in <code>infer.ts</code>. There is a second evaluator. It
            walks the core in evaluation order, as the machine does, with a store of cells, as the
            machine has, and it unifies terms, as the machine does. This is{" "}
            <T k="abstractInterpretation" />, done literally: the abstract machine's design is the
            concrete one's with three changes.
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
            The second row is the hinge. Abstract unification does the same case analysis as the
            real one, but it reports how <em>sure</em> the outcome is, and that sureness is the
            equation's count. Binding a free cell to a known value is sure. Comparing two things
            only known by shape is a maybe. Shapes with no overlap never unify.
          </p>
          <Fig
            caption={
              <>
                Where the two part ways. The machine keeps every alternative as a separate world.
                The analysis explores each alternative once and then merges what they know, so its
                cost follows the size of the program, not the number of answers.
              </>
            }
          >
            <ForkJoin />
          </Fig>
          <p>
            Merging is where precision is lost, so the analysis works to keep what it can. A cell
            bound on one path and free on the other becomes <em>unsure</em>: later equations on it
            only decide. A value joined from two paths is known by shape only, and if it may hide an
            unbound variable it is marked <em>opaque</em>, because binding something to it proves
            less than it seems. But terms that are the same on both sides stay terms, which is what
            keeps logic variables working through calls:
          </p>
          <Fig
            caption={
              <>
                Three things a shape-only analysis would miss. Identity through a call; a recursive
                generator's unbounded count; a reference's content.
              </>
            }
          >
            <XRay ids={["identity", "generator", "heap"]} />
          </Fig>
          <p>
            Calls are analyzed <T k="polyvariant" />: the body is analyzed again for each distinct
            argument shape and capture state, and cached under that key. A recursive call returns
            the current approximation of the call it is inside, starting from "no result yet", and
            the outer call repeats until a <T k="fixpoint" /> is reached. A count that keeps growing
            is <T k="widening">widened</T> to ∞ after three rounds; a tuple that keeps nesting is
            cut off at depth four.
          </p>
          <p>
            References are the one place the analysis gives up on order. A location is an{" "}
            <T k="allocationSite" />, and its content is the join of everything written there
            anywhere, a <T k="flowInsensitive" /> heap. With ordered choice, searches that commit or
            roll back, and recursion all reordering writes, a flow-sensitive heap would be a second
            machine. The whole analysis simply reruns until the heap stops growing.
          </p>
          <Aside label="a known blind spot">
            The analysis follows evaluation order, not suspension. A variable used before the
            equation that binds it is seen as still unknown at that point. Divergence is "no
            result". Stuck work is never called stuck: an operand of the wrong shape counts as
            failing, and one still unknown as "may fail".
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
            With counts in hand, checking an effect is nearly a comparison of ranges. The part that
            needs care is the diagnostic. "This function may fail" is useless on a body of fifty
            lines. What you want is the comparison responsible.
          </p>
          <p>
            A failure only reaches the function's caller if nothing consumes it first. The consumers
            are the <T k="failureContext">failure contexts</T>: an <code>if</code> or{" "}
            <code>for</code> condition, the body of <code>one</code>, <code>all</code> or{" "}
            <code>check</code>, and a nested function. The culprits of a broken{" "}
            <code>&lt;succeeds&gt;</code> are the innermost nodes that may fail and are not inside a
            context. A context that can itself fail, as <code>one</code> does when its body gives
            nothing, is then the culprit.
          </p>
          <Run id="effects">
            The same comparison, twice. Wrap <code>safe</code>'s body as{" "}
            <code>
              if (n &gt; 0) then {"{ n }"} else {"{ 0 }"}
            </code>{" "}
            and the finding goes away.
          </Run>
          <p>
            This is Verse's surface rule (a failable expression may only appear in a failure
            context) recovered as a by-product. Whether a claim breaks falls out of the counts
            alone; no rule about contexts is consulted. Only the search for whom to blame walks the
            body with a short list of context boundaries.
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
            Counts so far are about the calls the program makes. A declared effect is a claim about{" "}
            <em>every</em> call. To check it, verify does what a proof of a universal statement
            does: it picks an arbitrary argument and runs the body on it.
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
            The arbitrary argument is a <T k="skolem" />. It is the dual of a logic variable, and
            the difference is the whole point. A logic variable is existential: an equation may bind
            it, and then succeeds. A skolem is universal: it already is some value, you just do not
            know which, so an equation on it is a test that may fail.
          </p>
          <Run id="verifyRigid">
            <code>x = 3</code> cannot bind <code>x</code>: it stands for every integer, and most are
            not 3. The call <code>f[3]</code> is fine; the claim is not.
          </Run>
          <Run id="verifyDomain">
            Put the same test in the domain and the claim holds. Domain matches run <em>outside</em>{" "}
            the check: an argument that fails them was not a call of <code>f</code>. And what they
            establish (<code>x = 3</code>) is known in the body.
          </Run>
          <p>
            In funl the skolem is a value of shape <code>any</code> flagged as <em>external</em>:
            from outside, unknown, but <T k="ground" />, holding no logic variable. So what verify
            proves is a statement about ground arguments. A call that passes an unknown is outside
            the proof, since the body might bind it and behave differently, so that call is checked
            again where it is made, against the same effect.
          </p>
          <Run id="verifyGround">
            <code>f</code> is fine as declared: a ground index selects at most one item. The call{" "}
            <code>f[i]</code> passes an unknown, forks over both positions, and is reported at the
            call. (The message's last words name the wrong reason here; the verdict is right.)
          </Run>
          <Aside label="when it runs">
            Verify runs where the analysis sees the closure being made, with whatever it captures. A
            closure that captures a name its block has not bound yet is deferred until the name is
            bound, at the latest when that block ends. A function nested in code that no call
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
            Shapes and counts alone reject too much. Every comparison "may fail", so a function that
            tests <code>x &gt; 5</code> and then relies on <code>x &gt; 3</code> is flagged. The
            verifier needs to know what earlier tests established. The authors and funl solve this
            differently, and the difference is the most instructive thing in the implementation.
          </p>
          <Fig
            caption={
              <>
                One function, two proofs. Left, <T k="symbolicExecution" />: fork the run at each
                question, carry a <T k="pathCondition" />, discard copies whose condition is
                unsatisfiable. Right, funl: keep the facts on the path, and ask them before
                deciding.
              </>
            }
          >
            <TwoVerifiers />
          </Fig>
          <p>
            The two reach the same verdict here because a copy that is forked and then discharged is
            exactly a comparison the facts already entail. What differs is the shape of the work.
            The authors' verify is their interpreter with skolems, so it can split cases and costs a
            copy per unsettled comparison. funl's is an analysis with joins, so it costs one pass
            and loses whatever a join cannot express.
          </p>
          <p>
            A fact relates two <em>numbers</em>. Every ground integer the analysis meets gets one: a
            constant, or a symbol plus an offset, so <code>x</code>, <code>x + 1</code> and{" "}
            <code>3</code> are numbers and <code>x * 2</code> is a fresh symbol about which nothing
            is known. The facts on a path are a set of{" "}
            <T k="differenceConstraint">difference constraints</T> over these, kept as a closed{" "}
            <T k="zone" />. Closed means every implied bound is already in the matrix, so asking
            whether the facts <T k="entails">entail</T> a comparison is a lookup.
          </p>
          <Fig
            caption={
              <>
                <code>src/solver.ts</code>, on its own. Type facts and a question. An edge from{" "}
                <em>a</em> to <em>b</em> of weight <em>k</em> reads <em>a − b ≤ k</em>; the vertex 0
                stands for the constant zero. Cells in blue are bounds the closure derived.
              </>
            }
          >
            <ZoneLab />
          </Fig>
          <p>
            The three answers map straight onto counts. Entailed: the comparison succeeds. Refuted:
            it fails, and so does everything after it on this path. Neither: it decides, and if it
            does succeed, it becomes a fact for what follows. An unsatisfiable set of facts marks a
            dead path, and a dead path contributes nothing to a join.
          </p>
          <Fig
            caption={
              <>
                Facts in the analysis. They appear in the info line once a node has succeeded. Edit
                the comparisons and watch verify's findings come and go.
              </>
            }
          >
            <XRay ids={["facts", "join"]} />
          </Fig>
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
            One design choice removes a whole class of unsoundness: facts are about <em>values</em>,
            not variables. Reading a var gives a new number with no facts, so a <code>set</code> can
            never invalidate something already known. And numbers belong to the call analysis that
            made them. A body's analysis stands for every call with the same key, so a number from
            the caller, even a constant, is invisible inside it.
          </p>
          <p>
            The limits are easy to hit, and each is one of the stops in the table. Three programs
            that are correct, or nearly, and what the verifier makes of them:
          </p>
          <Run id="verifyEscape">
            A trap. <code>x &gt; 5</code> succeeded only inside <code>all</code>, which also
            succeeds when its body fails. The fact must not escape, and does not:{" "}
            <code>x &gt; 3</code> is rightly flagged.
          </Run>
          <Run id="verifyCover">
            Always succeeds, since the two cases cover the integers. Proving it needs a case split,
            which is the forking funl gave up. The authors' verify gets this one.
          </Run>
          <Run id="verifyMult">
            Correct for every natural, and flagged. Multiplication is outside the theory, so{" "}
            <code>x * 2</code> is a number about which nothing is known. Write <code>x + 2</code>{" "}
            instead and it is proved.
          </Run>
          <Aside label="beyond the authors">
            funl's solver sharpens a bound with a disequality (<code>n ≥ 0</code>,{" "}
            <code>n ≠ 0</code> gives <code>n ≥ 1</code>), which is what <code>fact</code>-shaped
            recursion needs. The authors' Bellman–Ford solver does not, and rejects those functions.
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
            The analysis follows calls into bodies, and a body starts with no facts. So a call{" "}
            <code>f(x)</code> to <code>f := (n: nat)&lt;succeeds&gt; =&gt; …</code> would always
            "may fail" at the domain check, whatever the caller knows about <code>x</code>. A
            declared effect fixes that. Once verify has proved it, a call with a ground argument
            gets a second opinion, a <T k="summary" />: the domain's checks, run at the call on the
            caller's facts, times the declared effect. The call's count is what both the body's
            analysis and the summary allow. The body is still followed, so this is a refinement and
            not an abstraction barrier.
          </p>
          <p>
            Inside the function's own verify, the same rule applies to its recursive calls, before
            anything is proved. That is an <T k="inductionHypothesis" />, and it is sound for the
            property being claimed, <T k="partialCorrectness" />.
          </p>
          <Run id="verifyInduction">
            In the else, <code>n ≥ 1</code>, so <code>n - 1</code> passes <code>nat</code>, so the
            recursive call is in its domain, so by hypothesis it succeeds. Change the test to{" "}
            <code>n &lt; 0</code>: now <code>n - 1</code> may be −1, outside the domain, and both
            verify and the machine object.
          </Run>
          <Aside label="termination">
            <code>f := (n: int)&lt;succeeds&gt; =&gt; f(n)</code> verifies. A call that never
            returns gives no wrong number of results. The authors make the same choice for a
            function with a range.
          </Aside>
          <p>
            An effect says how many results. It says nothing about them, so no fact crosses a call.
            That is what a declared <em>range</em> is for. Written after the effects, it is matched
            against the body's result on every call, at run time. Hence the trick: since every call
            that returns has passed its range check, a caller may assume the range{" "}
            <em>whether or not anything was proved</em>. The analysis replays the range's check in
            the caller's frame, on the result, and keeps what it learns as facts.
          </p>
          <Run id="verifyRanges">
            <code>y &gt;= 0</code> holds by <code>down</code>'s range. <code>g(y) &gt; y</code>{" "}
            holds by <code>g</code>'s, which mentions its parameter. Delete <code>: nat</code> from{" "}
            <code>down</code> and <code>y &gt;= 0</code> is no longer known: an effect alone says
            nothing about the result.
          </Run>
          <p>
            A range is a function, so it could return something other than what it checked. Assuming
            its checks about the <em>result</em> would then be wrong. Before trusting a range the
            analysis probes it: it runs the range on a fresh value with a fresh number and looks at
            whether that same number comes back. Only an identity on what it accepts tells the
            caller anything.
          </p>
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
            When verify runs <code>apply</code>'s body, the parameter <code>f</code> is part of the
            skolem: a function nobody can look inside. All that is known is its declared type, which
            at run time is a <T k="contract" />. Verify takes the contract at its word. A call to an
            external function with a ground argument has the effect its type declares, and its
            result is another ground value from outside, which the range's checks narrow.
          </p>
          <p>
            Trust has to be earned somewhere, and it is earned where a <em>known</em> function meets
            the type. There the wrapper that the contract builds is verified like any other
            function, and it has the known function's body inside it.
          </p>
          <Run id="verifyHigherOrder">
            <code>apply</code> verifies under its assumption. The finding is on <code>gg</code>: its
            type promises to succeed on every int, and its <code>nat</code> check may fail on one.
          </Run>
          <p>
            That is <T k="contravariant">contravariance</T>, and nobody wrote a subtyping rule for
            it. The wrapper's domain is <code>:int</code>, so its verify calls <code>gg</code> on an
            arbitrary integer; <code>gg</code>'s own domain is narrower; the call may fail; the
            claim breaks. The direction falls out of who supplies the argument.
          </p>
          <Aside label="tracking trust">
            "From outside" is a flag on the shape <code>any</code>. Joining it with anything but
            plain data drops it, and so does widening. A value the analysis merely lost track of is
            plain <code>any</code> and gets no trust.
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
            The authors' rewriter has no state, so here funl is past its reference and follows
            shipped Verse's effect names. The claim to check is about state <em>outside</em> the
            call: a function that makes a var, uses it and drops it is <code>&lt;computes&gt;</code>
            , exactly as a pure function with a local accumulator should be.
          </p>
          <p>
            During a verify, every read, write and allocation of the hypothetical call is recorded.
            When it ends, each location is classified. A site the call allocated is its own, unless
            a reference from it can get out: through the result, through a closure in the result,
            into a location that is outside, or into an unknown function. Operations on own
            locations are forgiven. The rest are the function's heap effects.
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
            A location is a site, not a reference, so the site a call allocates at also stands for
            references earlier calls made there. If one of those can reach this call (through a
            capture, or outside state), the site is no longer the call's own.
          </Aside>
        </>
      ),
    },
    {
      id: "soundness",
      title: "What verified means",
      body: (
        <>
          <p>The statement funl aims for, in full:</p>
          <blockquote>
            If verify checked a function and reports nothing, then for every ground argument in its
            domain, every run that finishes gives a number of results its declared effect allows,
            and touches outside state only as declared.
          </blockquote>
          <p>
            Each qualifier is a boundary met above. <em>Ground</em>: other calls are checked at the
            call. <em>Finishes</em>: partial correctness. And "finishes" also excludes runs that get{" "}
            <T k="stuck" />, which is the one real disagreement with the authors. For them a stuck
            copy is how a function is rejected. funl's analysis does not model suspension, so it is
            silent about{" "}
            <code>
              (n)&lt;succeeds&gt; =&gt; if (0 &lt; n) then {"{ n }"} else {"{ n }"}
            </code>{" "}
            called on a tuple, where the comparison waits forever.
          </p>
          <p>
            The verifier is <T k="sound" /> by intent and conservative by construction: every
            approximation (a join, a widening, a fact dropped past the cap of 32 symbols) moves
            toward "may". A budget running out is different: the verdict is withheld, and the
            findings say that verify stopped early, so silence then means "not checked". Missing a
            violation is a bug; flagging a correct program is a loss of precision. Since none of
            this is proved, it is tested against the one thing that is authoritative, the machine:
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
          <p>And the two designs, side by side:</p>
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
              label: "where it is argued",
              code: `docs/roadmap.md           layers a to d
docs/domains.md           the facts design
docs/verify-explained.md  the authors' tests
src/verify.table.test.ts  verdicts`,
            }}
          />
        </>
      ),
    },
  ],
};
