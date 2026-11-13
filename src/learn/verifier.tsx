import { ForkJoin, VerifyAnatomy } from "./figures.tsx";
import { Aside, Fig, Table } from "./parts.tsx";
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
      this part we'll see how funl does it. The machine of Part II runs the function, and splits the
      run in two each time the unknown would decide. Where running can't give an answer, funl falls
      back on a coarser analysis, which we'll meet when we need it.
    </>
  ),
  sections: [
    {
      id: "question",
      title: "A different question",
      body: (
        <>
          <p>Let's start from a program we met near the end of Part I.</p>
          <Run id="effects">
            The 2 functions make the same comparison. <code>positive</code> declares{" "}
            <code>&lt;decides&gt;</code>, so it's allowed to fail. <code>safe</code> declares{" "}
            <code>&lt;succeeds&gt;</code>, and verify objects.
          </Run>
          <p>Here are the things to notice:</p>
          <ol>
            <li>
              The program itself runs fine. It only calls <code>safe</code> on 3, and that call
              succeeds. The finding is about a call that the program never makes (verify even
              proposes one, <code>safe[0]</code>)
            </li>
            <li>
              Nobody passed a value of the wrong type. What the finding talks about is the number of
              results: <code>safe</code> claims exactly one, and its body may give none
            </li>
          </ol>
          <p>
            So we have 2 questions. What is it exactly that we check, if it's not types? And how can
            a checker know about every call? Let's take the first one here. The second one is the
            subject of the rest of the part.
          </p>
          <p>
            A conventional checker answers the question <code>Γ ⊢ e : τ</code>. Types are a second
            language, they're assigned to terms by rules, and soundness says that a well-typed term
            doesn't go wrong. We saw in Part I why this framing has nothing to hold on to here. A
            type is a <T k="partialIdentity" />, written in the term language. <code>x: nat</code>{" "}
            is just the call <code>nat[x']</code>. And an ill-typed argument doesn't go wrong, it{" "}
            <em>fails</em>, and failing is ordinary control flow.
          </p>
          <p>
            So the static question can't be "does this have type <code>nat</code>?". The question
            becomes: can this call to <code>nat</code> fail, <em>here</em>, where nothing would
            catch the failure? This means typing collapses into a single property of expressions,
            the number of results they can give. We call it their <T k="count" />.
          </p>
          <p>
            More precisely, a count is a range, from the fewest results to the most. The 3 effect
            names of Verse are just the 3 smallest ranges:
          </p>
          <Table
            head={["Count", "Effect", "A call gives"]}
            rows={[
              [<code key="1">0..0</code>, <code key="2">&lt;fails&gt;</code>, "no result"],
              [<code key="1">0..1</code>, <code key="2">&lt;decides&gt;</code>, "at most one"],
              [<code key="1">1..1</code>, <code key="2">&lt;succeeds&gt;</code>, "exactly one"],
            ]}
          />
          <p>
            Anything else is printed as the range (we'll meet <code>0..2</code> and{" "}
            <code>1..∞</code> below). In our example the body of <code>safe</code> is{" "}
            <code>0..1</code>, because of the comparison, and the claim is <code>1..1</code>.
          </p>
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
      id: "skolem",
      title: "Running the function on an unknown",
      body: (
        <>
          <p>
            A declared effect is a claim about <em>every</em> call of a function, and we can't run
            them all. So how can we check it? We do what a proof of a universal statement does: we
            pick an arbitrary argument and run the body on it. This is the method of the authors of
            Verse, and it's what "verify" (or just "running") means in this part. Take a simple
            function
          </p>
          <Run id="verifyRigid">
            The call <code>f[3]</code> is fine, the claim isn't. Observe that the finding says on
            which arguments (<code>x ≠ 3</code>) and gives one.
          </Run>
          <p>
            In an ordinary run, an equation <code>x = 3</code> on an unknown <code>x</code> would
            bind it, and succeed. Here it can't bind <code>x</code>, because <code>x</code> stands
            for every integer, and most of them aren't 3.
          </p>
          <p>
            The arbitrary argument is called a <T k="skolem" />. It is the dual of a logic variable,
            and the difference between the 2 is important here. A logic variable is existential: an
            equation may bind it, and then the equation succeeds. A skolem is universal: it already
            is some value, we just don't know which one. So an equation on it is a test that may
            fail.
          </p>
          <Run id="verifyDomain">
            Now put the same test in the domain and the claim holds, so verify reports nothing
            (under an example, a function that is proved prints no line). The claim is only about
            the calls that the parameter accepts, so an argument that fails the domain simply wasn't
            a call of <code>f</code>. And what the domain establishes (<code>x = 3</code>) is known
            in the body.
          </Run>
          <p>
            In funl, a skolem is a value of the machine like the others, an unknown constant. It
            binds a logic variable like any value does, it crosses the boundary of a search with no
            proxy, and nothing can bind it.
          </p>
          <p>
            So the check has a fixed layout. The matches of the domain run first, <em>outside</em>{" "}
            the check of the effect, and the body runs inside it. This layout comes from the
            authors. They define <T k="essentialVerse" /> by a rewriter (a Haskell program that
            rewrites terms until a value is left), and their verifier is that same rewriter, run on
            skolems. Here is the term it builds for a function definition:
          </p>
          <Fig
            caption={
              <>
                What the authors' rewriter generates for each function definition (
                <code>u ⇝ t</code> reads "match <code>u</code> against <code>t</code>"). funl's
                machine, when it runs in verify mode, does the same for a function term that
                declares <code>&lt;succeeds&gt;</code>, <code>&lt;decides&gt;</code> or{" "}
                <code>&lt;fails&gt;</code>: besides making the function value, it starts a search of
                a new kind, <code>verify</code>, for it.
              </>
            }
          >
            <VerifyAnatomy />
          </Fig>
        </>
      ),
    },
    {
      id: "when",
      title: "When a function is verified",
      body: (
        <>
          <p>
            Before we go on, you may wonder <em>when</em> all this happens. A typechecker reads the
            source text once, before anything runs, and checks every function in it, whether the
            program uses it or not. Verify works differently, and the line between static and
            dynamic is a bit blurred here, so let's be precise.
          </p>
          <p>
            To verify a program, funl runs it once with verify switched on. We'll call this the{" "}
            <em>verifying run</em>. You don't start it (the debugger and this guide do it for you),
            and it is not the run you step through (unless you open a verification with its{" "}
            <code>step it</code> link), but it does what an ordinary run does, on the same machine.
            There's nothing unknown in it, since a program has no inputs. What it adds happens at
            function definitions. When it reaches one like <code>f := (x: int) =&gt; …</code>, the
            machine builds a function value out of it, i.e. the code of the function together with
            the variables it uses from around it (a <T k="closure" />, in the usual jargon). If the
            function declares an effect, the verifying run also starts the <em>verification</em> of{" "}
            <code>f</code> right there. That one is the other kind of run, the one of the previous
            section. It runs the body of <code>f</code> on a skolem, so it is symbolic, and it goes
            beside the program without changing what the program does (the answers are the same with
            or without it).
          </p>
          <Run id="verifyCapture">
            <code>f</code> is proved. Its body tests <code>k &gt; 0</code>, and <code>k</code> isn't
            a parameter, it comes from around <code>f</code>. The verification knows that{" "}
            <code>k</code> is 3, so the test always passes. Now change <code>k := 3</code> to{" "}
            <code>k := 0</code>. The verdict flips to "this function fails", whatever the argument
            (and <code>f[5]</code> fails too).
          </Run>
          <p>
            That's the reason for doing it this way. A checker that only reads the source would have
            to treat <code>k</code> as some unknown integer, and the best it could say about{" "}
            <code>k &gt; 0</code> is "may fail". Starting where the verifying run makes{" "}
            <code>f</code> means the verification sees what <code>f</code> captures, as the program
            binds it. It's also what the authors do, their rewriter puts the check at each function
            definition (the figure above).
          </p>
          <p>
            But there's a flip side. A function that the verifying run never makes is not verified
            this way
          </p>
          <Run id="verifyNeverMade">
            The test <code>0 &gt; 1</code> fails, so the verifying run never reaches the definition
            of <code>f</code>, and nobody verifies it. Note that the example doesn't say{" "}
            <code>f</code> is fine, it says that <code>f</code> has no verdict. Change the test to{" "}
            <code>0 &lt; 1</code> and <code>f</code> is verified, and flagged (it may fail where{" "}
            <code>x ≤ 0</code>; with no example, since <code>f</code> isn't defined at the top of
            the program).
          </Run>
          <p>
            Is that a weakness? Less than it looks. A function is made wherever its definition is
            evaluated, and that includes a function passed inline as an argument, like a callback
            given to a map function (it is made when the call runs). And the verifying run is not a
            sample of what the program does. The program has no inputs, and the run follows every
            alternative of every choice (it only drops what <code>one</code> or <code>if</code>{" "}
            commit away), so it <em>is</em> what the program does (as long as it ends within its
            budget, we'll come to that). In the example above, the branch isn't skipped by chance,
            no run of this program will ever take it. So a function that the verifying run never
            makes never runs in this program, and nothing in this program can break it. Its verdict
            would only matter if you reused it in another program, and there it would be verified
            where that program makes it.
          </p>
          <p>
            There's one real gap though. A function defined inside another one is made each time the
            outer one is called. If the program never calls the outer function, the inner one is
            only made inside the outer one's verification, on a skolem. And a function made inside a
            verification is not verified there (same as the authors), its calls are simply run. So
            it falls between the 2 kinds of run. We'll see what funl says about it in a moment, when
            running has no verdict.
          </p>
        </>
      ),
    },
    {
      id: "worlds",
      title: "A test on the unknown splits the world",
      body: (
        <>
          <p>
            In the first example of this part, the test <code>x = 3</code> could go both ways, and
            the finding even told us when it fails. So the machine must have a way to follow both
            answers. What does it do exactly when the body asks a question about the skolem that
            nobody can answer? Take a simple function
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
            Notice that it's the <em>world</em> that splits, and not the search the test sits in.
            Why? Think about <code>if (x &gt; 0)</code>. If we forked inside the condition like a
            choice does, the <code>if</code> would see an alternative that succeeds, and it would
            always take <code>then</code>. With a split, each world has its own <code>if</code>, and
            inside a world the condition is just true or false. So choice, <code>one</code>,{" "}
            <code>all</code>, <code>if</code>, <code>for</code> and the scheduler are the ones of
            Part II, untouched.
          </p>
          <p>
            A split is also what a proof by cases is made of. Let's consider the following function
            (it's the third tab of the figure too)
          </p>
          <Run id="verifyCover">
            Each alternative may fail, but one of the 2 always succeeds, since an integer is either
            above 5 or it isn't. So the <code>one</code> always has a first result, the claim holds,
            and verify reports nothing.
          </Run>
          <p>
            How does running see that? No single run could tell that one of the 2 alternatives
            always succeeds. But the first test, <code>x &gt; 5</code>, splits the world, and each
            case is a run of its own. Where <code>5 &lt; x</code>, the first alternative gives 1.
            Where <code>x ≤ 5</code>, the first one fails, and the second test is already settled by
            what the world assumes, so the second one gives 2. Each world has exactly one result.
          </p>
        </>
      ),
    },
    {
      id: "verdict",
      title: "Proved, violated, stuck",
      body: (
        <>
          <p>
            When no world can run any more, we read the verdict off the worlds. Each world ended in
            one of 4 ways:
          </p>
          <Table
            head={["A world that", "Counts as"]}
            rows={[
              ["failed in the parameter's match", "fine: it was not a call"],
              ["passed the check", "fine"],
              [
                "gave a count that the effect doesn't allow, or broke a check inside the body",
                "a violation, and its assumptions describe the arguments that do it",
              ],
              ["can't finish", <>a finding of its own, "may get stuck"</>],
            ]}
          />
          <p>
            If every world is fine, the function is <em>proved</em>. If some world is a violation,
            it is <em>violated</em>. We've seen both already. The last row is new, so let's look at
            an example (it's also the last tab of the figure of worlds above).
          </p>
          <Run id="verifyStuck">
            <code>x</code> has no annotation. Where it is an integer, <code>f</code> returns. Where
            it isn't, <code>x + 1</code> has no rule for it (<code>+</code> only accepts integers),
            so it can't take a step, as a run of <code>f[()]</code> shows. Write{" "}
            <code>(x: int)</code> and it's proved.
          </Run>
          <p>
            A run that is <T k="stuck" /> gives neither a result nor a failure, so it has a verdict
            of its own, <em>stuck</em>. This means that "doesn't get stuck" is part of what "proved"
            claims. The authors reject a function on a stuck copy, like on any other violation. funl
            names the reason.
          </p>
          <p>A run can also be stuck in the parameter's type. Look at this program</p>
          <Run id="verifyTypeStuck">
            The run is stuck in <code>nat</code>, because <code>n &gt;= 0</code> has no rule for a
            tuple. And <code>f</code> is the one flagged for it, "may get stuck", with{" "}
            <code>f[()]</code> as the example and <code>n &gt;= 0</code> among the culprits. Now
            write <code>nat := (n: int) =&gt; …</code>. The tuple is then rejected by the match, the
            call simply fails, and the finding is gone.
          </Run>
          <p>
            Why is <code>f</code> flagged, when the comparison is written in <code>nat</code>?
            Because the parameter's match runs <code>nat</code> where the call is, like the body
            runs a function that it calls. So a call of <code>f</code> on a tuple is stuck, and it
            doesn't matter where the stuck step is written. The authors reject <code>f</code> here
            too. The fix belongs to the type though, as the example shows. (A type that declares its
            effect and its range is another story. It is verified on its own and answers for itself,
            like any callee with a declaration. We'll see what that means with calls.)
          </p>
          <p>
            So running has 3 words for a function: proved, violated and stuck. In the examples of
            this guide a proved function prints nothing, and the other 2 come as findings under the
            code.
          </p>
        </>
      ),
    },
    {
      id: "unknown",
      title: "When running has no verdict",
      body: (
        <>
          <p>
            So far so good. But running doesn't always reach one of its 3 words. Take a function
            that reads a var
          </p>
          <Run id="verifyFallback">
            <code>c</code> is a var, so the verification of <code>f</code> stops at the read. There
            is a finding anyway, and it's marked "by analysis" (we'll see right below what that
            means). Now change <code>&lt;succeeds&gt;</code> to <code>&lt;decides&gt;</code>. The
            finding goes away, and a muted line says "by analysis: no finding".
          </Run>
          <p>
            Worlds don't model references (the authors' rewriter has no state at all, so here funl
            is past its reference). When the body touches one, the world gives up, and running says{" "}
            <em>unknown</em> for the function. It's what running says each time it can't conclude,
            and it says why. The debugger shows the reason on the function's row. Under an example
            of this guide, you'll see it only when there's no finding to print.
          </p>
          <p>
            So where does the finding come from? When running says <em>unknown</em>, it didn't
            guess. funl then falls back on a second checker, which we'll call <em>the analysis</em>.
            The analysis doesn't run anything. It walks over the program and describes each
            expression (how many results it can give, and what kind of values), and it doesn't give
            up on a reference or on a recursion. But it is coarser than running (we'll see why when
            we look inside it, later in this part), so it has less to say. It can add a finding,
            like "may fail", but it can never say "proved".
          </p>
          <p>
            In our example the analysis doesn't know what <code>c</code> holds when <code>f</code>{" "}
            is called (for it, <code>c</code> is some integer and nothing more), so it says "may
            fail", and <code>f</code> is violated, by analysis. With <code>&lt;decides&gt;</code>{" "}
            the analysis has nothing to object to.
          </p>
          <p>
            Does "no finding" mean proved? No, and funl is careful not to say so. Only the machine
            is allowed to say "proved". That word claims that no call breaks the effect{" "}
            <em>or gets stuck</em>, and the analysis never looks for a stuck run (it's also silent
            on some calls that error). So when running says <em>unknown</em> and the analysis finds
            nothing, the function is shown as <T k="unrefuted">"no finding"</T>, with the reason why
            running gave up.
          </p>
          <p>
            There's one case left, the one where the analysis didn't look at the function either.
            This happens with a function that is made inside another one
          </p>
          <Run id="verifyNested">
            <code>g</code> is proved. In its verification the call to <code>h</code> was simply run,
            on the unknown <code>u</code>. But <code>h</code> itself has no verdict, because nobody
            verified it on its own. Now replace the last line with <code>g[1]</code>. The verifying
            run makes <code>h</code>, so it is verified like any other function, and the line goes
            away.
          </Run>
          <p>
            We saw that a function made inside a verification is not verified there. The verifying
            run never makes <code>h</code>, so running says <em>unknown</em> for it, and the
            analysis has no verdict on it either (its own pass also meets <code>h</code> only inside
            the check of <code>g</code>, and it doesn't check a function there). Such a function is{" "}
            <em>not checked</em> (the examples of this guide print "has no verdict", and the
            debugger tags it "not checked"). Note that <code>g</code> doesn't depend on what{" "}
            <code>h</code> declares, since the call was run.
          </p>
        </>
      ),
    },
    {
      id: "words",
      title: "The words of a verdict",
      body: (
        <>
          <p>
            We now have 6 words for what a function reads. Since we'll use them all the time, let's
            put them in one place:
          </p>
          <Table
            head={["The word", "Who says it", "What it claims", "How it's shown"]}
            rows={[
              [
                "proved",
                "running",
                "no call breaks the effect, breaks a check in the body, or gets stuck",
                "nothing under an example of this guide; the tag in the figure of worlds and in the debugger",
              ],
              [
                "violated",
                <>
                  running, or the analysis when running says <em>unknown</em>
                </>,
                <>some call may break the effect: "may fail", "may give several results"</>,
                <>
                  a finding under the code; when the analysis speaks in place of running, marked "by
                  analysis" here and "via analysis" in the debugger
                </>,
              ],
              ["stuck", "running", "some call may wait for good", <>a finding, "may get stuck"</>],
              [
                <em key="u">unknown</em>,
                "running",
                "nothing: running couldn't conclude",
                "never alone: violated, no finding or not checked takes its place",
              ],
              [
                "no finding",
                "the analysis",
                <>
                  running said <em>unknown</em>, and the analysis found nothing. It's not a proof
                </>,
                <>a muted line, "by analysis: no finding; getting stuck is not checked"</>,
              ],
              [
                "not checked",
                "nobody",
                <>
                  running said <em>unknown</em>, and the analysis didn't look at the function either
                </>,
                <>the tag "not checked" in the debugger; "has no verdict" under an example here</>,
              ],
            ]}
          />
          <p>
            From now on we'll stick to these words. In particular the verdict <em>unknown</em>{" "}
            always means that running gave up, and what you read in its place is the analysis's, or
            "not checked". We'll write it in italics, to tell it apart from "an unknown", which is
            still a skolem or a logic variable. (There's one more word, "relative to", which we'll
            meet with calls.)
          </p>
          <Aside label="budgets">
            Besides something that worlds don't model, running says <em>unknown</em> when it runs
            out of budget. A verification has a budget of steps, of worlds, and of assumptions on
            one path. There's also a budget for the verifying run as a whole (20,000 steps on this
            page), and it is stricter. If that run is cut, <em>every</em> function is{" "}
            <em>unknown</em>, even the ones whose worlds all ended well. Why? Because a branch of
            the program is still running, and it may make the function again with other captures. So
            a run that is cut proves nothing, and the row in the debugger says "budget".
          </Aside>
        </>
      ),
    },
    {
      id: "findings",
      title: "What a finding shows",
      body: (
        <>
          <p>
            Now, what should a finding look like? Saying "this function may fail" about a body of 50
            lines is not very helpful. So a finding of verify comes with 3 things. They are the code
            to blame, which is the step that failed in the world that broke the claim, the
            assumptions of that world, and (when one is found) a call that shows it. Look again at
            the first example of this part. Its finding reads "may fail at <code>n &gt; 0</code>{" "}
            when n ≤ 0, e.g. <code>safe[0]</code>".
          </p>
          <p>
            Where does the example come from? Every finding is a "may", and funl tries to back it
            with a real call. The assumptions of the world usually give a candidate argument. But a
            candidate is not shown on the word of the assumptions alone. The function is first run
            on it, on the ordinary machine, and it becomes the example only if that run does what
            the finding says. Otherwise the function is run on a grid of ordinary arguments, to look
            for a run that shows the finding. And when nothing shows it, or when the function can't
            be run on its own (a function type, a function with a function-typed parameter, a
            function that isn't defined at top level), the finding stays but it says so, with the
            words "no example found".
          </p>
          <p>
            The code to blame is not always the test that failed. Take these 2 functions, which make
            our comparison once more
          </p>
          <Run id="verifyContext">
            <code>safe</code> is proved, because the failure of <code>n &gt; 0</code> just selects{" "}
            <code>else</code>. <code>first</code> is flagged, and what is underlined is the whole{" "}
            <code>one</code>, not the comparison.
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
                "a call taken by its declaration (we'll see it with calls)",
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
        </>
      ),
    },
    {
      id: "integers",
      title: "Facts about integers, and other questions",
      body: (
        <>
          <p>
            The first row of the table deserves a section of its own. Each fact about integers is a
            bound between 2 unknowns, or between an unknown and a constant, like <code>x ≤ 5</code>{" "}
            or <code>x &lt; y</code>. And every unknown integer is a symbol plus a literal offset,
            so <code>x</code> and <code>x + 1</code> are the same unknown seen from 2 places, and{" "}
            <code>x + 1 &gt; x</code> needs no assumption at all.
          </p>
          <p>
            At a comparison the machine asks whether the facts settle it, and there are 3 possible
            answers. If the facts <T k="entails">entail</T> the comparison, it succeeds and the
            machine goes on, with no split. If they refute it, it fails. Otherwise the world splits,
            and each copy adds one answer to its facts. If the facts of a copy can't hold together,
            the copy is discharged.
          </p>
          <p>
            The other operations ask their own questions, and the table below has the main ones. An
            operation that has no question to ask, like indexing an unknown or touching a reference,
            is <em>not modelled</em>. In that case the world is abandoned, and running says{" "}
            <em>unknown</em> for the function.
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
            The third row deserves an example. A product is outside what bounds between 2 unknowns
            can say, so <code>x * 2</code> is a new unknown. But it's not a blank one.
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
            real, it can never hide one. And funl tells you when that may be the case
          </p>
          <Run id="verifyNoExample">
            No integer has a negative square, but the facts only keep bounds, so the world of{" "}
            <code>x * x &lt; 0</code> exists, and it is stuck on <code>() + 1</code>. The finding
            reads "may get stuck (no example found)". The verdict isn't softened, a function with
            such a finding is never proved.
          </Run>
          <p>
            That's all we need for the rest of the part. If you're curious about how the facts are
            stored and questioned, the figure below is the solver on its own (but it's not required
            to follow the rest). The facts of a world are a set of{" "}
            <T k="differenceConstraint">difference constraints</T>, kept as a closed <T k="zone" />.
            Closed means that every implied bound is already in the matrix, so asking whether the
            facts entail a comparison is a lookup. And facts that can't hold together show up as a{" "}
            <T k="negativeCycle" /> in the graph.
          </p>
          <Fig
            caption={
              <>
                The solver of the worlds, on its own. Type some facts and a question. An edge from{" "}
                <em>a</em> to <em>b</em> of weight <em>k</em> reads <em>a − b ≤ k</em>, and the
                vertex 0 stands for the constant zero. The cells in blue are bounds derived by the
                closure.
              </>
            }
          >
            <ZoneLab />
          </Fig>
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
      id: "ground",
      title: "Which calls a verdict covers",
      body: (
        <>
          <p>
            One more thing before we look at calls from the inside: which calls does a verdict talk
            about? A skolem is <T k="ground" />, i.e. it's unknown to us but it holds no logic
            variable. So what verify proves is a statement about ground arguments. A call that
            passes an unknown (a logic variable, this time) is outside the proof, since the body
            might bind the unknown and behave differently. So that call is checked again where it's
            made.
          </p>
          <Run id="verifyGround">
            <code>f</code> is proved as declared, because its worlds are <code>i = 0</code>,{" "}
            <code>i = 1</code> and the rest, and each one has at most one result. The call{" "}
            <code>f[i]</code> passes a logic variable. Indexing binds it, once per position, so the
            call gives 2 results, and it is reported at the call. This report is the analysis's.
            Besides being our fallback, it looks at the calls that are outside any verified
            function. Note that it isn't marked "by analysis", since that mark is only for a
            function on which running said <em>unknown</em>.
          </Run>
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
            <strong>The callee declares an effect and a range.</strong> We saw in Part I that a
            range comes after the effects, like <code>: nat</code>, and that the result of the body
            is checked against it. Now a range is a type, and a type is just a function, so we can
            also write it in place, as a lambda. And since it's written inside the function, it can
            mention the parameter. For example <code>: (r =&gt; {"{ r > n; r }"})</code> takes the
            result <code>r</code>, checks that it's above the parameter <code>n</code>, and returns
            it. We'll use this form in the examples below, because it relates the result to the
            argument.
          </p>
          <p>
            With an effect and a range we have a contract, and we can use it without looking inside.
            The call is <T k="takenByDeclaration">taken by its declaration</T>. This means the
            parameter's match and the domain run for real (so a call outside the domain is still
            found), but the body doesn't run. Instead the call gives what the effect says, namely
            one result for <code>&lt;succeeds&gt;</code>, a failure for <code>&lt;fails&gt;</code>,
            and for <code>&lt;decides&gt;</code> the world splits on whether the call returns. And
            the result? It's a fresh unknown, on which we run the range. A world where the range
            rejects the unknown is discharged, since no call that returns comes back with such a
            result.
          </p>
          <Run id="verifyDeclared">
            <code>f</code> is proved without looking at the body of <code>g</code>.{" "}
            <code>g[x] &gt; x</code> holds because the range of <code>g</code> says so.{" "}
            <code>g</code> is verified on its own. Now weaken the range to <code>r &gt;= n</code>.{" "}
            <code>g</code> is still fine, and <code>f</code> isn't.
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
            funl adds to the authors' design. The analysis (the one we met as our fallback) has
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
          <p>
            "Relative to" is the last word of our vocabulary. It isn't a verdict, it comes next to
            the verdict that running gives (proved here, but a violated function can rest on a
            broken callee too), and it says that this verdict used the declaration of a callee that
            doesn't keep it. It shows on the function's row, in the debugger and in the figure of
            worlds, never under an example.
          </p>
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
                <>
                  none: running says <em>unknown</em>
                </>,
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
            is inlined instead. A recursive call can't be inlined, so in that case running says{" "}
            <em>unknown</em>. A closure made inside the verification is inlined too, because nobody
            verified it.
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
            line is the analysis's, which reports the same thing at the call.) Change{" "}
            <code>gg</code> to take an <code>int</code> and both go away.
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
            could be a function of any effect, a tuple, or neither. Verify doesn't guess. Running
            says <em>unknown</em>, and the function reads violated, by analysis ("may fail" and "may
            give several results", which is all one can say).
          </p>
          <Aside label="what the trust covers">
            The type is assumed only for the verified function's own typed parameter. The result of
            the unknown function is taken for a known value only where the type's range leaves it an
            integer. And for a recursive function with a function-typed parameter running says{" "}
            <em>unknown</em>, because verify gives up at the recursive call. These 3 are funl's own
            choices, on the cautious side.
          </Aside>
        </>
      ),
    },
    {
      id: "analysis",
      title: "How the analysis works",
      body: (
        <>
          <p>
            It's time to look inside the analysis. But first, a question you may have had for a
            while. The analysis doesn't give up where running does, on a reference or on a recursion
            it can't unfold. So why not just analyse everything?
          </p>
          <p>
            In fact that's how funl started. Its first verifier was the analysis alone, which is not
            how the authors do it. But it wasn't precise enough, and the real issue is what it does
            at a choice. The analysis is an <T k="abstractInterpretation">abstract interpreter</T>,
            i.e. it evaluates the program on descriptions of values instead of values. At a choice
            it follows every alternative, then it merges what they gave into one description and
            goes on with it. This merge is called a <T k="join" />. Let's see what it costs on 2
            programs.
          </p>
          <Fig
            caption={
              <>
                Here is the analysis alone. On the left a program you can edit, on the right its
                core (the form we saw in Part II). Hover a node to see what the analysis computed
                for it, click to keep it selected. The line under the panes is its finding, if it
                has one. The second tab is our function <code>h</code>, the one that running proved
                by cases.
              </>
            }
          >
            <XRay ids={["forgets", "cover"]} />
          </Fig>
          <p>
            Take the first tab. After <code>x := (1 | 2)</code> the program has exactly 2
            alternatives, and the machine gives exactly 2 answers, 10 and 20. But the analysis has a
            single <code>x</code> after the choice, and all it knows is <code>1 ≤ x ≤ 2</code>. It
            can't say "<code>x</code> is 1, or <code>x</code> is 2", so each test on <code>x</code>{" "}
            only decides, and the program comes out as <code>0..2</code>.
          </p>
          <p>
            The second tab is worse, because there the analysis flags a function that keeps its
            claim. It says that <code>h</code> may fail. Here's how it gets there:
          </p>
          <ul>
            <li>
              <code>x &gt; 5</code> may fail, so the first alternative is <code>0..1</code>
            </li>
            <li>
              <code>x &lt;= 5</code> may fail too, so the second one is <code>0..1</code> as well
            </li>
            <li>
              A choice adds the counts of its alternatives, which gives <code>0..2</code>. And{" "}
              <code>one</code> of <code>0..2</code> is <code>decides</code>
            </li>
          </ul>
          <p>
            What's lost is the "either/or". Inside each alternative the analysis knows which test
            passed. But the counts are added as if the 2 tests had nothing to do with each other,
            and when the join merges what the alternatives know, nothing records that one of the 2
            always passes. Proving <code>&lt;succeeds&gt;</code> for <code>h</code> takes a case
            split on <code>x &gt; 5</code>, which is precisely what a join throws away, and what
            running does with its worlds.
          </p>
          <p>
            So funl moved to the method of the authors, running the function on a skolem, and that's
            what decides a declared count now. The analysis was kept, as the fallback and for what
            running can't do. Here are its jobs today:
          </p>
          <ol>
            <li>
              It looks for findings where running says <em>unknown</em>. As we saw, this is less
              than a verdict
            </li>
            <li>It supplies the summary of a recursive function, as we saw with calls</li>
            <li>
              It checks the heap effects (we'll see them below), and the checks and calls that are
              outside any verified function
            </li>
            <li>
              It computes a shape and a count for every expression, and a signature for every
              function, with nothing declared. That's what the Core view of the debugger shows for
              each node
            </li>
          </ol>
          <p>
            The last job is the one the others are built on, so let's look at it closer, with a few
            more programs.
          </p>
          <Fig
            caption={
              <>
                The same figure, on other programs. Hover any core node to see its shape and count.
              </>
            }
          >
            <XRay ids={["meet", "product", "one", "fact"]} />
          </Fig>
          <p>
            For every node of the core, the analysis computes 2 things. The first is its{" "}
            <em>shape</em>, which is a set of values: <code>int</code>, <code>(int, int)</code>,{" "}
            <code>[]int</code> for tuples of any length, a function, a reference, a union of these,{" "}
            <code>any</code>, or the empty set. The second is its count, the range we defined at the
            start of this part.
          </p>
          <p>
            Shapes form a <T k="lattice" /> in the usual way, with one twist that comes from the
            language. A choice joins shapes, like branches do in any analysis. But an equation{" "}
            <T k="meet">meets</T> them: after <code>a = b</code> succeeds, both sides are in the
            intersection, and an empty intersection means the equation can't hold (the first tab of
            the figure just above shows both). Narrowing by equations is the logic programming half
            of the lattice.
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
          <Aside label="no annotations needed">
            Notice in the last tab that <code>fact</code> gets the signature{" "}
            <code>(int)&lt;succeeds&gt; =&gt; int</code> with nothing declared. The analysis is
            whole-program and follows calls, that's why it can afford to have no type variables.
          </Aside>
        </>
      ),
    },
    {
      id: "evaluator",
      title: "A second evaluator",
      body: (
        <>
          <p>
            If you open the source of the analysis looking for typing rules, you won't find any.
            What you'll find is a second evaluator. It walks the core in evaluation order like the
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
            The figure above is the join of the previous section again, this time with what it
            merges. Now let's look at the 2 last rows of the table, calls and references.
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
            Open the tab "Recursion iterates to a fixpoint" and click <code>nat[0]</code>. How do we
            get <code>1..∞</code> for it? We analyze the body of <code>nat</code> for this argument,
            and when we meet the recursive call we answer with the current approximation of the call
            we're inside (we start from "no result yet"). Then we repeat with what we got, until
            nothing moves. That's a <T k="fixpoint" />, and it's where the summary of a recursive
            function comes from.
          </p>
          <Aside label="so that it ends">
            A count that keeps growing is <T k="widening">widened</T> to ∞ after 3 rounds, and a
            tuple that keeps nesting is cut off at depth 4. The exact numbers are arbitrary, bigger
            ones would give a bit more precision. What matters is that the iteration ends.
          </Aside>
          <Aside label="one analysis per shape">
            Calls are analyzed <T k="polyvariant" />, i.e. we analyze the body again for each
            distinct argument shape and capture state, and we cache the result under that key.
          </Aside>
          <p>
            The analysis still has a verify of its own, and it's what's left of funl's first
            verifier. It analyzes the body of a declared function once on an argument known only as
            "some ground value", and it keeps facts along the way, like the worlds do. The
            difference is, once more, the join. Where 2 paths meet, only what <em>both</em> imply
            survives.
          </p>
          <Fig
            caption={
              <>
                What the analysis knows along a path, and what a join keeps of it. Neither function
                has a finding here. What a join can't keep is the "either/or" of the previous
                section.
              </>
            }
          >
            <XRay ids={["facts", "join"]} />
          </Fig>
          <Aside label="a known blind spot">
            The analysis follows evaluation order, not suspension. Stuck work is never called stuck
            by it. An operand of the wrong shape counts as failing, and one that is still unknown as
            "may fail". Running doesn't have this problem, since it <em>is</em> the machine.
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
            There's one family of effects that running doesn't check at all, the ones about state.
            We saw that any operation on a reference makes a world give up. So here the analysis
            works alone, and we follow the effect names of shipped Verse. Let's start from an
            example
          </p>
          <Run id="heapEffects">
            <code>count</code>'s var never leaves, so the analysis has nothing against it (that's
            what the muted line says, no finding, which is not "proved"). <code>add</code> declares{" "}
            <code>&lt;writes&gt;</code>, and it does write <code>total</code>, which it captured.
            But it also reads it, and that's the finding.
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
        </>
      ),
    },
    {
      id: "soundness",
      title: "What does verified mean?",
      body: (
        <>
          <p>
            It's time to say precisely what "proved" claims. We have the core of it already. On
            every ground argument that the parameter accepts, the body gives a number of results
            that the effect allows, it breaks no check inside it, and it doesn't get stuck. But this
            only holds under some conditions. There are 4 of them. We've met 3 on the way, and the
            second one is new.
          </p>
          <p>
            <strong>A function-typed argument keeps its type.</strong> This is the trust in a{" "}
            <T k="contract" /> that we saw with <code>apply</code>. It is checked where a known
            function meets the type.
          </p>
          <p>
            <strong>The captures are bound before the call.</strong> This is the new one, and it is
            the most subtle. Take this program
          </p>
          <Run id="verifyLate">
            The program gives 2 answers, so the single call <code>f[0]</code> gave 2 results. And{" "}
            <code>f</code> declares <code>&lt;succeeds&gt;</code>.
          </Run>
          <p>
            Let's go step by step. When <code>g</code> is made, <code>c</code> is still an unknown
            (a logic variable, not a skolem). The call <code>f[0]</code> runs <code>g</code>, which
            returns <code>(1, c)</code>. Then each alternative of the choice binds <code>c</code>,
            the first one to 2 and the second one to 3. Both succeed, which gives our 2 answers.
          </p>
          <p>
            Now, why can't verify just run <code>f</code> on its unknown argument and read the
            worlds, as usual? Because a verification sees a capture as the program finally binds it.
            With <code>c</code> bound, every world of <code>g</code> gives one known result, and the
            worlds of <code>f</code> would add up to "proved" too. But the call <code>f[0]</code>{" "}
            didn't see the final binding. It ran while <code>c</code> was still unknown, and it
            bound <code>c</code> itself, once in each alternative.
          </p>
          <p>
            So funl has a rule for this. A function that the verifying run calls while something it
            captures (directly or through a captured function) is still unknown is never proved.
            Running says <em>unknown</em> for it. Here <code>g</code> reads "no finding", and{" "}
            <code>f</code> has the 2 findings of the analysis, marked "by analysis". The 2 other
            lines are about the call <code>f[0]</code> itself. It is made before what <code>f</code>{" "}
            captures is known, so the analysis reports it where it's made too. "May give several
            results" is what really happens, and "may fail" is its conservative half.
          </p>
          <p>
            <strong>Every callee we relied on keeps its declaration.</strong> This is "relative to",
            which we saw with the range that rules out <code>x ≤ 0</code>. A callee that breaks its
            declaration is reported itself, and the caller stays proved relative to it. So "proved"
            has to be read with the list of what it relies on, which the debugger shows on the row.
          </p>
          <p>
            <strong>The run ends.</strong> We saw that{" "}
            <code>f := (n: int)&lt;succeeds&gt; =&gt; f(n)</code> is proved. The claim is about the
            runs that end (<T k="partialCorrectness" />
            ), so a run that diverges is not covered by it. Neither is a run that the machine cuts
            at its nesting limit (the cap on how deep searches may nest inside each other, a bit
            like the limit of a call stack).
          </p>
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
          <Aside label="once per alternative">
            If the parameter's match itself makes a choice, as with a type{" "}
            <code>t := (n =&gt; (n | n))</code>, each alternative is a world and the effect is
            checked for each one on its own. So a call gives the body's results once per
            alternative. It's the same for the authors.
          </Aside>
          <p>
            Now, what is the status of all this? The verifier is <T k="sound" /> by intent. A split
            loses nothing, and an approximation of the facts (a bound instead of a product, a fact
            dropped past the cap of 32 symbols) can only keep a world that no argument takes, i.e.
            add a "may". But there is one place where a world could be <em>missing</em>, and it's
            the recursive call with no range. Its result takes its kinds from the summary of the
            analysis, and a <code>&lt;succeeds&gt;</code> call whose summary has no result at all is
            discharged. So if the analysis missed a kind of result, some run would take a world that
            the verification never had. And the analysis is not proved either, it's only fuzzed
            against the machine.
          </p>
          <p>
            To be honest, none of the rest is proved either. In particular "doesn't get stuck" rests
            on an argument that the step taken for a call waits wherever the call's own work could
            wait, and that argument is made case by case. So we test against the one thing that is
            authoritative, the machine. Every finished world gives several arguments that satisfy
            its assumptions, and the ordinary machine, run on each, must end as the world says. A
            function reported proved is run on a grid of arguments, where every run that ends must
            keep the effect and none may be stuck. And a table of small functions, many translated
            from the authors' tests, records the verdict of the analysis, of verify, and of the
            authors' own tester. The other tests, and the numbers, are in{" "}
            <code>docs/verify-machine.md</code>.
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
            The authors' verifier is their rewriter, run on skolems. Ours is the machine, run on
            skolems. The design is theirs, and here is where funl departs from it:
          </p>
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
              [
                "Out of budget",
                "times out",
                <>
                  <em>unknown</em>, then the analysis
                </>,
              ],
              ["State", "none", "heap effects, by the analysis"],
              ["Outcome", "the program does not reduce", "diagnostics; the program runs"],
            ]}
          />
          <p>
            Do the 2 agree on verdicts? On most functions of our table they do. Where verify accepts
            a function that the authors reject, we ran the function on the ordinary machine on
            concrete arguments, and each time it gives exactly one result. So these are limits of
            their solver and not mistakes of funl's. It draws nothing from a <code>+</code>, it
            doesn't sharpen a bound with a disequality, and it has no bound on a sum or a product.
            We found no function in that table where verify is wrong on the merits.
          </p>
          <p>
            Now the other side of the story, because this makes the agreement look a bit better than
            it is. For a recursive function that declares no range, the authors' verdict was
            measured with an <code>:int</code> range <em>added</em> on the Verse side. As written in
            funl, these functions time out there. Their design asks for the range, funl fills it in
            from the analysis. It's a decision of funl, not a disagreement on the facts. Also, the
            authors say "rejected" where funl says "stuck". Both refuse the function, we just name
            the reason. The comparison, row by row, is in <code>docs/verify-machine.md</code>.
          </p>
        </>
      ),
    },
    {
      id: "prover",
      title: "A prover, not a proof checker",
      body: (
        <>
          <p>
            Before we close, let's see what kind of tool verify is. There are 2 ways for a program
            to establish that a claim holds. A <T k="proofChecker" /> is handed the proof, and it
            only verifies that each step follows the rules. A <T k="prover" /> is handed only the
            claim, and it has to search for the proof itself. It's a bit like the difference between
            marking a student's solution and solving the exercise yourself.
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
            than funl's.
          </p>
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
            find one that exists, as we saw with the recursive call that has no range). Also,
            equality here is unification, decided as the program runs. There are no identity proofs
            to transport along.
          </Aside>
          <p>
            Now we can go back to the question we started with, and put the 2 disciplines side by
            side:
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
          <p>Main takeaways of this part:</p>
          <ol>
            <li>
              A type is a function that returns its argument or fails. So checking types amounts to
              checking that some calls can't fail where nothing would catch the failure, i.e. to
              checking a count
            </li>
            <li>
              The method is to run the function on the real machine, with a skolem as argument. A
              test that the skolem would decide splits the world in 2, and every world left must
              keep the effect
            </li>
            <li>
              Running says proved, violated or stuck. When it says <em>unknown</em>, what is shown
              is the analysis's (violated or no finding), or "not checked" when the analysis didn't
              look either. Only the machine says "proved"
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
              The analysis is the fallback, for what running can't answer. It is coarser, because it
              joins where running splits, so it loses the "either/or". It still gives signatures,
              shapes and counts, heap effects, and its findings where running says <em>unknown</em>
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
