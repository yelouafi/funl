import { VerifyAnatomy } from "./figures.tsx";
import { Aside, Fig, Table } from "./parts.tsx";
import type { Part } from "./parts.tsx";
import { Run } from "./Runnable.tsx";
import { T } from "./Term.tsx";
import { Worlds } from "./Worlds.tsx";

import { ZoneLab } from "./ZoneLab.tsx";

export const verifier: Part = {
  id: "verifier",
  kicker: "Part III",
  showsInconclusive: true,
  title: "The verifier",
  lede: (
    <>
      Verse has a static discipline, but it is not a type system in the sense you'd implement from a
      textbook. There's no language of types, no typing judgement, and no unification of type
      variables. What we have instead is a program, a claim about how many results a function gives,
      and a checker that runs the function on an unknown argument to see if the claim can break. In
      this part we'll see how funl does it. The machine of Part II runs the function, and splits the
      run in two each time the argument would decide.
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
            More precisely, a count is a range, from the fewest results to the most. The 4 effects
            of Part I name 4 of these ranges:
          </p>
          <Table
            head={["Count", "Effect", "A call gives"]}
            rows={[
              [<code key="1">0..0</code>, <code key="2">&lt;fails&gt;</code>, "no result"],
              [<code key="1">0..1</code>, <code key="2">&lt;decides&gt;</code>, "at most one"],
              [<code key="1">1..1</code>, <code key="2">&lt;succeeds&gt;</code>, "exactly one"],
              [<code key="1">0..∞</code>, <code key="2">&lt;iterates&gt;</code>, "any number"],
            ]}
          />
          <p>
            In our example the body of <code>safe</code> is <code>0..1</code>, because of the
            comparison, and the claim is <code>1..1</code>.
          </p>
          <p>
            Remember that <strong>every function makes such a claim</strong>. One with no effect
            written is <code>&lt;succeeds&gt;</code>, and it is checked like the others (the finding
            then reads "a function with no effect is &lt;succeeds&gt;, but this one may fail"). So a
            type or a filter, which may fail, has to say <code>&lt;decides&gt;</code>, and a
            generator <code>&lt;iterates&gt;</code>. Since <code>0..∞</code> allows every count, an{" "}
            <code>&lt;iterates&gt;</code> function can't break its count. What verify may still find
            in one is the rest of what we'll see in this part, a run that gets stuck (a check inside
            the body with the wrong count is one way to get stuck).
          </p>
          <p>
            One thing before we go on: in funl, verify only reports. A program it flags still runs,
            just as if verify weren't there. That's handy for the examples of this part. Under each
            one, what the program gives (and the branches that fail) comes from running it as usual,
            and the lines marked <em>verify</em> come from the verifier. So you can see a finding
            next to what the program really does.
          </p>
          <Aside label="shown, not enforced">
            Here funl departs from Verse, which rejects the program.
          </Aside>
        </>
      ),
    },
    {
      id: "skolem",
      title: "Running the function on a skolem",
      body: (
        <>
          <p>
            An effect is a claim about <em>every</em> call of a function, and we can't run them all.
            So how can we check it? We do what a proof of a universal statement does: we pick an
            arbitrary argument and run the body on it. This is how Verse checks a function, and it's
            what "verify" (or just "running") means in this part. Take a simple function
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
            In funl, a skolem is a value of the machine like the others, a constant we know nothing
            about. It binds a logic variable like any value does, it crosses the boundary of a
            search with no proxy, and nothing can bind it.
          </p>
          <p>
            So the check has a fixed layout. The matches of the domain run first, <em>outside</em>{" "}
            the check of the effect, and the body runs inside it. This layout comes from Verse. Its
            authors define it by a rewriter, which we'll call the <em>reference rewriter</em> (a
            Haskell program that rewrites terms until a value is left), and Verse's verifier is that
            same rewriter, run on skolems. Here is the term it builds for a function definition:
          </p>
          <Fig
            caption={
              <>
                What the reference rewriter generates for each function definition (
                <code>u ⇝ t</code> reads "match <code>u</code> against <code>t</code>"). funl's
                machine, when it runs in verify mode, does the same for every function term (with{" "}
                <code>check&lt;succeeds&gt;</code> when no effect is written): besides creating the
                closure, it starts a search of a new kind, <code>verify</code>, for it.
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
            When does all this happen? A typechecker works on <em>function definitions</em>, the{" "}
            <code>f(x: int) := …</code> in the source: it checks each one once, before anything
            runs. Verify works on <T k="closure">closures</T>, the values a run creates when it
            evaluates a definition. One definition may create many closures, or none.
          </p>
          <p>
            To verify a program, funl runs it once more with verify switched on: the{" "}
            <em>verifying run</em>. It's an ordinary run, with nothing unknown in it, since a
            program has no inputs (though a program that reads from outside, like a file or what the
            user types, would be considered to have one). The one difference: each time it creates a
            closure, it also starts the <em>verification</em> of that closure right there, the run
            on a skolem of the previous section. The program's answers don't change.
          </p>
          <Run id="verifyCapture">
            <code>f</code> is proved: when its closure is created, <code>k</code> is already 3, so{" "}
            <code>k &gt; 0</code> always holds. Now change <code>k := 3</code> to{" "}
            <code>k := 0</code>, and <code>f</code> is flagged on every argument (<code>f[5]</code>{" "}
            fails too).
          </Run>
          <p>
            That's the point of doing it this way: the verification sees what the closure captures,
            as the program binds it. A checker that only reads the definition would only know that{" "}
            <code>k</code> is some integer, and <code>k &gt; 0</code> "may fail".
          </p>
          <p>
            The flip side: a definition the run never evaluates creates no closure, so nothing gets
            verified.
          </p>
          <Run id="verifyNeverMade">
            <code>0 &gt; 1</code> fails, so the run never evaluates the definition of <code>f</code>
            , and <code>f</code> is inconclusive, not proved. Change the test to{" "}
            <code>0 &lt; 1</code>: a closure is created, verified, and flagged (it may fail when{" "}
            <code>x ≤ 0</code>).
          </Run>
          <p>
            That's less of a problem than it sounds. The run follows every choice the program makes,
            so it <em>is</em> what the program does (within its budget). A definition it never
            evaluates never runs in this program, so nothing here can break it. And a function
            passed inline, like a callback, gets its closure when the call runs, so it's verified
            too.
          </p>
          <p>
            The real gap is a definition inside another function. It creates a closure each time the
            outer function is called. If the program never calls the outer function, the inner
            closure is only created inside the outer one's verification, and a closure created there
            isn't verified. We'll see in a moment what verify says about it.
          </p>
          <Aside label="in Verse">
            Verse does the same on both counts. Its check is placed at each function definition (the
            figure of the previous section), so it runs when the definition is evaluated, and a
            closure created inside a verification is not verified there.
          </Aside>
        </>
      ),
    },
    {
      id: "worlds",
      title: "A test on a skolem splits the world",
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
            The machine can't pick one answer. If <code>x</code> were a logic variable, the test
            would simply wait until some equation binds it, as in Part I. But remember that a skolem
            stands for every integer at once. Nothing will ever bind it, so waiting would last
            forever, and picking one answer would cover only some of the arguments. So the machine
            takes both: it splits the run in 2 <T k="world">worlds</T>, one where{" "}
            <code>x &gt; 0</code> and one where it isn't, and each world carries that assumption
            from then on.
          </p>
          <p>
            So what is known about the skolem lives in the world, not in the value. Each world is
            its own copy of the whole verification (the store, the pending work, the nested
            searches), with its assumptions so far. In more detail, here is what happens at a test
            on the skolem:
          </p>
          <ol>
            <li>
              The machine asks the world. If the world's existing assumptions already imply the
              answer, the test succeeds or fails as usual, and there's nothing else to do
            </li>
            <li>
              Otherwise the whole world is replaced by 2 copies, one that assumes the test holds and
              one that assumes it doesn't. A copy whose new assumption contradicts its existing ones
              stands for no argument, so it is thrown away. We say it is <T k="discharged" />
            </li>
            <li>The test then runs again in each copy, and this time it has a definite answer</li>
          </ol>
          <Fig
            caption={
              <>
                Here is the verifier running live. For each function, we see the worlds its run
                split into, with what each one assumes (read it from the root down) and how it
                ended. You can edit the source.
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
              ["can't finish", <>a finding of its own, "may get stuck", when a run shows it</>],
            ]}
          />
          <p>
            A failure only counts if it reaches the check of the function. As we saw in Part I,{" "}
            <code>if</code>, <code>one</code> and <code>all</code> absorb the failures of what they
            run, so those never break the claim. Here is our comparison used twice
          </p>
          <Run id="verifyContext">
            <code>safe</code> is proved, because the failure of <code>n &gt; 0</code> just selects{" "}
            <code>else</code>. <code>first</code> is flagged, and what is underlined is the whole{" "}
            <code>one</code>, not the comparison: <code>one</code> itself fails when its body gives
            nothing.
          </Run>
          <Aside label="failure contexts">
            Shipped Verse makes this a rule: a failable expression may only appear in a{" "}
            <T k="failureContext" />. funl doesn't enforce it, verify just gets there on its own.
          </Aside>
          <p>
            If every world is fine, the function is <em>proved</em>. If some world is a violation,
            it is <em>violated</em>. And if some world can't finish (and none is a violation), it is{" "}
            <em>stuck</em>, provided a run on some argument gets stuck there too (we'll see why with
            the examples below). We've seen the first 2 already. Stuck is new, so let's look at an
            example (it's also the last tab of the figure of worlds above).
          </p>
          <Run id="verifyStuck">
            <code>x</code> is <code>any</code>, so nothing rejects a tuple. Where it is an integer,{" "}
            <code>f</code> returns. Where it isn't, <code>x + 1</code> has no rule for it (
            <code>+</code> adds <code>1</code> only to an integer), so it can't take a step, as a
            run of <code>f[()]</code> shows. Write <code>(x: int)</code> and it's proved.
          </Run>
          <p>
            Such a run gives neither a result nor a failure, which is why it gets a verdict of its
            own. It also means that "proved" claims a bit more than the effect: no call gets stuck
            either.
          </p>
          <p>A run can also be stuck in the parameter's type. Look at this program</p>
          <Run id="verifyTypeStuck">
            The run is stuck in <code>nat</code>, because <code>n &gt;= 0</code> has no rule for a
            tuple. <code>nat</code> is flagged for it, but so is <code>f</code>, "may get stuck",
            with <code>f[()]</code> as the example and <code>n &gt;= 0</code> among the culprits.
            Now write <code>nat(n: int)&lt;decides&gt; := …</code>. The tuple is then rejected by
            the match, the call simply fails, and both findings are gone.
          </Run>
          <p>
            Why is <code>f</code> flagged, when the comparison is written in <code>nat</code>?
            Because the parameter's match runs <code>nat</code> where the call is, like the body
            runs a function that it calls. So a call of <code>f</code> on a tuple is stuck, and it
            doesn't matter where the stuck step is written. The fix belongs to the type though, as
            the example shows. (A type that declares a range is another story. It is verified on its
            own and answers for itself, like any callee with a range. We'll see what that means with
            calls.)
          </p>
          <Aside label="stuck in Verse">
            Verse rejects a function on a stuck copy, like on any other violation, and it rejects{" "}
            <code>f</code> in the example above too. funl names the reason.
          </Aside>
          <p>
            So running has 3 words for a function: proved, violated and stuck. In the examples of
            this guide a proved function prints nothing, and the other 2 come as findings under the
            code.
          </p>
        </>
      ),
    },
    {
      id: "inconclusive",
      title: "When running can't decide",
      body: (
        <>
          <Aside label="work in progress" inColumn>
            Verse itself is still a work in progress. Today it is defined by the reference rewriter
            (<a href="https://github.com/augustss/verse-semantics/tree/d0eabab">on GitHub</a>, at
            the version this guide follows), which doesn't have an answer for everything yet: state,
            for one, isn't implemented. Where Verse says nothing, we made some choices to keep
            things teachable, and the asides say so.
          </Aside>
          <p>
            So far so good. But running doesn't always reach one of its 3 words. Take a function
            that reads a var
          </p>
          <Run id="verifyReference">
            <code>c</code> is a var, so the verification of <code>f</code> stops at the read, and{" "}
            <code>f</code> is inconclusive (the line under the code says why). Changing{" "}
            <code>&lt;succeeds&gt;</code> to <code>&lt;decides&gt;</code> doesn't help, the read is
            still there. Now delete <code>c &gt; 3;</code> and <code>f</code> is proved.
          </Run>
          <p>
            Worlds don't model references. When the body touches one, the world gives up. A world
            that gives up can't be part of a proof, so if no other world breaks the claim, verify
            says <em>inconclusive</em> for the function. That's not a verdict about the function,
            just verify saying it couldn't tell (and why). Some of these cases, like this one, are
            parts of Verse that are still in progress.
          </p>
          <Aside label="in Verse">
            Verse, as it stands today, has no such word. A verification that doesn't reduce to a
            value rejects the function, and a function that reads a var never reduces there: the
            reference rewriter doesn't implement state yet.
          </Aside>
          <Aside label="heap effects" inColumn>
            The effects about state we met in Part I, <code>&lt;reads&gt;</code>,{" "}
            <code>&lt;writes&gt;</code> and <code>&lt;allocates&gt;</code>, are parsed but not
            checked (running gives up at the first reference anyway). So <code>count</code> and{" "}
            <code>add</code> in Part I, which declare them and touch a var, are inconclusive.
          </Aside>
          <p>
            A reference is not the only reason for an inconclusive verdict. Here's another one, a
            definition inside another function
          </p>
          <Run id="verifyNested">
            <code>g</code> is proved. In its verification the call to <code>h</code> was simply run,
            on the skolem <code>u</code>. But <code>h</code> itself is inconclusive, because nobody
            verified it on its own. Now replace the last line with <code>g[1]</code>. The verifying
            run calls <code>g</code>, which creates a closure of <code>h</code>, and that closure is
            verified like any other, and proved.
          </Run>
          <p>
            We saw that a closure created inside a verification is not verified there, and here the
            verifying run creates no closure of <code>h</code> anywhere else. Note that{" "}
            <code>g</code> doesn't depend on what <code>h</code> declares, since the call was run.
            Like a definition the run never evaluates, <code>h</code> is inconclusive because nobody
            looked.
          </p>
          <p>
            Here's a third reason, and it's about waiting. Remember from Part I that a step on a
            logic variable that isn't bound yet waits, and the rest of the branch goes on. A world
            can do the same
          </p>
          <Run id="verifyWaits">
            Every call of <code>f</code> gives one result, and still <code>f</code> is inconclusive.{" "}
            <code>y + 1</code> waits for <code>y</code>, which the next line binds. Now swap the
            first 2 lines of the body, and it's proved.
          </Run>
          <p>
            Why be so strict? In a world that waited, the order in which the work ran is one the
            machine picked, and a call in the program may run it in another order, with another
            ending (for instance, stuck where the world went on). So verify counts only the worlds
            where nothing waited, at any depth, even if it then went on. The same goes for a world
            discharged after it waited: being stuck for good on a skolem doesn't show that no
            argument gets there.
          </p>
          <p>
            And a world where nothing waited, is it the same as a call on any argument it stands
            for? That's how verify takes it (with the captures known and the callees proved, which
            we'll see below), but it isn't always true. At a choice, a call may go another way than
            the world did, and then "proved" can be false. We'll see an example when we ask what
            verified means.
          </p>
          <Aside label="waiting in Verse">
            Here funl departs from Verse, which accepts a function whose verification waits and then
            goes on. It's a price funl pays to avoid some false proofs.
          </Aside>
          <p>We'll meet other reasons on the way.</p>
          <Aside label="budgets" inColumn>
            Running also says inconclusive when it runs out of budget. And if the verifying run
            itself is cut, <em>every</em> function is inconclusive: the rest of the program might
            still have created another closure, with other captures.
          </Aside>
          <p>Let's put the 3 verdicts in one place, with inconclusive beside them:</p>
          <Table
            head={["Verify says", "What it claims", "How it's shown"]}
            rows={[
              [
                "proved",
                "no call breaks the effect or gets stuck (on a broken check, say)",
                "nothing under an example of this guide; a tag in the figure of worlds and in the debugger",
              ],
              [
                "violated",
                <>some call may break the effect: "may fail", "may give several results"</>,
                "a finding under the code",
              ],
              [
                "stuck",
                "some call waits for good, as a run shows",
                <>a finding, "may get stuck"</>,
              ],
              [
                "inconclusive",
                "nothing: running couldn't conclude",
                <>a line with the reason, "f inconclusive: …"</>,
              ],
            ]}
          />
          <p>(There's one more word, "relative to", which we'll meet with calls.)</p>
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
                "facts about the integer skolems",
                <code key="1">x ≤ 5</code>,
                "a comparison or an equation that had to split",
              ],
              [
                "what each skolem may still be: an integer, a tuple, a function, a reference",
                <code key="2">x is an integer</code>,
                <>
                  an annotation like <code>x: int</code>, or an operation that needs an integer
                </>,
              ],
              [
                "the items of a skolem that is assumed to be a tuple",
                <code key="3">argument is a tuple of 2</code>,
                <>
                  a match against <code>(a, b)</code>: the items are fresh skolems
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
            <code>k</code> is flagged. The finding comes with an example.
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
            bound between 2 skolems, or between a skolem and a number, like <code>x ≤ 5</code> or{" "}
            <code>x &lt; y</code>. And every integer skolem is a symbol plus a literal offset, so{" "}
            <code>x</code> and <code>x + 1</code> are the same skolem seen from 2 places, and{" "}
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
            operation that has no question to ask, like indexing a skolem whose shape is unknown (a
            parameter with no tuple pattern) or touching a reference, is <em>not modelled</em>. In
            that case the world is abandoned, so the function can't be proved, and unless another
            world breaks the claim it is inconclusive, as we saw with the var.
          </p>
          <Table
            head={["An operation on a skolem", "What it asks the world"]}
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
                "is it an integer? the result is the same skolem with a new offset",
              ],
              [
                "other arithmetic",
                "is it an integer? the result is a fresh integer skolem, with the bounds that the operands give",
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
                "is it a tuple of 2? if yes its items are fresh skolems, matched as usual",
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
            The third row deserves an example. A product is outside what bounds between 2 skolems
            can say, so <code>x * 2</code> is a new skolem. But it's not a blank one.
          </p>
          <Run id="verifyMult">
            This one is proved, because <code>x ≥ 0</code> times 2 is at least 0, and the new skolem
            starts with that bound. Change the test to <code>x * 2 &gt; x</code> and it is flagged
            (try <code>f[0]</code>). Make it <code>x: int</code> and it's flagged too.
          </Run>
          <p>
            In fact a computed integer only keeps <em>bounds</em>, and this has a price. The facts
            may describe a path that no argument takes. For example nothing in the facts says that{" "}
            <code>x * x</code> can't be negative. Such a world can only add a finding that isn't
            real, it can never hide one. And funl tells you when that may be the case
          </p>
          <Run id="verifyNoExample">
            No integer has a negative square, but the facts only keep bounds, so the world of{" "}
            <code>x * x &lt; 0</code> exists, and it fails. The finding reads "may fail (no example
            found)". The verdict isn't softened, a function with such a finding is never proved.
          </Run>
          <p>
            Now replace <code>fail</code> with <code>() + 1</code>. The world of{" "}
            <code>x * x &lt; 0</code> is stuck on it, and <code>f</code> is inconclusive, not stuck.
            A world that can't finish has waited, and we saw that a world that waited isn't a call
            we can trust. So "may get stuck" is said only with an example, a call that was run and
            got stuck; without one, verify says it couldn't tell.
          </p>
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
          <Aside label="beyond Verse">
            Our solver sharpens a bound with a disequality (<code>n ≥ 0</code> and{" "}
            <code>n ≠ 0</code> give <code>n ≥ 1</code>), which is what <code>fact</code>-shaped
            recursion needs, and it keeps bounds on sums and products. The Bellman–Ford solver of
            the reference rewriter does neither, so Verse rejects those functions.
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
            about? A skolem is <T k="ground" />, i.e. we don't know its value, but it holds no logic
            variable. So what verify proves is a statement about ground arguments. A call that
            passes an unknown (a logic variable) is outside the proof, since the body might bind the
            unknown and behave differently. So that call is outside what the verdict says.
          </p>
          <Run id="verifyGround">
            <code>f</code> is proved as declared, because its worlds are <code>i = 0</code>,{" "}
            <code>i = 1</code> and the rest, and each one has at most one result. But the call{" "}
            <code>f[i]</code> passes a logic variable. Indexing binds it, once per position, so the
            call gives 2 results, and verify says nothing about it. A verdict is about a function on
            ground arguments, and this call is outside it.
          </Run>
        </>
      ),
    },
    {
      id: "calls",
      title: "Calls: inlined, or taken by declaration",
      body: (
        <>
          <p>
            Our functions so far called nobody. What should a verification do when the body calls
            another function? The obvious answer is to keep running. A verification is a run, and a
            run runs its calls: the skolem goes into the body of the callee like any other value. We
            say the call is <em>inlined</em>.
          </p>
          <Run id="verifyInline">
            The body of <code>g</code> runs inside the world of <code>f</code>, so <code>g(x)</code>{" "}
            is <code>x + 1</code>, the same skolem with an offset, and the comparison holds with no
            split. Change the body of <code>g</code> to <code>n - 1</code> and <code>f</code> is
            flagged, with no condition on <code>x</code>, since every world fails.
          </Run>
          <p>So far so good. But inlining breaks on recursion. Let's examine this function:</p>
          <Run id="verifyUnfold">
            For this example only, verify inlines the recursive call too, as the reference rewriter
            does. The run of <code>f[2]</code> ends, since 2 is a number. But on the skolem the test{" "}
            <code>n &lt; 1</code> splits the world, and in the world of <code>n ≥ 1</code> the call
            runs the same body on <code>n - 1</code>, which splits again, and so on. Nothing tells
            the unfolding when to stop, so a budget does, and <code>f</code> is inconclusive.
          </Run>
          <p>
            Note that "recursive" here is about the run, not the text. A call is recursive when it
            comes back to a function whose body this verification is already running (funl sees it
            on the run's chain of calls, so a mutual recursion counts too). A plausible way out is
            to have something stand for such a call, without running it.
          </p>
          <p>
            <strong>The declaration.</strong> Every function has an effect, and it may have a range.
            Together they are a claim about every call, a <em>contract</em>, so we can use the claim
            instead of the body. Here, for the first time, verify stops running the program and
            relies on what is written instead. The call is then{" "}
            <T k="takenByDeclaration">taken by its declaration</T>.
          </p>
          <p>
            We saw in Part I that a range comes after the effects, like <code>: nat</code>, and that
            the result of the body is checked against it. Now a range is a type, and a type is just
            a function, so we can also write it in place, as a lambda (a{" "}
            <code>&lt;decides&gt;</code> one, like any type). And since it's written inside the
            function, it can mention the parameter. For example{" "}
            <code>: ((r: int)&lt;decides&gt; =&gt; {"{ r > n; r }"})</code> takes the result{" "}
            <code>r</code>, checks that it's above the parameter <code>n</code>, and returns it.
            We'll use this form in the examples below, because it relates the result to the
            argument.
          </p>
          <p>
            Remember the term that verify builds for a definition, from section 2. A call taken by
            its declaration reads the same lines from the other side: what the verification of{" "}
            <code>f</code> checks, the caller relies on.
          </p>
          <Fig
            caption={
              <>
                The term of section 2, as a call uses it. A world where the range rejects the result
                skolem is discharged, since no call that returns comes back with such a result.
              </>
            }
          >
            <VerifyAnatomy side="call" />
          </Fig>
          <p>
            Once we have contracts, there's no reason to keep them for recursion. funl takes{" "}
            <em>every</em> call to a function with a range by its declaration, so a caller is
            checked against what its callees promise, not against how they do it.
          </p>
          <Run id="verifyDeclared">
            <code>f</code> is proved without looking at the body of <code>g</code>.{" "}
            <code>g[x] &gt; x</code> holds because the range of <code>g</code> says so.{" "}
            <code>g</code> is verified on its own, and so is its range (it's a function too). Now
            weaken the range to <code>r &gt;= n</code>. <code>g</code> is still fine, and{" "}
            <code>f</code> isn't.
          </Run>
          <p>
            Observe that we <em>run</em> the range on the skolem, we don't just assume its checks. A
            range is a function, so it could return something other than what it checked. Since the
            result of the call is whatever the range returns, a range that changes its value can't
            fool the caller.
          </p>
          <p>
            A function with no range has no contract to use, so a call to it is inlined, as in the
            first example (<code>g</code> there declares no range). The authors' slides{" "}
            <a href="https://simon.peytonjones.org/oplss-26/">
              <em>Verifying Verse</em>
            </a>{" "}
            make the same point with a pair of functions (slides 4 and 5):
          </p>
          <Run id="verifyOpacity">
            <code>inc5</code> and <code>inc7</code> have the same body. But <code>inc5</code>{" "}
            declares the range <code>int</code>, so all <code>f5</code> knows of{" "}
            <code>inc5(x)</code> is that it's an integer, and <code>inc5(x) &gt; x</code> may fail.{" "}
            <code>inc7</code> declares no range, so its call is inlined, and <code>f7</code> is
            proved.
          </Run>
          <p>
            The slides call <code>inc5</code> <T k="opaque" /> and <code>inc7</code> transparent,
            and they want both kinds. Opacity is what makes verification modular, since a caller
            then doesn't depend on a body that may be large, or recursive, or change later. But a
            function like <code>nat</code>, or <code>inc7</code>, is only useful if its callers can
            see through it.
          </p>
          <p>
            A range can also be written in the body, as an ascription. Write the body of{" "}
            <code>inc7</code> as <code>:int = x + 1</code> and it has the range <code>int</code>, as{" "}
            <code>inc5</code> does, so <code>f7</code> is flagged too. An ascription further in
            works the same way, a little range of its own. Take{" "}
            <code>g(x: int) := {"{ z := x + 1; :int = z }"}</code>. A caller runs the body up to the
            ascription, and the ascribed value is taken as a declaration would be: it's a fresh
            skolem that <code>int</code> accepts, so <code>g(y) &gt; y</code> may fail. The same
            goes for an ascription in each branch of an <code>if</code>. In the verification of{" "}
            <code>g</code> itself, the ascription is just checked.
          </p>
          <p>
            A statement works the other way round. In a caller it runs as written, but in the
            function's own verification it is checked, and then only its type is kept. So{" "}
            <code>f(x: int)&lt;succeeds&gt; := {"{ z: int := x - 1; z < x }"}</code> is flagged: all{" "}
            <code>f</code> knows of <code>z</code> is that it's an integer.
          </p>
          <Aside label="in Verse">
            Verse does the same (the rule is called Skolemise), with a few differences. It also
            takes a <code>:int</code> on its own, as the body of the function being verified, for a
            fresh skolem, and accepts the function. funl runs that one, since nothing checks it, and
            a run of <code>(x: int) =&gt; :int</code> is stuck. And Verse takes an ascription in a{" "}
            <code>&lt;decides&gt;</code> function to return, where funl splits on it, as on the
            function's call.
          </Aside>
          <p>
            <strong>
              What about a call to an <code>&lt;iterates&gt;</code> function?
            </strong>{" "}
            Its declaration can't stand for it. A declaration stands for a call with one result
            skolem, or with none for <code>&lt;decides&gt;</code>, and that's all a count up to 1
            needs. But an <code>&lt;iterates&gt;</code> call may give any number of results, each
            one different. To stand for it faithfully, verify would need a world per count, 0, 1, 2
            and so on, and that never ends. So funl never takes an <code>&lt;iterates&gt;</code>{" "}
            call by its declaration, range or not. It inlines the call, which is exact, and where it
            can't (a recursive call) the world gives up.
          </p>
          <p>
            Is that the end of it? Not necessarily, it's an open question. In many places the number
            of results doesn't matter. When nothing between the call and the function's own results
            counts them (no <code>f(x)</code>, <code>one</code>, <code>all</code>, <code>for</code>{" "}
            or <code>if</code> condition), each result goes through the rest of the body on its own,
            and "no result, or one result skolem", as for <code>&lt;decides&gt;</code>, would be
            enough. That would prove the generators of Part I (not implemented in funl, worth
            trying?).
          </p>
          <Aside label="in Verse" inColumn>
            Verse, as it stands today, has no <code>&lt;iterates&gt;</code> function: the reference
            rewriter accepts only <code>&lt;succeeds&gt;</code>, <code>&lt;decides&gt;</code> and{" "}
            <code>&lt;fails&gt;</code> on a function. Its rule for a call taken by declaration does
            have a case for <code>&lt;iterates&gt;</code>, but the case only stops with an error,
            and a comment that reads "Not sure, probably impossible" (
            <a href="https://github.com/augustss/verse-semantics/blob/d0eabab/reduction/Red.hs#L1771-L1785">
              the rule on GitHub
            </a>
            ).
          </Aside>
          <p>
            <strong>Back to recursion.</strong> A recursive call is taken by the function's{" "}
            <em>own</em> declaration, its effect and its range, before anything is proved.
          </p>
          <Run id="verifyRecursion">
            In the world of <code>1 ≤ n</code> the body calls <code>f</code> again. The call gives
            one result, as declared, and the result is a skolem that the range <code>int</code>{" "}
            accepts, so <code>n + f[n - 1]</code> has an integer to add. The world returns once.
            Proved.
          </Run>
          <Aside label="termination">
            <code>f(n: int)&lt;succeeds&gt;: int := f(n)</code> is proved. No run of it ends, so no
            run gives a wrong number of results. Verse makes the same choice for a function with a
            range.
          </Aside>
          <p>
            If this looks like an <T k="inductionHypothesis" />, it's because it is one. We assume
            the claim for the recursive calls while we check it for the body. The argument works for
            the property we're claiming, which is <T k="partialCorrectness" />. A run that ends made
            finitely many steps, each recursive call that ends in it is a strictly shorter run, and
            the claim should only be used on those. (It's an argument written in prose, in funl's{" "}
            <a href="https://github.com/yelouafi/funl/blob/main/docs/verify.md#why-taking-a-recursive-call-by-its-own-declaration-is-not-circular">
              notes on the verifier
            </a>
            , not a mechanized proof checked by a proof assistant.) But the argument has a gap:
            verify also uses the claim on a call that the run may never make, or never finish. We'll
            come back to it when we ask what verified means.
          </p>
          <Aside label="recursion in Verse">
            The reference rewriter does unfold such a call. On a recursive function with no declared
            range it never ends, so Verse doesn't accept such a function either.
          </Aside>
          <p>
            But why do we need the range? Delete <code>: int</code> in the example above, and{" "}
            <code>f</code> is inconclusive. The result of a recursive call comes from the
            declaration and from nowhere else. Without a range the declaration says nothing about
            it, it may be an integer, a tuple, anything, and <code>n + f[n - 1]</code> has nothing
            to go on. So verify doesn't try: the world that makes the recursive call gives up. So a
            recursive function can't be proved without a range. (In a mutual recursion, that's the
            function the cycle comes back to; the others on the way are inlined.) If no other world
            breaks the claim, it is inconclusive, and the reason says so.
          </p>
          <p>And the range has to say enough. Look at this one</p>
          <Run id="verifyNoRange">
            Every run of this <code>f</code> keeps its effect, and it's inconclusive, because{" "}
            <code>f</code> declares no range. Define it with one,{" "}
            <code>f(n: int)&lt;succeeds&gt;: int := …</code>, and it's flagged, because now the
            result is an integer, but nothing says that <code>f[n - 1]</code> is at least 0 (it's
            conservative, not wrong, and the message admits that no example was found). Make the
            range <code>nat</code> and it's proved.
          </Run>
          <p>
            In other words, the induction hypothesis is only as strong as the claim. A recursive
            function has to declare what it returns, and precisely enough for its own body to go
            through.
          </p>
          <Run id="verifyInduction">
            The domain of a recursive call runs for real too. In the else, <code>n ≥ 1</code>, so{" "}
            <code>n - 1</code> passes <code>nat</code>. Now change the test to <code>n &lt; 0</code>
            . Then <code>n - 1</code> may be −1, which is outside the domain, and both verify and
            the machine object.
          </Run>
          <Fig
            caption={
              <>
                The same figure as before, on functions that call. A result skolem is printed as the
                call it comes from, like <code>g[x]</code>.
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
            Every world of <code>f</code> is fine: the range of <code>g</code> rules out the world
            of <code>x ≤ 0</code>, and the other one returns. Still <code>f</code> is inconclusive,
            and <code>f[0]</code> gets stuck. That's because <code>g</code> doesn't keep its
            declaration (for <code>n ≤ 0</code> its range rejects its result, which leaves the
            range's check stuck), which is what verify reports. The worlds of <code>f</code> took a
            claim that is false, so they don't say anything about runs.
          </Run>
          <p>
            So a function is proved only if every callee whose declaration it took is proved too
            (its own recursive calls aside, which go by induction). A finding is another story. A
            world that took a broken declaration and broke the effect is still reported, and then
            the row of the function says what it rests on: "relative to g, which may get stuck".
            Such a finding may be one that no run shows: with{" "}
            <code>g(n: int)&lt;succeeds&gt;: int := fail</code>, a caller{" "}
            <code>f(x: int)&lt;fails&gt; := {"{ g[x]; 1 }"}</code> is violated, "may succeed",
            relative to <code>g</code>, though every run of <code>f</code> fails. "Relative to" is
            the last word of our vocabulary. It isn't a verdict, it comes next to the verdict that
            running gives, and it says that this verdict used the declaration of a callee that
            doesn't keep it. It shows on the function's row, in the debugger and in the figure of
            worlds, never under an example.
          </p>
          <Aside label="callees in Verse">
            Here funl departs from Verse, where each function's verification stands on its own: a
            caller that takes a broken callee's declaration is accepted, and the callee rejected.
          </Aside>
          <p>Let's recap how a call is handled inside a verification:</p>
          <Table
            head={["A call to", "Is", "The result is"]}
            rows={[
              [
                "a function with a range",
                "taken by its declaration",
                "a fresh skolem that the range accepts",
              ],
              [
                "a function with no range",
                "inlined",
                "whatever its body gives, a fresh skolem where its value is ascribed",
              ],
              [
                <>
                  an <code>&lt;iterates&gt;</code> function
                </>,
                "inlined",
                "whatever its body gives",
              ],
              [
                "a function already running, with a range",
                "taken by its declaration (induction)",
                "a fresh skolem that the range accepts",
              ],
              [
                <>
                  a function already running, with no range or <code>&lt;iterates&gt;</code>
                </>,
                "not modelled",
                "none: the world gives up",
              ],
              [
                "a function skolem",
                "see the next section",
                "what its function type says, if it has one, or a result or none for a type",
              ],
            ]}
          />
          <Aside label="the small print">
            There are cases where we can't use a declaration. If the argument of the call (or what
            the callee captures) still holds a logic variable, the body might bind it, so the call
            is inlined instead. A recursive call can't be inlined, so in that case the world gives
            up, and the function can't be proved. A closure created inside the verification is
            inlined too, because nobody verified it.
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
            a <T k="contract" />. So verify just trusts the contract. A call to this function is
            taken by the declaration that its type gives, i.e. the type's effect, and a fresh skolem
            that the type's range accepts.
          </p>
          <p>
            This trust has to be justified somewhere, and this happens at the point where a{" "}
            <em>known</em> function is matched against the type. There, the wrapper that the
            contract builds is verified like any other function, and it has the body of the known
            function inside it.
          </p>
          <Run id="verifyHigherOrder">
            <code>apply</code> is proved under its assumption. The finding is on the type, with{" "}
            <code>gg</code> inside. The type promises to succeed on every int, and the{" "}
            <code>nat</code> check of <code>gg</code> fails below 0. It says "no example found"
            because a function type isn't something we can call on its own to show you. Change{" "}
            <code>gg</code> to take an <code>int</code> and it goes away.
          </Run>
          <p>
            What we just saw is <T k="contravariant">contravariance</T>, and nobody wrote a
            subtyping rule for it. The domain of the wrapper is <code>:int</code>, so its
            verification runs <code>gg</code> on an arbitrary integer. The domain of <code>gg</code>{" "}
            itself is narrower, so the call may fail, and the claim breaks. The direction simply
            comes from who supplies the argument.
          </p>
          <p>
            What happens if the parameter's type is just <code>any</code>, as in{" "}
            <code>(f: any, x: int)</code>? Then the skolem <code>f</code> in a call{" "}
            <code>f[x]</code> could be a function of any effect, a tuple, or neither. Verify doesn't
            guess, and the world gives up there.
          </p>
          <p>
            With <code>(f: type, x: int)</code> we know a bit more. <code>type</code> rejects a
            function declared <code>&lt;iterates&gt;</code>, so verify assumes that a call to{" "}
            <code>f</code> gives at most one result. It takes <code>f[x]</code> like a{" "}
            <code>&lt;decides&gt;</code> call: one world where it fails, and one where it returns a
            fresh skolem. Nothing is known of that skolem, so it isn't taken for a known value
            (that's the aside below), and a function that reaches the call can't be proved. But one
            that declares <code>&lt;succeeds&gt;</code> gets a finding, as <code>f</code> may reject{" "}
            <code>x</code>.
          </p>
          <Aside label="what the trust covers">
            The type is assumed only for the verified function's own typed parameter. The result of
            the function skolem is taken for a known value only where the type's range leaves it an
            integer. And verify gives up when a call re-enters a function whose parameter has a
            function type, so such a function can't be proved that way. These 3 are funl's own
            choices, on the cautious side.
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
            that the effect allows, it breaks no check inside it, and it doesn't get stuck. Part of
            what it takes is built into the verdict, in 3 rules. We've met 2 of them on the way, and
            the third one is new. The rest are 2 conditions that verify can't check.
          </p>
          <p>
            <strong>Nothing waited.</strong> Only a world where nothing waited counts towards a
            proof. With the 2 rules below, that's why verify takes a world for a call on any
            argument it stands for (it isn't always one, as we'll see at the end of this section).
            The results have to be known values too: <code>f(x: int) := exists y {"{ y }"}</code>{" "}
            returns an unknown, so it's inconclusive.
          </p>
          <p>
            <strong>Every callee we relied on is proved.</strong> We saw it with the range that
            rules out <code>x ≤ 0</code>: a world that took a broken declaration doesn't count.
          </p>
          <p>
            <strong>The captures are known when the function is made.</strong> This is the new one,
            and it is the most subtle. Take this program
          </p>
          <Run id="verifyLate">
            The program gives 2 answers, so the single call <code>f[0]</code> gave 2 results. And{" "}
            <code>f</code> declares <code>&lt;succeeds&gt;</code>.
          </Run>
          <p>
            Let's go step by step. When the closure of <code>g</code> is created, <code>c</code> is
            still an unknown (a logic variable, not a skolem). The call <code>f[0]</code> runs{" "}
            <code>g</code>, which returns <code>(1, c)</code>. Then each alternative of the choice
            binds <code>c</code>, the first one to 2 and the second one to 3. Both succeed, which
            gives our 2 answers.
          </p>
          <p>
            Now, why can't verify just run <code>f</code> on a skolem and read the worlds, as usual?
            Because a verification sees a capture as the program finally binds it. With{" "}
            <code>c</code> bound, every world of <code>g</code> gives one known result, and the
            worlds of <code>f</code> would add up to "proved" too. But the call <code>f[0]</code>{" "}
            didn't see the final binding. It ran while <code>c</code> was still unknown, and it
            bound <code>c</code> itself, once in each alternative.
          </p>
          <p>
            So funl has a rule for this. A function whose captures (directly or through a captured
            function) still hold an unknown when its closure is made is never proved. It is
            inconclusive, with that reason. Here both <code>g</code> and <code>f</code> are
            inconclusive, <code>g</code> because <code>c</code> is still unknown when it is made,
            and <code>f</code> because it captures <code>g</code>, which captures <code>c</code>.
            The rule is strict: a function that uses a name defined later in the program is
            inconclusive too, and so is every function of a mutual recursion: the first one made
            captures its partner before the partner is made, and the others rely on it. (A function
            that calls itself is fine.)
          </p>
          <p>
            Now the 2 conditions. <strong>A function-typed argument keeps its type.</strong> This is
            the trust in a <T k="contract" /> that we saw with <code>apply</code>. It is checked
            where a known function meets the type.
          </p>
          <p>
            <strong>The run ends.</strong> We saw that{" "}
            <code>f(n: int)&lt;succeeds&gt;: int := f(n)</code> is proved. The claim is about the
            runs that end (<T k="partialCorrectness" />
            ), so a run that diverges is not covered by it. Neither is a run that the machine cuts
            at its nesting limit (the cap on how deep searches may nest inside each other, a bit
            like the limit of a call stack).
          </p>
          <p>
            And one caveat about "doesn't get stuck". It's about the call's own work. A call made
            inside code that waits itself, a caller whose own choice still waits for instance, may
            be held back by that code for good. The run is then stuck, but in the caller, not in the
            function.
          </p>
          <p>Now here is the statement funl aims for, in full:</p>
          <blockquote>
            If a function is reported proved, then for every ground argument on which its
            parameter's matches succeed, the call doesn't get stuck on its own work, and if it ends,
            the checked body gives a number of results that the effect allows and breaks no check
            inside it. This holds provided that (1) each function-typed part of the argument keeps
            its type, and (2) the run is not cut by divergence or by the nesting limit.
          </blockquote>
          <Aside label="once per alternative">
            If the parameter's match itself makes a choice, as with a type{" "}
            <code>t(n: any)&lt;iterates&gt; := (n | n)</code>, each alternative is a world and the
            effect is checked for each one on its own. So a call gives the body's results once per
            alternative. It's the same in Verse.
          </Aside>
          <p>
            Now, what is the status of all this? The verifier aims to be <T k="sound" />. A split
            loses nothing, and an approximation of the facts (a bound instead of a product, a fact
            dropped past the cap of 32 symbols) can only keep a world that no argument takes, i.e.
            add a "may".
          </p>
          <p>
            But it isn't sound yet. We know functions that it reports proved, and that break their
            claim. Here is the smallest example we have
          </p>
          <Run id="verifySkippedFork">
            <code>f</code> declares <code>&lt;succeeds&gt;</code>, but <code>f[0]</code> gives no
            result, so <code>all</code> collects an empty tuple. And verify reports nothing: it
            takes both functions for proved. Now replace <code>x = 0; x = 1</code> with{" "}
            <code>1 = 0</code>, and <code>f</code> is flagged.
          </Run>
          <p>
            Here's how it happens. Remember from Part II that before a fork, the machine tries the
            later work that can't fork on a scratch copy of the branch. If that work fails, the
            branch fails right away, without forking.
          </p>
          <Aside label="in Verse">
            The check ahead of a fork is funl's own, as we saw in Part II. Verse doesn't have it, so
            it doesn't skip a choice this way.
          </Aside>
          <ol>
            <li>
              In the call <code>f[0]</code>, <code>x = 0</code> holds and <code>x = 1</code> fails.
              So the machine skips the choice, <code>f[0]</code> fails, and the recursive call{" "}
              <code>f[x]</code> never runs
            </li>
            <li>
              On the skolem, neither equation has an answer yet (each one asks for a split, and the
              scratch copy doesn't split). The machine finds no failure there, so it forks, and the
              first alternative calls <code>f[x]</code>
            </li>
            <li>
              That call is taken by its declaration: it gives one result that <code>empty</code>{" "}
              accepts. But <code>empty</code> accepts nothing, so the world is discharged. No other
              world breaks the claim, and <code>f</code> is proved
            </li>
          </ol>
          <p>
            So the mistake is in what we read from the discharge. It shows that the call{" "}
            <code>f[x]</code> can't return, and verify concludes that no run is left to look at. But
            here the run ends without making that call. And since nothing waited, our first rule
            doesn't help.
          </p>
          <p>
            The choice can also be inside a callee that is taken by its declaration, and then verify
            has no fork to look at. In that case even a function whose call gets stuck can be
            reported proved. The examples are in funl's{" "}
            <a href="https://github.com/yelouafi/funl/blob/main/docs/verify-forks.md">
              notes on these forks
            </a>
            , and the tests keep them as known failures, until verify is fixed. So for now, "proved"
            is not a guarantee.
          </p>
          <p>
            To be honest, none of the rest is proved. In particular "doesn't get stuck" rests on an
            argument that the step taken for a call waits wherever the call's own work could wait,
            and that argument is made case by case. So we test against the one thing that is
            authoritative, the machine. Every finished world gives several arguments that satisfy
            its assumptions, and the ordinary machine, run on each, must end as the world says. A
            function reported proved is run on a grid of arguments, where every run that ends must
            keep the effect and none may be stuck. And a table of small functions, many translated
            from the authors' tests, records the verdict of verify and the one of the reference
            rewriter. The other tests, and the numbers, are in <code>docs/verify.md</code>.
          </p>
        </>
      ),
    },
    {
      id: "verse",
      title: "How it compares with Verse",
      body: (
        <>
          <p>
            Verse's verifier is the reference rewriter, run on skolems. Ours is the machine, run on
            skolems. The design is Verse's, and here is where funl departs from it:
          </p>
          <Table
            head={["", "Verse's verify", "funl's verify"]}
            rows={[
              [
                "Mechanism",
                "the rewriter itself, run on skolems",
                "the machine itself, run on skolems",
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
                <>
                  the same, but an <code>&lt;iterates&gt;</code> callee is always inlined (not
                  checked against Verse)
                </>,
              ],
              ["Recursion with no range", "never ends", "inconclusive"],
              [
                "Stuck runs",
                "rejected",
                "a verdict of their own, with a run that shows it; inconclusive without one",
              ],
              ["A verification that waits, then goes on", "accepted", "inconclusive"],
              [
                "A caller of a broken callee",
                "accepted, the callee rejected",
                "never proved; a finding through the callee's declaration is still reported, relative to it",
              ],
              ["Out of budget", "times out", "inconclusive"],
              [
                "State",
                "not implemented yet; a function that reads a var is rejected",
                "heap effects are parsed, not checked; a world that touches a reference gives up",
              ],
              ["Outcome", "the program does not reduce", "diagnostics; the program runs"],
            ]}
          />
          <p>
            Do the 2 agree on verdicts? On most functions of our table they do. Where verify accepts
            a function that Verse rejects, we ran the function on the ordinary machine on concrete
            arguments, and each time it gives exactly one result. So these are limits of the
            reference rewriter's solver and not mistakes of funl's. It draws nothing from a{" "}
            <code>+</code>, it doesn't sharpen a bound with a disequality, and it has no bound on a
            sum or a product. We found no function in that table where verify is wrong on the
            merits.
          </p>
          <p>
            Now the other side of the story, because this makes the agreement look a bit better than
            it is. Our table has recursive functions that declare no range. As written, funl says
            inconclusive on them and the reference rewriter never ends, so neither says anything.
            Its verdict in the table is for the function with an <code>:int</code> range: the
            authors' own tests declare one, and for ours we <em>added</em> it on the Verse side.
            Also, Verse says "rejected" where funl says "stuck". Both refuse the function, we just
            name the reason. And on a function whose verification waits and then goes on, Verse
            accepts where funl says inconclusive. The comparison, row by row, is in{" "}
            <code>docs/verify.md</code>.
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
            paper. The skolem is "take any <code>n</code>", a split is a proof by cases, and a call
            taken by its declaration plays the role of the <T k="inductionHypothesis" />.
          </p>
          <p>
            What does it change in practice? It changes what we have to trust. Verify doesn't write
            its proof down in a form that a smaller program could check again (the tree of worlds is
            the closest thing we have). So trusting "proved" means trusting all the machinery of
            this part, not a small kernel. Note that the type checker of most languages is in the
            same situation, it doesn't give a proof either. But its rules are fewer and much older
            than funl's.
          </p>
          <Aside label="propositions as types">
            The <T k="curryHoward">Curry–Howard</T> reading survives, in a weak form. A signature
            like <code>f(n: nat)&lt;succeeds&gt;: nat</code> is a proposition, but the body is not a
            proof term: the verifier searches for a proof, it doesn't check one.
          </Aside>
          <p>
            If you know refinement types, this is the same territory, but reached from the other
            side. A <T k="refinementType" /> starts from a type and adds a predicate. Verse starts
            from the predicate (an executable one) and never adds the type.
          </p>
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
                "running the function on a skolem",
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
                "what each run has assumed about the skolem",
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
              Running says proved, violated or stuck, and inconclusive when it can't conclude (a
              reference, a wait, a function nobody verified, a budget). Inconclusive claims nothing,
              and it always says why
            </li>
            <li>
              A world's assumptions are about constants, so they hold everywhere in it. A world
              whose assumptions can't hold is discharged
            </li>
            <li>
              Every function is verified, <code>&lt;succeeds&gt;</code> when no effect is written. A
              call is taken by its declaration when the callee has a range (and isn't{" "}
              <code>&lt;iterates&gt;</code>), inlined otherwise. A call back into a function that is
              running is taken by induction, so that function has to declare its range to be proved
            </li>
            <li>
              "Proved" counts only the worlds where nothing waited, it needs every callee it relied
              on to be proved, it covers stuck runs, and it's about ground arguments and runs that
              end. An example next to a finding is always a call that was really run, and "may get
              stuck" always comes with one
            </li>
            <li>
              Heap effects can be written, and nothing checks them. A world that touches a var gives
              up, so a function that does can't be proved
            </li>
            <li>
              "Proved" is not a guarantee yet. The verifier is tested against the machine, but it
              isn't sound: because the machine may skip a choice, a function that breaks its claim
              can be reported proved
            </li>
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
