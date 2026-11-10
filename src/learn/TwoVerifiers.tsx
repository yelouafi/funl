import { useState } from "react";
import { Code } from "./Code.tsx";
import styles from "./Guide.module.css";

const SOURCE = `g := (x: int)<succeeds> =>
  if (x > 5) then { x > 3; x } else { 0 }`;

/** Where each step's attention is in SOURCE. */
const at = (text: string): { start: number; end: number } => {
  const start = SOURCE.indexOf(text);
  return { start, end: start + text.length };
};

interface Step {
  readonly focus: { start: number; end: number };
  readonly title: string;
  /** What the authors' verify does at this step, then what funl's does. */
  readonly theirs: string;
  readonly ours: string;
}

const steps: readonly Step[] = [
  {
    focus: at("(x: int)"),
    title: "Call the function on a skolem",
    theirs:
      "One copy of the run. The argument is a skolem u, and matching it against the domain adds the assumption isInt(x).",
    ours: "We start with one path. The parameter is bound to a ground value from outside, of shape int, with a fresh number. No facts yet.",
  },
  {
    focus: at("x > 5"),
    title: "A comparison on the skolem",
    theirs:
      "Nobody knows whether x > 5, so the run forks: one copy assumes it, another assumes its negation. There's also a third one where x is not an integer, but it contradicts the domain and is discharged.",
    ours: "The facts say nothing about x > 5, so the condition decides. An if has 2 bodies anyway: then starts from the facts plus x ≥ 6, and else from the facts plus x ≤ 5.",
  },
  {
    focus: at("{ 0 }"),
    title: "The else body",
    theirs: "The copy that assumed x ≤ 5 took else. It reduces to 0: one result.",
    ours: "The else path gives 0: succeeds.",
  },
  {
    focus: at("x > 3"),
    title: "A second comparison, already settled",
    theirs:
      "The rule doesn't look at what is already assumed, so the copy forks again, into x > 3 and x ≤ 3 (and a not-an-integer copy, discharged as before and left out here). The second one would fail inside check<succeeds>, which is a violation, if that copy describes any argument.",
    ours: "Before deciding, we ask the facts. x ≥ 6 entails x > 3, so the comparison succeeds. There is no second path.",
  },
  {
    focus: at("x > 3"),
    title: "Discharge",
    theirs:
      "The solver checks the assumptions of each copy. x > 5 with x ≤ 3 has a negative cycle: no integer is both. So the copy is thrown away before it can count as a violation.",
    ours: "Nothing to discharge here. The then body is succeeds × succeeds.",
  },
  {
    focus: at("if (x > 5) then { x > 3; x } else { 0 }"),
    title: "Verdict",
    theirs:
      "Two copies remain and each one ends in one value. Every integer follows exactly one of them, so g keeps <succeeds>.",
    ours: "The two bodies join: succeeds ⊔ succeeds is succeeds. Their facts join too, but x ≥ 6 and x ≤ 5 have nothing in common, so we know nothing about x after the if. No diagnostic.",
  },
];

/** A copy of the symbolic run: its assumptions, when it appears, and how it ends. */
interface Copy {
  readonly id: string;
  readonly assumes: string;
  readonly from: number;
  readonly children?: readonly Copy[];
  /** What it shows from a given step on; the last one reached applies. */
  readonly fate?: readonly {
    readonly from: number;
    readonly text: string;
    readonly tone: string;
  }[];
}

const tree: Copy = {
  id: "root",
  assumes: "isInt(x)",
  from: 0,
  children: [
    {
      id: "then",
      assumes: "x > 5",
      from: 1,
      children: [
        {
          id: "then-yes",
          assumes: "x > 3",
          from: 3,
          fate: [{ from: 4, text: "gives x", tone: "good" }],
        },
        {
          id: "then-no",
          assumes: "x ≤ 3",
          from: 3,
          fate: [
            { from: 3, text: "fails in check<succeeds>?", tone: "warn" },
            { from: 4, text: "unsat with x > 5: discharged", tone: "dead" },
          ],
        },
      ],
    },
    {
      id: "else",
      assumes: "x ≤ 5",
      from: 1,
      fate: [{ from: 2, text: "gives 0", tone: "good" }],
    },
    {
      id: "not-int",
      assumes: "¬isInt(x)",
      from: 1,
      fate: [{ from: 1, text: "unsat with isInt(x): discharged", tone: "dead" }],
    },
  ],
};

function CopyNode({ copy, step }: { readonly copy: Copy; readonly step: number }) {
  if (step < copy.from) return null;
  const fate = copy.fate?.filter((item) => item.from <= step).at(-1);
  const children = copy.children?.filter((child) => child.from <= step) ?? [];
  return (
    <li data-new={copy.from === step} data-tone={fate?.tone}>
      <span className={styles.copy}>
        <code>{copy.assumes}</code>
        {fate && <em data-new={fate.from === step}>{fate.text}</em>}
      </span>
      {children.length > 0 && (
        <ul>
          {children.map((child) => (
            <CopyNode key={child.id} copy={child} step={step} />
          ))}
        </ul>
      )}
    </li>
  );
}

/** funl's side: one lane per body of the if, then their join. */
const lanes = [
  {
    name: "then",
    rows: [
      { from: 1, text: "facts: x ≥ 6" },
      { from: 3, text: "x > 3 ?  entailed → succeeds" },
      { from: 4, text: "body: succeeds" },
    ],
  },
  {
    name: "else",
    rows: [
      { from: 1, text: "facts: x ≤ 5" },
      { from: 2, text: "body: succeeds" },
    ],
  },
] as const;

function copiesAt(step: number): { made: number; live: number } {
  const all: Copy[] = [];
  const walk = (copy: Copy) => {
    if (copy.from <= step) all.push(copy);
    copy.children?.forEach(walk);
  };
  walk(tree);
  const dead = all.filter((copy) =>
    copy.fate?.some((item) => item.from <= step && item.tone === "dead"),
  );
  const leaves = all.filter((copy) => !copy.children?.some((child) => child.from <= step));
  return { made: all.length, live: leaves.length - dead.length };
}

/**
 * The same function checked two ways, in step: the authors' verify, which
 * forks a symbolic run at every comparison and discards impossible copies,
 * and funl's, which keeps facts on each path and asks them first.
 */
export function TwoVerifiers() {
  const [step, setStep] = useState(0);
  const current = steps[step];
  if (current === undefined) return null;
  const copies = copiesAt(step);
  return (
    <div className={styles.duel}>
      <pre className={styles.duelSource}>
        <code>
          <Code text={SOURCE} marks={[{ ...current.focus, kind: "step" }]} />
        </code>
      </pre>
      <div className={styles.duelSides}>
        <section>
          <h4>
            Fork and discharge <span>the authors' verify</span>
          </h4>
          <ul className={styles.copies}>
            <CopyNode copy={tree} step={step} />
          </ul>
          <p>{current.theirs}</p>
          <p className={styles.duelTally}>
            copies made <strong>{copies.made}</strong> · still standing{" "}
            <strong>{copies.live}</strong>
          </p>
        </section>
        <section>
          <h4>
            Keep facts and ask <span>funl's verify</span>
          </h4>
          <div className={styles.lanes}>
            {step === 0 ? (
              <div className={styles.lane}>
                <span>one path</span>
                <code>x: int, no facts</code>
              </div>
            ) : (
              lanes.map((lane) => (
                <div key={lane.name} className={styles.lane}>
                  <span>{lane.name}</span>
                  {lane.rows
                    .filter((row) => row.from <= step)
                    .map((row) => (
                      <code key={row.text} data-new={row.from === step}>
                        {row.text}
                      </code>
                    ))}
                </div>
              ))
            )}
          </div>
          {step === steps.length - 1 && (
            <div className={styles.laneJoin} data-new="true">
              <span>join</span>
              <code>count: succeeds · facts in common: none</code>
            </div>
          )}
          <p>{current.ours}</p>
          <p className={styles.duelTally}>
            paths <strong>{step === 0 ? 1 : 2}</strong> · solver questions{" "}
            <strong>{step >= 3 ? 2 : step >= 1 ? 1 : 0}</strong>
          </p>
        </section>
      </div>
      <div className={styles.filmControls}>
        <span className={styles.duelTitle}>
          {step + 1} / {steps.length} · {current.title}
        </span>
        <button type="button" onClick={() => setStep(step - 1)} disabled={step === 0}>
          ← back
        </button>
        <button
          type="button"
          onClick={() => setStep(step + 1)}
          disabled={step === steps.length - 1}
        >
          next →
        </button>
      </div>
    </div>
  );
}
